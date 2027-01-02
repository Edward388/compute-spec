import One.G.FinMany32
import One.G.Ops

/-! # The fp32 plan gives the answer of the definition (`One.Ops.Answer`), rounded to fp32 or to bf16 -/

set_option linter.all false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000

namespace One.F32
open One

/-! ## The flags are those of the definition -/

theorem specB_iff (a b : BitVec 32) : specB a b = true ↔ special a b := by
  have := expo_lt a; have := expo_lt b
  unfold specB special Finite; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega

theorem size_zero (a : BitVec 32) : size a = 0 ↔ mant a = 0 := by
  rw [size_eq, Nat.mul_eq_zero]
  constructor
  · intro h; exact h.resolve_right (by positivity)
  · intro h; exact Or.inl h

theorem nanB_iff (a b : BitVec 32) : nanB a b = true ↔ prodNaN a b := by
  have h1 := expo_lt a; have h2 := expo_lt b
  have h3 : frac a < 8388608 := Nat.mod_lt _ (by norm_num)
  have h4 : frac b < 8388608 := Nat.mod_lt _ (by norm_num)
  unfold nanB prodNaN specB isNaN isInf; rw [size_zero, size_zero]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  unfold mant; split <;> split <;> omega

theorem sgn_iff (a b : BitVec 32) : sgn a b = true ↔ neg a ≠ neg b := by unfold sgn; simp

theorem notNegZero_false (a b : BitVec 32) : notNegZero a b = false ↔ ¬ special a b ∧ (size a = 0 ∨ size b = 0) ∧ neg a ≠ neg b := by
  unfold notNegZero
  rw [← specB_iff, ← sgn_iff, size_zero, size_zero]
  cases specB a b <;> cases sgn a b <;> by_cases h1 : mant a = 0 <;> by_cases h2 : mant b = 0 <;> simp [h1, h2]

/-- with at least one product and none that is not a zero of negative sign: the products of the definition are all zeros of negative sign -/
theorem negZeros_iff (x y : ℕ → BitVec 32) (K : ℕ) :
    (decide (0 < K) && !seen notNegZero x y K) = true ↔ Ops.negZeros (fun k : Fin K => x k) (fun k : Fin K => y k) := by
  unfold Ops.negZeros
  rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, seen_iff]
  constructor
  · rintro ⟨h0, h⟩; refine ⟨h0, fun k => (notNegZero_false _ _).1 ?_⟩
    by_contra hc; exact h ⟨k, k.2, by simpa using hc⟩
  · rintro ⟨h0, h⟩; refine ⟨h0, ?_⟩
    rintro ⟨k, hk, e⟩; have := (notNegZero_false _ _).2 (h ⟨k, hk⟩); simp_all

theorem sumTo_eq (x y : ℕ → BitVec 32) (K : ℕ) (hs : ∀ k : Fin K, ¬ special (x k) (y k)) : total (fun k : Fin K => x k) (fun k : Fin K => y k) = sumTo x y K := by
  unfold total sumTo; rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold prodZ; rw [if_neg (by rw [specB_iff]; exact hs k)]

theorem total_negZeros (x y : ℕ → BitVec 32) (K : ℕ) (h : Ops.negZeros (fun k : Fin K => x k) (fun k : Fin K => y k)) : sumTo x y K = 0 := by
  rw [← sumTo_eq x y K (fun k => (h.2 k).1)]
  unfold total; refine Finset.sum_eq_zero fun k _ => ?_
  rcases (h.2 k).2.1 with e | e <;> simp [units, e]

theorem nan_special {a b : BitVec 32} (h : prodNaN a b) : special a b := by
  have := (nanB_iff a b).2 h; unfold nanB at this; rw [Bool.and_eq_true] at this; exact (specB_iff a b).1 this.1

/-! ## One output format -/

/-- what is needed of an output format `F` printed as `o`: its special answers, and its rounding step -/
structure FmtR (F : W32.Fmt) (n : ℕ) (o : Ops.Out n) : Prop where
  ok : FmtOk F
  fB : F.f + 1 ≤ 32
  nan : BitVec.ofNat n F.nan = o.nan
  inf : BitVec.ofNat n F.inf = o.inf
  minf : BitVec.ofNat n F.minf = o.minf
  negz : BitVec.ofNat n (2 ^ F.S) = o.negZero
  round : ∀ (z : ℤ) (k up : ℕ), F.E ≤ k → z.natAbs < 2 ^ (k + (F.f + 1)) → (k = F.E ∨ 2 ^ (k + F.f) ≤ z.natAbs) →
    up = (if 2 ^ k < 2 * (z.natAbs % 2 ^ k) ∨ 2 * (z.natAbs % 2 ^ k) = 2 ^ k ∧ z.natAbs / 2 ^ k % 2 = 1 then 1 else 0) →
    o.Rounded z (BitVec.ofNat n (min ((k - F.E) * 2 ^ F.f + z.natAbs / 2 ^ k + up) F.inf + if decide (z < 0) then 2 ^ F.S else 0))

theorem fmtR_f32 : FmtR W32.toF32 32 Ops.f32 := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro z k up h0 h1 h2 h3
  have := rounded_steps (z := z) (p := k) (up := up) h0 h1 h2 h3
  exact this

theorem fmtR_b16 : FmtR W32.toB16 16 Ops.b16 := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro z k up h0 h1 h2 h3
  exact B16.rounded_steps (z := z) (p := k) (up := up) h0 h1 h2 h3

/-! ## The plan gives the answer -/

/-- the sizes: 19 boxes of 32 bits in words of 64 -/
theorem ok_onC : OkMany W32.onC (3 * 2 ^ 52) := ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide, by norm_num, by norm_num [W32.onC]⟩
theorem ok32_onC : Ok32 W32.onC := ⟨ok_onC.ok, by decide, by decide, by decide⟩

/-- **For every format that satisfies `FmtR`: the fp32 plan, in words of 64 bits, gives the answer of the definition.** -/
theorem wholeSum_right {n : ℕ} {o : Ops.Out n} {F : W32.Fmt} (hR : FmtR F n o) (x y : ℕ → BitVec 32) (K : ℕ) (hK : K ≤ 2 ^ 20) :
    Ops.Answer o (fun k : Fin K => x k) (fun k : Fin K => y k) ((W32.wholeSum W32.onC F).answerW 64 n x y K) := by
  obtain ⟨g, h⟩ := steps_hold ok32_onC F x y K
  have hK' : (K : ℤ) ≤ 2 ^ 20 := by exact_mod_cast hK
  obtain ⟨M, up, k, hr, hM, hk1, hk2, hk3, hup⟩ := fin_many ok_onC ok32_onC hR.ok (by decide) (by have := hR.fB; exact this) (by decide)
    (by have : ((W32.onC.J : ℤ) * 2 ^ W32.onC.B) = 3 * 2 ^ 32 := by norm_num [W32.onC, Sizes.B]
        rw [this]; nlinarith)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hK' (by positivity)) (by rw [← pow_add]; exact pow_lt_pow_right₀ (by norm_num) (by decide)))
    (by decide) (sumTo_le x y K) h
  have ans : (W32.wholeSum W32.onC F).answerW 64 n x y K = BitVec.ofNat n (Whole.r.run W32.onC.N ((W32.fin W32.onC F).run W32.onC.N ((W32.wholeSum W32.onC F).stepsW x y K : State W32.onC.W))).toNat := by
    apply BitVec.eq_of_toNat_eq; simp [Prog.answerW, W32.wholeSum]; rfl
  rw [ans, hr]
  have en : seen nanB x y K = true ↔ ∃ k : Fin K, prodNaN (x k) (y k) := by
    rw [seen_iff]; constructor
    · rintro ⟨k, h1, h2⟩; exact ⟨⟨k, h1⟩, (nanB_iff _ _).1 h2⟩
    · rintro ⟨k, h2⟩; exact ⟨k, k.2, (nanB_iff _ _).2 h2⟩
  have ep : seen (fun a b => specB a b && !sgn a b) x y K = true ↔ ∃ k : Fin K, special (x k) (y k) ∧ neg (x k) = neg (y k) := by
    rw [seen_iff]
    have q : ∀ a b, (specB a b && !sgn a b) = true ↔ special a b ∧ neg a = neg b := fun a b => by
      rw [Bool.and_eq_true, specB_iff, Bool.not_eq_true', ← Bool.not_eq_true, sgn_iff, not_ne_iff]
    constructor
    · rintro ⟨k, h1, h2⟩; exact ⟨⟨k, h1⟩, (q _ _).1 h2⟩
    · rintro ⟨k, h2⟩; exact ⟨k, k.2, (q _ _).2 h2⟩
  have em : seen (fun a b => specB a b && sgn a b) x y K = true ↔ ∃ k : Fin K, special (x k) (y k) ∧ neg (x k) ≠ neg (y k) := by
    rw [seen_iff]
    have q : ∀ a b, (specB a b && sgn a b) = true ↔ special a b ∧ neg a ≠ neg b := fun a b => by rw [Bool.and_eq_true, specB_iff, sgn_iff]
    constructor
    · rintro ⟨k, h1, h2⟩; exact ⟨⟨k, h1⟩, (q _ _).1 h2⟩
    · rintro ⟨k, h2⟩; exact ⟨k, k.2, (q _ _).2 h2⟩
  have ez := negZeros_iff x y K
  have hzero : (decide (0 < K) && !seen notNegZero x y K) = true → M = 0 := by
    intro hz
    have t0 : (sumTo x y K).natAbs = 0 := by rw [total_negZeros x y K (ez.1 hz)]; rfl
    have k0 : k = F.E := hk3.resolve_right (by rw [t0]; simp)
    have u0 : up = 0 := by rw [hup, t0]; simp
    rw [hM, t0, u0, k0]; simp
  have hround := hR.round (sumTo x y K) k up hk1 hk2 hk3 hup
  rw [← hM] at hround
  have nsp : ∀ k : Fin K, ¬ special (x k) (y k) → ¬ prodNaN (x k) (y k) := fun k h1 h2 => h1 (nan_special h2)
  refine ⟨fun hs hnz => ?_, fun hnz => ?_, fun hn => ?_, fun nn ex all => ?_, fun nn ex all => ?_⟩
  · have n0 : seen nanB x y K = false := by rw [← Bool.not_eq_true, en]; rintro ⟨k, hk⟩; exact nsp k (hs k) hk
    have p0 : seen (fun a b => specB a b && !sgn a b) x y K = false := by rw [← Bool.not_eq_true, ep]; rintro ⟨k, hk, _⟩; exact hs k hk
    have m0 : seen (fun a b => specB a b && sgn a b) x y K = false := by rw [← Bool.not_eq_true, em]; rintro ⟨k, hk, _⟩; exact hs k hk
    have z0 : (decide (0 < K) && !seen notNegZero x y K) = false := by rw [← Bool.not_eq_true, ez]; exact hnz
    rw [sumTo_eq x y K hs, n0, p0, m0, z0]
    simpa using hround
  · have hs : ∀ k : Fin K, ¬ special (x k) (y k) := fun k => (hnz.2 k).1
    have n0 : seen nanB x y K = false := by rw [← Bool.not_eq_true, en]; rintro ⟨k, hk⟩; exact nsp k (hs k) hk
    have p0 : seen (fun a b => specB a b && !sgn a b) x y K = false := by rw [← Bool.not_eq_true, ep]; rintro ⟨k, hk, _⟩; exact hs k hk
    have m0 : seen (fun a b => specB a b && sgn a b) x y K = false := by rw [← Bool.not_eq_true, em]; rintro ⟨k, hk, _⟩; exact hs k hk
    have z1 := ez.2 hnz
    rw [n0, p0, m0, z1, hzero z1, ← hR.negz]
    simp
  · have : (seen nanB x y K || seen (fun a b => specB a b && !sgn a b) x y K && seen (fun a b => specB a b && sgn a b) x y K) = true := by
      rw [Bool.or_eq_true, Bool.and_eq_true, en, ep, em]; exact hn
    rw [if_pos this]; exact hR.nan
  · have n0 : seen nanB x y K = false := by rw [← Bool.not_eq_true, en]; rintro ⟨k, hk⟩; exact nn k hk
    have m0 : seen (fun a b => specB a b && sgn a b) x y K = false := by rw [← Bool.not_eq_true, em]; rintro ⟨k, hk, hc⟩; exact hc (all k hk)
    have p1 : seen (fun a b => specB a b && !sgn a b) x y K = true := by rw [ep]; obtain ⟨k, hk⟩ := ex; exact ⟨k, hk, all k hk⟩
    rw [n0, p1, m0]; simpa using hR.inf
  · have n0 : seen nanB x y K = false := by rw [← Bool.not_eq_true, en]; rintro ⟨k, hk⟩; exact nn k hk
    have p0 : seen (fun a b => specB a b && !sgn a b) x y K = false := by rw [← Bool.not_eq_true, ep]; rintro ⟨k, hk, hc⟩; exact all k hk hc
    have m1 : seen (fun a b => specB a b && sgn a b) x y K = true := by rw [em]; obtain ⟨k, hk⟩ := ex; exact ⟨k, hk, all k hk⟩
    rw [n0, p0, m1]; simpa using hR.minf

/-- **Rounded to fp32.** -/
theorem wholeSum_f32 (x y : ℕ → BitVec 32) (K : ℕ) (hK : K ≤ 2 ^ 20) :
    Ops.Answer Ops.f32 (fun k : Fin K => x k) (fun k : Fin K => y k) ((W32.wholeSum W32.onC W32.toF32).answerW 64 32 x y K) :=
  wholeSum_right fmtR_f32 x y K hK

/-- **Rounded to bf16.** -/
theorem wholeSum_b16 (x y : ℕ → BitVec 32) (K : ℕ) (hK : K ≤ 2 ^ 20) :
    Ops.Answer Ops.b16 (fun k : Fin K => x k) (fun k : Fin K => y k) ((W32.wholeSum W32.onC W32.toB16).answerW 64 16 x y K) :=
  wholeSum_right fmtR_b16 x y K hK

end One.F32
