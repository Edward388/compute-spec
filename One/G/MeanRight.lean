import One.G.MeanFin
import One.G.Right32
import One.CText

/-!
# The mean program gives the answer of the definition `One.F32.MeanDef`

`mean_right`: for every count `K < 2^20` and every fp32 numbers `x` (y is not read), the answer of `prog`
in words of 64 bits is the one that `MeanDef` describes.
-/

set_option linter.all false
set_option exponentiation.threshold 3000
set_option maxRecDepth 100000

namespace One.G.MN
open One

/-! ## the state after the numbers -/

theorem high_zero (x y : ℕ → BitVec 32) (j : ℕ) (hj : 33 ≤ j) : ∀ K, (sum.stepsW x y K : State 64).v j = 0
  | 0 => rfl
  | K + 1 => by
    show ((W32.body z).run z.N (((sum.stepsW x y K : State 64).setV 0 ((x K).setWidth 64)).setV 1 ((y K).setWidth 64))).v j = 0
    rw [stm_v _ _ _ _ (le_trans body_vars hj), setV_ne _ _ (by omega), setV_ne _ _ (by omega)]
    exact high_zero x y j hj K

theorem run_set_v (N i : ℕ) (E : Exp) (t : State 64) : ((Stm.set i E).run N t).v i = E.run N t := setV_same _ _ _

/-! ## the flags with y = 1.0 -/

theorem one_expo : F32.expo one = 127 := by decide
theorem one_mant : F32.mant one = 8388608 := by decide
theorem one_neg : F32.neg one = false := by decide
theorem units_one : F32.units one = 2 ^ 149 := by decide

theorem nanB_one (a : BitVec 32) : F32.nanB a one = true ↔ F32.isNaN a := by
  have := F32.expo_lt a
  unfold F32.nanB F32.specB F32.isNaN
  rw [one_expo, one_mant]
  unfold F32.mant
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  split <;> omega

theorem pflag_one (a : BitVec 32) : (F32.specB a one && !F32.sgn a one) = true ↔ F32.expo a = 255 ∧ F32.neg a = false := by
  unfold F32.specB F32.sgn; rw [one_expo, one_neg]; cases F32.neg a <;> simp

theorem mflag_one (a : BitVec 32) : (F32.specB a one && F32.sgn a one) = true ↔ F32.expo a = 255 ∧ F32.neg a = true := by
  unfold F32.specB F32.sgn; rw [one_expo, one_neg]; cases F32.neg a <;> simp

theorem specB_one (a : BitVec 32) : F32.specB a one = true ↔ F32.expo a = 255 := by
  unfold F32.specB; rw [one_expo]; simp

/-! ## fp64 bits -/

theorem natAbs_units_pack (s : Bool) {m : ℕ} (hm : m < 2 ^ 63) : (F64.units (F64.pack s m)).natAbs = F64.mval m := by
  rw [F64.units_sign, F64.neg_pack s hm, F64.mag_pack s hm]; cases s <;> simp

theorem sign_units_pack (s : Bool) {m : ℕ} (hm : m < 2 ^ 63) (hp : 0 < F64.mval m) : decide (F64.units (F64.pack s m) < 0) = s := by
  rw [F64.units_sign, F64.neg_pack s hm, F64.mag_pack s hm]; cases s <;> simp [hp]

theorem mval_pos {m : ℕ} (h : 2 ^ 52 ≤ m) : 0 < F64.mval m := by rw [mval_of m h]; positivity

theorem neg_mul_pos {a b : ℤ} (hb : 0 < b) : a * b < 0 ↔ a < 0 := by
  constructor
  · intro h; by_contra hc; push_neg at hc; have := mul_nonneg hc hb.le; linarith
  · intro h; exact mul_neg_of_neg_of_pos h hb

theorem r64_zero : F64.Rounded 0 (F64.pack false 0) := by
  have := F64.rounded_steps (z := 0) (p := 0) (up := 0) le_rfl (by norm_num) (Or.inl rfl) (by norm_num)
  simpa using this
theorem q61_zero : F64.Q61.Rounded 0 (F64.Q61.pack false 0) := by
  have := F64.Q61.rounded_steps (z := 0) (p := 61) (up := 0) le_rfl (by norm_num) (Or.inl rfl) (by norm_num)
  simpa using this
theorem d_zero : F32.D.Rounded 0 (F32.D.pack false 0) := by
  have := F32.D.rounded_steps (z := 0) (p := 925) (up := 0) le_rfl (by norm_num) (Or.inl rfl) (by norm_num)
  simpa using this
theorem stickyZ_zero (K : ℕ) : F64.stickyZ 0 K = 0 := by unfold F64.stickyZ F64.stickyN; simp
theorem units64_zero : F64.units (F64.pack false 0) = 0 := by decide
theorem units64q_zero : F64.units (F64.Q61.pack false 0) = 0 := by decide

theorem sw_eq (X : BitVec 64) (r : BitVec 32) (h : X.toNat = r.toNat) : X.setWidth 32 = r := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, h]; exact Nat.mod_eq_of_lt r.isLt

theorem ones_and (t : Bool) : (ones z.W t).toNat &&& 2 ^ 31 = if t then 2 ^ 31 else 0 := by cases t <;> decide

theorem flags3 (n p m : Bool) : n.toNat ||| (p.toNat &&& m.toNat) = (n || p && m).toNat := by cases n <;> cases p <;> cases m <;> rfl

/-! ## the answer -/

/-- **The mean program gives the answer of `MeanDef`, for up to 2^20 - 1 numbers.** -/
theorem mean_right (x y : ℕ → BitVec 32) (K : ℕ) (hK : K < 2 ^ 20) : F32.MeanDef x K (prog.answerW 64 32 x y K) := by
  obtain ⟨g, h⟩ := F32.steps_hold F32.ok32_onC W32.toF32 x (fun _ => one) K
  have h' : F32.Holds z (sum.stepsW x (fun _ => one) K : State 64) K (F32.sumTo x (fun _ => one) K) _ _ _ _ _ g := h
  clear h
  have ans : prog.answerW 64 32 x y K = ((fin.run z.N ((sum.stepsW x (fun _ => one) K : State 64).setV 36 (BitVec.ofNat 64 K))).v 30).setWidth 32 := by
    show ((v 30).run z.N (fin.run z.N (prog.stepsW x y K : State 64))).setWidth 32 = _
    rw [steps_eq]; rfl
  have h33 := high_zero x (fun _ => one) 33 le_rfl K
  have h34 := high_zero x (fun _ => one) 34 (by norm_num) K
  generalize (sum.stepsW x (fun _ => one) K : State 64) = S0 at ans h' h33 h34
  -- the flags
  have hnF : F32.seen F32.nanB x (fun _ => one) K = true ↔ ∃ k < K, F32.isNaN (x k) := by
    rw [F32.seen_iff]; simp only [nanB_one]
  have hpF : F32.seen (fun a b => F32.specB a b && !F32.sgn a b) x (fun _ => one) K = true ↔ ∃ k < K, F32.expo (x k) = 255 ∧ F32.neg (x k) = false := by
    rw [F32.seen_iff]; simp only [pflag_one]
  have hmF : F32.seen (fun a b => F32.specB a b && F32.sgn a b) x (fun _ => one) K = true ↔ ∃ k < K, F32.expo (x k) = 255 ∧ F32.neg (x k) = true := by
    rw [F32.seen_iff]; simp only [mflag_one]
  generalize F32.seen F32.nanB x (fun _ => one) K = n at h' hnF
  generalize F32.seen (fun a b => F32.specB a b && !F32.sgn a b) x (fun _ => one) K = p at h' hpF
  generalize F32.seen (fun a b => F32.specB a b && F32.sgn a b) x (fun _ => one) K = m at h' hmF
  have hT := F32.sumTo_le x (fun _ => one) K
  set T := F32.sumTo x (fun _ => one) K with hTdef
  have hK' : (K : ℤ) ≤ 2 ^ 20 := by exact_mod_cast hK.le
  have hKl : (K : ℤ) * 2 ^ 554 < 2 ^ (z.B * z.N) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hK' (by positivity)) (by rw [← pow_add]; exact pow_lt_pow_right₀ (by norm_num) (by decide))
  have hG : (K : ℤ) * (z.J * 2 ^ z.B) ≤ 3 * 2 ^ 52 := by
    have : ((z.J : ℤ) * 2 ^ z.B) = 3 * 2 ^ 32 := by norm_num [W32.onC, Sizes.B]
    rw [this]; nlinarith
  have hg : ∀ i, |g i| ≤ 3 * 2 ^ 52 := fun i => (h'.small i).trans hG
  have hT2 := abs_lt.1 (lt_of_le_of_lt hT hKl)
  -- the walk
  rw [ans]; simp only [fin, walk, sq, run_seq]
  obtain ⟨s1, r1, v1, o1, w1⟩ := One.run_set z.N 14 (l 0) (S0.setV 36 (BitVec.ofNat 64 K))
  rw [r1]
  obtain ⟨s2, r2, v2, o2, w2⟩ := One.run_set z.N 15 (l 0) s1
  rw [r2]
  obtain ⟨s3, D, c, r3, w3, o3, k3, b3⟩ := walk_sign F32.ok_onC hg s2 (by rw [w2, w1]; exact h'.boxes)
    (by rw [v2]; show (BitVec.ofNat 64 0 : BitVec 64) = ones 64 false; decide) (by rw [o2 14 (by decide), v1]; show (BitVec.ofNat 64 0 : BitVec 64) = BitVec.ofInt 64 0; decide) z.N le_rfl
  have hc : c = if decide (T < 0) then -1 else 0 := by
    have e := k3.sum; simp only [Bool.false_eq_true, if_false] at e; rw [h'.sum] at e
    have hl : (D : ℤ) < 2 ^ (z.B * z.N) := by exact_mod_cast k3.low
    have h0 : (0:ℤ) ≤ D := by positivity
    generalize (2:ℤ) ^ (z.B * z.N) = Q at *
    by_cases hneg : T < 0
    · simp only [hneg, decide_true, if_true]
      have a1 : c < 0 := by by_contra hc; have := mul_nonneg (not_lt.1 hc) (by linarith : (0:ℤ) ≤ Q); linarith
      have a2 : -2 < c := by by_contra hc; nlinarith
      omega
    · simp only [hneg, decide_false, Bool.false_eq_true, if_false]
      have a1 : -1 < c := by by_contra hc; nlinarith
      have a2 : c < 1 := by by_contra hc; nlinarith
      omega
  have r3' : (Stm.loop 13 z.N (Whole.digit z)).run z.N s2 = s3 := r3
  rw [r3']
  obtain ⟨s4, r4, v4, o4, w4⟩ := One.run_set (W := 64) z.N 15 (v 14) s3
  have v4' : s4.v 15 = ones z.W (decide (T < 0)) := by rw [v4]; show s3.v 14 = _; rw [k3.carry, hc]; rfl
  rw [r4]
  obtain ⟨s5, r5, v5, o5, w5⟩ := One.run_set (W := 64) z.N 14 (l 0) s4
  rw [r5]
  have old : ∀ j, j ≠ 13 → j ≠ 14 → j ≠ 15 → j ≠ 16 → j ≠ 17 → s5.v j = (S0.setV 36 (BitVec.ofNat 64 K)).v j := fun j a1 a2 a3 a4 a5 => by
    rw [o5 j a2, o4 j a3, o3 j a1 a2 a4 a5, o2 j a3, o1 j a2]
  obtain ⟨s6, D', c', r6, w6, o6, k6, b6, q6⟩ := walk_keep3 F32.ok_onC hg (decide (T < 0)) s5 (by rw [w5, w4, w3, w2, w1]; exact h'.boxes)
    (by rw [o5 15 (by decide), v4']) (by rw [v5]; show (BitVec.ofNat 64 0 : BitVec 64) = BitVec.ofInt 64 0; decide)
    (fun j hj => by
      rcases hj with ⟨a, b⟩ | rfl | rfl
      · rw [old j (by omega) (by omega) (by omega) (by omega) (by omega), setV_ne _ _ (by omega), h'.later j (by omega) (by omega)]; rfl
      · rw [old 33 (by decide) (by decide) (by decide) (by decide) (by decide), setV_ne _ _ (by decide), h33]; rfl
      · rw [old 34 (by decide) (by decide) (by decide) (by decide) (by decide), setV_ne _ _ (by decide), h34]; rfl) z.N le_rfl
  have r6' : (Stm.loop 13 z.N (Stm.seq (Whole.digit z) keep3)).run z.N s5 = s6 := r6
  rw [r6']
  have hD : D' = T.natAbs := by
    have e := k6.sum
    have e1 : ∑ j ∈ Finset.range z.N, (if decide (T < 0) then -g j else g j) * 2 ^ (z.B * j) = |T| := by
      by_cases hneg : T < 0
      · simp only [hneg, decide_true, if_true, neg_mul, Finset.sum_neg_distrib, h'.sum, abs_of_neg hneg]
      · simp only [hneg, decide_false, Bool.false_eq_true, if_false, h'.sum, abs_of_nonneg (not_lt.1 hneg)]
    rw [e1] at e
    have hl : (D' : ℤ) < 2 ^ (z.B * z.N) := by exact_mod_cast k6.low
    have h0 : (0:ℤ) ≤ D' := by positivity
    have h3 : |T| < 2 ^ (z.B * z.N) := lt_of_le_of_lt hT hKl
    have h4 := abs_nonneg T
    have hc' : c' = 0 := by
      generalize (2:ℤ) ^ (z.B * z.N) = Q at *
      have a1 : -1 < c' := by by_contra hc; nlinarith
      have a2 : c' < 1 := by by_contra hc; nlinarith
      omega
    rw [hc', zero_mul, add_zero] at e; zify; exact e.symm
  -- the three parts
  have hB32 : z.B = 32 := by decide
  have hBN : z.B * z.N = 608 := by decide
  have hlow : D' < 2 ^ 608 := by have := k6.low; rwa [hBN] at this
  have hhi : (s6.v 18).toNat < 2 ^ 32 := by have := q6.hhi; rwa [hB32] at this
  have hlo : (s6.v 19).toNat < 2 ^ 32 := by have := q6.hlo; rwa [hB32] at this
  have hlo2 : (s6.v 33).toNat < 2 ^ 32 := by have := q6.hlo2; rwa [hB32] at this
  obtain ⟨sA, rA, wA, oA, cA⟩ := stageA_run z.N s6 hhi
  rw [rA]
  obtain ⟨sB, rB, wB, oB, cB⟩ := stageB_run z.N sA
  rw [rB]
  obtain ⟨sC, rC, wC, oC, cC⟩ := stageC_run z.N sB
  rw [rC]
  unfold last; rw [run_set_v]
  -- what the last part reads
  have gs : ∀ j, j < 13 ∨ j = 15 ∨ j = 18 ∨ j = 36 → sC.v j = s6.v j := fun j hj => by
    rw [oC j (by omega), oB j (by omega) (by omega) (by omega), oA j (by omega) (by omega) (by omega) (by omega) (by omega)]
  have g6 : ∀ j, j < 13 → s6.v j = S0.v j := fun j hj => by
    rw [o6 j (Or.inl hj), old j (by omega) (by omega) (by omega) (by omega) (by omega), setV_ne _ _ (by omega)]
  have g36 : s6.v 36 = BitVec.ofNat 64 K := by
    rw [o6 36 (by omega), old 36 (by decide) (by decide) (by decide) (by decide) (by decide), setV_same]
  have g15 : s6.v 15 = ones z.W (decide (T < 0)) := by rw [o6 15 (by omega), o5 15 (by decide), v4']
  have tK : (BitVec.ofNat 64 K).toNat = K := One.tn_lit K (by omega)
  have e36 : ((v 36).run z.N sC).toNat = K := by rw [ev_var, gs 36 (by omega), g36, tK]
  have e10 : ((v 10).run z.N sC).toNat = n.toNat := by rw [ev_var, gs 10 (by omega), g6 10 (by omega)]; exact h'.fn
  have e11 : ((v 11).run z.N sC).toNat = p.toNat := by rw [ev_var, gs 11 (by omega), g6 11 (by omega)]; exact h'.fp
  have e12 : ((v 12).run z.N sC).toNat = m.toNat := by rw [ev_var, gs 12 (by omega), g6 12 (by omega)]; exact h'.fm
  have e18 : ((v 18).run z.N sC).toNat = (s6.v 18).toNat := by rw [ev_var, gs 18 (by omega)]; rfl
  have e15 : ((v 15).run z.N sC).toNat = (ones z.W (decide (T < 0))).toNat := by rw [ev_var, gs 15 (by omega), g15]; rfl
  have e50 : ((v 50).run z.N sC).toNat = (sC.v 50).toNat := rfl
  have eF : ((B .or (v 10) (B .and (v 11) (v 12))).run z.N sC).toNat = (n || p && m).toNat := by
    rw [ev_or e10 (ev_and e11 e12), flags3]
  have eR : ((B .or (v 50) (B .and (v 15) (l (2 ^ 31)))).run z.N sC).toNat = (sC.v 50).toNat ||| (if decide (T < 0) then 2 ^ 31 else 0) := by
    rw [ev_or e50 (ev_and e15 (ev_lit (2 ^ 31) (by norm_num))), ones_and]
  have hX := One.sel_num (ev_eq e36 (ev_lit 0 (by norm_num))) (ev_lit 0x7fc00000 (by norm_num))
    (One.sel_num eF (ev_lit 0x7fc00000 (by norm_num)) (One.sel_num e11 (ev_lit 0x7f800000 (by norm_num))
      (One.sel_num e12 (ev_lit 0xff800000 (by norm_num)) (One.sel_num e18 eR (ev_lit 0 (by norm_num))))))
  -- the cases of the definition
  have infE : ∀ a : BitVec 32, F32.isInf a → F32.expo a = 255 := fun a h => h.1
  have nanNot : ∀ a : BitVec 32, F32.expo a = 255 → ¬ F32.isNaN a → F32.isInf a := fun a h1 h2 => ⟨h1, by
    unfold F32.isNaN at h2; push_neg at h2; exact h2 h1⟩
  unfold F32.MeanDef
  split_ifs with hA hB hC
  · -- NaN
    apply sw_eq; rw [hX, show (0x7fc00000 : BitVec 32).toNat = 0x7fc00000 from rfl]
    rcases hA with hK0 | hN | ⟨⟨k1, hk1, hP⟩, ⟨k2, hk2, hM⟩⟩
    · simp [hK0]
    · have : n = true := hnF.2 hN
      simp [this]
    · have a1 : p = true := hpF.2 ⟨k1, hk1, infE _ hP.1, hP.2⟩
      have a2 : m = true := hmF.2 ⟨k2, hk2, infE _ hM.1, hM.2⟩
      simp [a1, a2]
  · -- +inf
    have hK0 : K ≠ 0 := fun h => hA (Or.inl h)
    have hN : ∀ k < K, ¬ F32.isNaN (x k) := fun k hk h => hA (Or.inr (Or.inl ⟨k, hk, h⟩))
    have hPM := fun h => hA (Or.inr (Or.inr h))
    have a0 : n = false := by rw [← Bool.not_eq_true, hnF]; rintro ⟨k, hk, h⟩; exact hN k hk h
    have a1 : p = true := by obtain ⟨k, hk, h1⟩ := hB; exact hpF.2 ⟨k, hk, infE _ h1.1, h1.2⟩
    have a2 : m = false := by
      rw [← Bool.not_eq_true, hmF]; rintro ⟨k, hk, h1, h2⟩
      exact hPM ⟨hB, ⟨k, hk, nanNot _ h1 (hN k hk), h2⟩⟩
    apply sw_eq; rw [hX, show (0x7f800000 : BitVec 32).toNat = 0x7f800000 from rfl]; simp [hK0, a0, a1, a2]
  · -- -inf
    have hK0 : K ≠ 0 := fun h => hA (Or.inl h)
    have hN : ∀ k < K, ¬ F32.isNaN (x k) := fun k hk h => hA (Or.inr (Or.inl ⟨k, hk, h⟩))
    have a0 : n = false := by rw [← Bool.not_eq_true, hnF]; rintro ⟨k, hk, h⟩; exact hN k hk h
    have a1 : p = false := by
      rw [← Bool.not_eq_true, hpF]; rintro ⟨k, hk, h1, h2⟩
      exact hB ⟨k, hk, nanNot _ h1 (hN k hk), h2⟩
    have a2 : m = true := by obtain ⟨k, hk, h1⟩ := hC; exact hmF.2 ⟨k, hk, infE _ h1.1, h1.2⟩
    apply sw_eq; rw [hX, show (0xff800000 : BitVec 32).toNat = 0xff800000 from rfl]; simp [hK0, a0, a1, a2]
  · -- finite
    have hK0 : K ≠ 0 := fun h => hA (Or.inl h)
    have hN : ∀ k < K, ¬ F32.isNaN (x k) := fun k hk h => hA (Or.inr (Or.inl ⟨k, hk, h⟩))
    have no255 : ∀ k < K, F32.expo (x k) ≠ 255 := by
      intro k hk he
      by_cases hs : F32.neg (x k) = true
      · exact hC ⟨k, hk, nanNot _ he (hN k hk), hs⟩
      · exact hB ⟨k, hk, nanNot _ he (hN k hk), by simpa using hs⟩
    have a0 : n = false := by rw [← Bool.not_eq_true, hnF]; rintro ⟨k, hk, h⟩; exact hN k hk h
    have a1 : p = false := by rw [← Bool.not_eq_true, hpF]; rintro ⟨k, hk, h1, -⟩; exact no255 k hk h1
    have a2 : m = false := by rw [← Bool.not_eq_true, hmF]; rintro ⟨k, hk, h1, -⟩; exact no255 k hk h1
    have hKp : 0 < K := Nat.pos_of_ne_zero hK0
    set S := ∑ k ∈ Finset.range K, F32.units (x k) with hSdef
    have hTS : T = S * 2 ^ 149 := by
      rw [hTdef]; unfold F32.sumTo; rw [hSdef, Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk => ?_
      show F32.prodZ (x k) one = _
      unfold F32.prodZ; rw [if_neg (by rw [specB_one]; exact no255 k (Finset.mem_range.1 hk)), units_one]
    have hv : (Exp.run z.N sC (Exp.sel (B .eq (v 36) (l 0)) (l 0x7fc00000) (Exp.sel (B .or (v 10) (B .and (v 11) (v 12))) (l 0x7fc00000)
        (Exp.sel (v 11) (l 0x7f800000) (Exp.sel (v 12) (l 0xff800000) (Exp.sel (v 18) (B .or (v 50) (B .and (v 15) (l (2 ^ 31)))) (l 0))))))).toNat =
        if (s6.v 18).toNat ≠ 0 then (sC.v 50).toNat ||| (if decide (T < 0) then 2 ^ 31 else 0) else 0 := by
      rw [hX]; simp [hK0, a0, a1, a2]
    by_cases hz : (s6.v 18).toNat = 0
    · -- a sum of 0
      have hD0 : D' = 0 := (q6.hi0 hz).1
      have hT0 : T = 0 := by rw [hD] at hD0; exact Int.natAbs_eq_zero.1 hD0
      have hS0 : S = 0 := by rw [hTS] at hT0; exact (mul_eq_zero.1 hT0).resolve_right (by positivity)
      refine ⟨F64.pack false 0, F64.Q61.pack false 0, ?_, ?_, ?_⟩
      · rw [hS0, zero_mul]; exact r64_zero
      · rw [units64_zero]; exact F64.quot_from_sticky 0 K hKp _ (by rw [stickyZ_zero]; exact q61_zero)
      · convert d_zero using 2
        · exact units64q_zero
        · apply sw_eq; rw [hv, if_neg (by simpa using hz)]; decide
    · -- the three roundings
      obtain ⟨rr, e, hrr, hst⟩ := q6.top
      rw [hB32] at e hrr; rw [show 2 * 32 = 64 from rfl] at e
      have hat : (s6.v 21).toNat ≤ 18 := by
        by_contra hc'
        have a1 : 2 ^ 608 ≤ 2 ^ (32 * (s6.v 21).toNat) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have a2 : 2 ^ 64 * 2 ^ (32 * (s6.v 21).toNat) ≤ D' * 2 ^ 64 := by
          rw [e]
          calc 2 ^ 64 * 2 ^ (32 * (s6.v 21).toNat) ≤ ((s6.v 18).toNat * 2 ^ 64 + (s6.v 19).toNat * 2 ^ 32 + (s6.v 33).toNat) * 2 ^ (32 * (s6.v 21).toNat) :=
                Nat.mul_le_mul_right _ (by omega)
            _ ≤ _ := Nat.le_add_right _ _
        have a3 : 2 ^ (32 * (s6.v 21).toNat) ≤ D' :=
          Nat.le_of_mul_le_mul_left (show 2 ^ 64 * 2 ^ (32 * (s6.v 21).toNat) ≤ 2 ^ 64 * D' by rw [mul_comm (2 ^ 64) D']; exact a2) (by positivity)
        omega
      obtain ⟨hRA, mA1, mA2⟩ := cA D' rr hz e hrr hst hlo hlo2 hat
      have g36A : (sA.v 36).toNat = K := by rw [oA 36 (by decide) (by decide) (by decide) (by decide) (by decide), g36, tK]
      obtain ⟨hRB, mB1, mB2⟩ := cB (by rw [g36A]; exact hK0) (by rw [g36A]; exact hK) mA1 mA2
      rw [g36A] at hRB
      obtain ⟨hRC, mC1⟩ := cC mB1 mB2
      have mA63 : (sA.v 37).toNat < 2 ^ 63 := by omega
      have mB63 : (sB.v 46).toNat < 2 ^ 63 := by omega
      have p149 : (0:ℤ) < 2 ^ 149 := by positivity
      have p925 : (0:ℤ) < 2 ^ 925 := by positivity
      have sgnz : decide (S * 2 ^ 925 < 0) = decide (T < 0) := by
        rw [hTS]; exact decide_eq_decide.2 ((neg_mul_pos p925).trans (neg_mul_pos p149).symm)
      set a := F64.pack (decide (S * 2 ^ 925 < 0)) (sA.v 37).toNat with ha
      set b := F64.Q61.pack (decide (F64.units a < 0)) (sB.v 46).toNat with hb
      have sa : decide (F64.units a < 0) = decide (T < 0) := by rw [ha, sign_units_pack _ mA63 (mval_pos (by omega)), sgnz]
      have sb : decide (F64.units b < 0) = decide (T < 0) := by
        rw [show F64.units b = F64.units (F64.pack (decide (F64.units a < 0)) (sB.v 46).toNat) from rfl, sign_units_pack _ mB63 (mval_pos (by omega)), sa]
      refine ⟨a, b, ?_, ?_, ?_⟩
      · refine hRA _ ?_
        rw [Int.natAbs_mul, hD, hTS, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, show Int.natAbs 2 = 2 from rfl, mul_assoc, ← pow_add]
      · exact F64.quot_from_sticky _ K hKp b (hRB _ (natAbs_units_pack _ mA63))
      · have hC' := hRC (F64.units b) (natAbs_units_pack (m := (sB.v 46).toNat) _ mB63)
        rw [sb] at hC'
        have mC31 : (sC.v 50).toNat < 2 ^ 31 := by omega
        convert hC' using 2
        apply sw_eq; rw [hv, if_pos hz, F32.D.toNat_pack _ mC31]
        by_cases hneg : T < 0
        · rw [if_pos (by simpa using hneg)]; exact or_top mC31
        · rw [if_neg (by simpa using hneg), Nat.or_zero, Nat.add_zero]

end One.G.MN

namespace One.C

theorem mean_fits : One.G.MN.prog.fits 64 = true := by decide +kernel

/-- **The letters of `mean32.c` mean the answer of `MeanDef`, for up to 2^20 - 1 numbers.** -/
theorem letters_right_mean (x y : ℕ → BitVec 32) (K : ℕ) (hK : K < 2 ^ 20) :
    ∃ f r, readBackT .u32 .u32 (lettersT .u32 .u32 (ofProg 64 One.G.MN.prog)) = some f ∧ f.answerW 64 32 32 x y K = some r ∧
      F32.MeanDef x K r :=
  ⟨ofProg 64 One.G.MN.prog, _, readBack_lettersT _ _ _, ofProg_rightW _ mean_fits 32 32 x y K (by omega), One.G.MN.mean_right x y K hK⟩

end One.C
