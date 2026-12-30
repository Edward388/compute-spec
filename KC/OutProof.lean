import KC.Out
import Mathlib.Data.Int.Log

/-!
# The output circuit: a decided answer is the rounded true value

`finish_sound`: for every real `y` between `m - err` and `m + err`, if "not sure" is 0 the printed exponent field and fraction are those of `y` rounded once
to `q` significant bits, half to even; infinity if and only if printed so and the rounded value is too large; results below the smallest normal number are never decided.
-/
namespace KC.Hw

/-- Nearest integer, half to even. -/
noncomputable def rndEven (z : ℝ) : ℤ :=
  if z - ⌊z⌋ < 1 / 2 then ⌊z⌋ else if 1 / 2 < z - ⌊z⌋ then ⌊z⌋ + 1 else if Even ⌊z⌋ then ⌊z⌋ else ⌊z⌋ + 1

theorem rndEven_mono : Monotone rndEven := by
  intro a b h
  have f := Int.floor_le_floor h
  have a1 : rndEven a ≤ ⌊a⌋ + 1 := by unfold rndEven; split_ifs <;> omega
  have b1 : ⌊b⌋ ≤ rndEven b := by unfold rndEven; split_ifs <;> omega
  rcases eq_or_lt_of_le f with g | g
  · unfold rndEven; rw [g]
    split_ifs <;> first | omega | (exfalso; linarith)
  · omega

/-- `y > 0` rounded to `q` significant bits, half to even, no limits for the exponent. -/
noncomputable def rndTo (q : ℕ) (y : ℝ) : ℝ :=
  rndEven (y / 2 ^ (Int.log 2 y - ((q : ℤ) - 1))) * 2 ^ (Int.log 2 y - ((q : ℤ) - 1))

theorem log_eq {y : ℝ} {p : ℤ} (h1 : (2:ℝ) ^ p ≤ y) (h2 : y < 2 ^ (p + 1)) : Int.log 2 y = p := by
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) h1
  apply le_antisymm
  · have := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) y0).1 (by exact_mod_cast h2); omega
  · exact (Int.zpow_le_iff_le_log (b := 2) (by norm_num) y0).1 (by exact_mod_cast h1)

/-- The same on whole numbers, as the circuit computes it: `X / 2^k`. -/
def rne (X k : ℕ) : ℕ := X / 2 ^ k + if X / 2 ^ (k - 1) % 2 = 1 ∧ (X % 2 ^ (k - 1) ≠ 0 ∨ X / 2 ^ k % 2 = 1) then 1 else 0

theorem rne_real (X k : ℕ) (hk : 1 ≤ k) : ((rne X k : ℕ) : ℤ) = rndEven ((X : ℝ) / 2 ^ k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  set P := 2 ^ j with hP
  have P0 : 0 < P := by positivity
  have e2 : 2 ^ (j + 1) = P * 2 := by rw [pow_succ]
  have t1 : X / 2 ^ (j + 1) = X / P / 2 := by rw [e2, Nat.div_div_eq_div_mul]
  set u := X / P with hu
  set r := X % P with hr
  have hX : X = P * u + r := (Nat.div_add_mod X P).symm
  have hr' : r < P := Nat.mod_lt _ P0
  set t := u / 2 with ht
  have hu2 : u = 2 * t + u % 2 := (Nat.div_add_mod u 2).symm
  have h2 : u % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have PR : (0:ℝ) < P := by exact_mod_cast P0
  have rR : (r:ℝ) < P := by exact_mod_cast hr'
  have r0 : (0:ℝ) ≤ r := by positivity
  have z : (X : ℝ) / 2 ^ (j + 1) = t + ((u % 2 : ℕ) + r / P) / 2 := by
    have : (2:ℝ) ^ (j + 1) = P * 2 := by exact_mod_cast e2
    rw [this, hX]; nth_rewrite 1 [hu2]; push_cast; field_simp; ring
  have q1 : (r:ℝ) / P < 1 := (div_lt_one PR).2 rR
  have q0 : (0:ℝ) ≤ r / P := by positivity
  have h2R : ((u % 2 : ℕ):ℝ) ≤ 1 := by exact_mod_cast (by omega : u % 2 ≤ 1)
  have h0R : (0:ℝ) ≤ ((u % 2 : ℕ):ℝ) := by positivity
  have fl : ⌊(X : ℝ) / 2 ^ (j + 1)⌋ = (t : ℤ) := by
    rw [z, Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
  have fr : (X : ℝ) / 2 ^ (j + 1) - ((t : ℤ) : ℝ) = ((u % 2 : ℕ) + r / P) / 2 := by rw [z]; push_cast; ring
  have L : ((u % 2 : ℕ) + (r:ℝ) / P) / 2 < 1 / 2 → rndEven ((X : ℝ) / 2 ^ (j + 1)) = t := fun h => by
    unfold rndEven; rw [fl, fr]; exact if_pos h
  have U : 1 / 2 < ((u % 2 : ℕ) + (r:ℝ) / P) / 2 → rndEven ((X : ℝ) / 2 ^ (j + 1)) = t + 1 := fun h => by
    unfold rndEven; rw [fl, fr]; exact (if_neg (not_lt.2 h.le)).trans (if_pos h)
  have M : ((u % 2 : ℕ) + (r:ℝ) / P) / 2 = 1 / 2 → rndEven ((X : ℝ) / 2 ^ (j + 1)) = if Even (t:ℤ) then (t:ℤ) else t + 1 := fun h => by
    unfold rndEven; rw [fl, fr]; exact (if_neg (not_lt.2 h.ge)).trans (if_neg (not_lt.2 h.le))
  have N1 : (u % 2 = 1 ∧ (r ≠ 0 ∨ t % 2 = 1)) → rne X (j + 1) = t + 1 := fun h => by
    unfold rne; rw [t1, Nat.add_sub_cancel, ← hP, ← hu, ← hr]; exact congrArg (t + ·) (if_pos h)
  have N0 : ¬ (u % 2 = 1 ∧ (r ≠ 0 ∨ t % 2 = 1)) → rne X (j + 1) = t := fun h => by
    unfold rne; rw [t1, Nat.add_sub_cancel, ← hP, ← hu, ← hr]; exact congrArg (t + ·) (if_neg h)
  rcases (by omega : u % 2 = 0 ∨ u % 2 = 1) with c | c
  · rw [N0 (fun h => by omega), L (by rw [c]; push_cast; linarith)]
  · by_cases d : r = 0
    · have d' : ((u % 2 : ℕ) + (r:ℝ) / P) / 2 = 1 / 2 := by rw [c, d]; norm_num
      rw [M d']
      by_cases ev : t % 2 = 1
      · rw [N1 ⟨c, Or.inr ev⟩, if_neg (by rw [Int.even_iff]; omega)]; push_cast; ring
      · rw [N0 (fun h => h.2.elim (fun k => k d) ev), if_pos (by rw [Int.even_iff]; omega)]
    · have d' : (0:ℝ) < r / P := div_pos (by exact_mod_cast Nat.pos_of_ne_zero d) PR
      rw [N1 ⟨c, Or.inl d⟩, U (by rw [c]; push_cast; linarith)]; push_cast; ring

theorem roundTop_eq {W q X : ℕ} (hq : 1 ≤ q) (hqW : q + 1 ≤ W) (hW : W < 2 ^ 32) (hX : X < 2 ^ W) :
    roundTop natOps W q X = rne X (W - q) := by
  have s1 : (W - q) % 2 ^ 32 = W - q := Nat.mod_eq_of_lt (by omega)
  have s2 : (W - q - 1) % 2 ^ 32 = W - q - 1 := Nat.mod_eq_of_lt (by omega)
  have s3 : (q + 1) % 2 ^ 32 = q + 1 := Nat.mod_eq_of_lt (by omega)
  have top : X / 2 ^ (W - q) < 2 ^ q := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; rwa [show q + (W - q) = W by omega]
  have top' : X / 2 ^ (W - q) % 2 ^ (q + 1) = X / 2 ^ (W - q) := Nat.mod_eq_of_lt (top.trans (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have rest : X * 2 ^ (q + 1) % 2 ^ W = 0 ↔ X % 2 ^ (W - q - 1) = 0 := by
    have : 2 ^ W = 2 ^ (W - q - 1) * 2 ^ (q + 1) := by rw [← pow_add]; congr 1; omega
    rw [this, Nat.mul_mod_mul_right]; constructor
    · intro h; rcases Nat.mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h (by positivity)
    · intro h; rw [h, zero_mul]
  have fin : ∀ i, i ≤ 1 → (X / 2 ^ (W - q) + i) % 2 ^ (q + 1) = X / 2 ^ (W - q) + i := fun i hi =>
    Nat.mod_eq_of_lt (by have := pow_succ 2 q; omega)
  unfold rne roundTop
  simp only [natOps, or1, s1, s2, s3, pow_one, top', Nat.zero_mod]
  have h1 : X / 2 ^ (W - q - 1) % 2 = 0 ∨ X / 2 ^ (W - q - 1) % 2 = 1 := by omega
  have h2 : X / 2 ^ (W - q) % 2 = 0 ∨ X / 2 ^ (W - q) % 2 = 1 := by omega
  have f1 := fin 1 le_rfl
  by_cases b : X % 2 ^ (W - q - 1) = 0
  · have b' := rest.2 b
    rcases h1 with a | a <;> rcases h2 with c | c <;> simp [a, b, b', c, top', f1]
  · have b' : ¬ X * 2 ^ (q + 1) % 2 ^ W = 0 := fun h => b (rest.1 h)
    rcases h1 with a | a <;> rcases h2 with c | c <;> simp [a, b, b', c, top', f1]

theorem lead_spec (W cb : ℕ) (hW : 1 ≤ W) : ∀ (J v c : ℕ), J < 32 → v < 2 ^ W → c < 2 ^ cb → 1 ≤ v → 2 ^ (W - 2 ^ (J + 1)) ≤ v →
    ∃ n, lead natOps W cb J (v, c) = (v * 2 ^ n, (c + n) % 2 ^ cb) ∧ v * 2 ^ n < 2 ^ W ∧ 2 ^ (W - 1) ≤ v * 2 ^ n := by
  have go : ∀ (d v : ℕ), v < 2 ^ (W - d) → d ≤ W → v * 2 ^ d < 2 ^ W := fun d v h hd => by
    calc v * 2 ^ d < 2 ^ (W - d) * 2 ^ d := Nat.mul_lt_mul_of_pos_right h (by positivity)
      _ = 2 ^ W := by rw [← pow_add]; congr 1; omega
  have small : ∀ d v : ℕ, 1 ≤ v → v < 2 ^ (W - d) → d ≤ W := fun d v h1 h => by
    by_contra q; rw [show W - d = 0 by omega] at h; omega
  intro J
  induction J with
  | zero =>
    intro v c _ hv hc h1 h
    have l1 : 2 ^ (W - 1) % 2 ^ W = 2 ^ (W - 1) := Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
    by_cases g : v < 2 ^ (W - 1)
    · have k := go 1 v g hW
      refine ⟨1, ?_, k, ?_⟩
      · simp only [lead, natOps, l1, if_pos g, one_ne_zero, if_false]
        simp only [show 1 % 2 ^ 32 = 1 from rfl, Nat.mod_mod, Nat.mod_eq_of_lt k, Nat.add_mod_mod]
      · rcases Nat.lt_or_ge W 2 with w2 | w2
        · rw [show W - 1 = 0 by omega]; have : 0 < v * 2 ^ 1 := by positivity
          rw [pow_zero]; omega
        · calc 2 ^ (W - 1) = 2 ^ (W - 2 ^ (0 + 1)) * 2 ^ 1 := by rw [← pow_add]; congr 1; simp; omega
            _ ≤ v * 2 ^ 1 := Nat.mul_le_mul_right _ h
    · refine ⟨0, ?_, by simpa using hv, by simpa using (not_lt.1 g)⟩
      simp only [lead, natOps, l1, if_neg g, if_true, pow_zero, mul_one, add_zero, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hc]
  | succ j ih =>
    intro v c hj hv hc h1 h
    set d := 2 ^ (j + 1) with hd
    have d1 : 1 ≤ d := Nat.one_le_two_pow
    have d32 : d % 2 ^ 32 = d := Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have dd : 2 ^ (j + 1 + 1) = d + d := by rw [pow_succ]; omega
    have l1 : 2 ^ (W - d) % 2 ^ W = 2 ^ (W - d) := Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
    by_cases g : v < 2 ^ (W - d)
    · have dW := small d v h1 g
      have k := go d v g dW
      have inv : 2 ^ (W - d) ≤ v * 2 ^ d := by
        rw [dd] at h
        calc 2 ^ (W - d) ≤ 2 ^ (W - (d + d)) * 2 ^ d := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ v * 2 ^ d := Nat.mul_le_mul_right _ h
      obtain ⟨n, e, a, b⟩ := ih (v * 2 ^ d) ((c + d) % 2 ^ cb) (by omega) k (Nat.mod_lt _ (by positivity)) (Nat.mul_pos h1 (by positivity)) inv
      refine ⟨d + n, ?_, by rw [pow_add, ← mul_assoc]; exact a, by rw [pow_add, ← mul_assoc]; exact b⟩
      have : lead natOps W cb (j + 1) (v, c) = lead natOps W cb j (v * 2 ^ d, (c + d) % 2 ^ cb) := by
        simp only [lead, natOps, ← hd, l1, if_pos g, one_ne_zero, if_false, d32, Nat.mod_mod, Nat.mod_eq_of_lt k, Nat.add_mod_mod]
      rw [this, e, pow_add, ← mul_assoc, Nat.mod_add_mod, add_assoc]
    · obtain ⟨n, e, a, b⟩ := ih v c (by omega) hv hc h1 (not_lt.1 g)
      refine ⟨n, ?_, a, b⟩
      have : lead natOps W cb (j + 1) (v, c) = lead natOps W cb j (v, c) := by
        simp only [lead, natOps, ← hd, l1, if_neg g, if_true, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hc]
      rw [this, e]

/-- `y` rounded once is the number with exponent field `ex` and fraction `f` (`x` and `q-1` bits); `c`: the field minus the place of the leading one, in units in which `y` is given.
The largest field means: too large for the format, printed as infinity. -/
def IsBf (q x : ℕ) (c : ℤ) (y : ℝ) (ex f : ℕ) : Prop :=
  0 < y ∧ ((1 ≤ ex ∧ ex < 2 ^ x - 1 ∧ f < 2 ^ (q - 1) ∧ rndTo q y = (2 ^ (q - 1) + f : ℕ) * 2 ^ ((ex : ℤ) - c - ((q : ℤ) - 1))) ∨
    (ex = 2 ^ x - 1 ∧ f = 0 ∧ (2:ℝ) ^ (((2 ^ x - 1 : ℕ) : ℤ) - c) ≤ rndTo q y))

/-- **A decided answer is the rounded true value.** `sg` is the offset as a signed number. -/
theorem finish_sound {W cb J q x ew off s m e err big : ℕ} {sg : ℤ} (hq : 2 ≤ q) (hqW : q + 1 ≤ W) (hW : W < 2 ^ 32) (hJ : J < 32)
    (hJW : W ≤ 2 ^ (J + 1)) (hcb : W ≤ 2 ^ cb) (hcb' : cb ≤ ew + 2) (hx : 2 ≤ x) (hxe : x ≤ ew + 1) (hew : ew + 1 < 2 ^ 32) (hm : m + err < 2 ^ W)
    (hoff : ((off : ℕ) : ℤ) = sg ∨ ((off : ℕ) : ℤ) = sg + 2 ^ (ew + 2)) (hoff' : off < 2 ^ (ew + 2)) (lo : (W : ℤ) ≤ e + sg + 2 ^ (ew + 1)) (up : (e : ℤ) + sg + 1 < 2 ^ (ew + 1)) :
    ∀ S ex f, finish natOps true W cb J q x ew off s m e err big = [S, ex, f, 0] →
      S = s ∧ big = 0 ∧ ((m = 0 ∧ err = 0 ∧ ex = 0 ∧ f = 0) ∨
        ∀ y : ℝ, (m : ℝ) - err ≤ y → y ≤ m + err → IsBf q x (e + sg - ((W : ℤ) - 1)) y ex f) := by
  intro S ex f h
  have W1 : 1 ≤ W := by omega
  have me : (m + err) % 2 ^ W = m + err := Nat.mod_eq_of_lt hm
  have mm : m % 2 ^ W = m := Nat.mod_eq_of_lt (by omega)
  have em : err % 2 ^ W = err := Nat.mod_eq_of_lt (by omega)
  have cbp : 0 < 2 ^ cb := by positivity
  -- names for the parts of the circuit
  unfold finish at h
  simp only [if_true] at h
  have hadd : natOps.add W m err = m + err := me
  have l0 : natOps.lit cb 0 = 0 := Nat.zero_mod _
  rw [hadd, l0] at h
  by_cases z : m + err = 0
  · have m0 : m = 0 := by omega
    have e0 : err = 0 := by omega
    subst m0; subst e0
    simp only [natOps, or1, List.cons.injEq, and_true] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp at h2 h3 h4
    refine ⟨h1.symm, ?_, Or.inl ⟨rfl, rfl, ?_, ?_⟩⟩
    · by_contra q; simp [q] at h4
    · exact h2.symm
    · exact h3.symm
  · obtain ⟨n, le, ln, l2⟩ := lead_spec W cb W1 J (m + err) 0 hJ hm cbp (by omega) (by rw [show W - 2 ^ (J + 1) = 0 by omega]; simpa using (by omega : 1 ≤ m + err))
    have nW : n < W := by
      by_contra q
      have : 2 ^ W ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (not_lt.1 q)
      have : 2 ^ n ≤ (m + err) * 2 ^ n := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have nm : (0 + n) % 2 ^ cb = n := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [nm] at le
    rw [le] at h
    simp only [List.cons.injEq, and_true] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    set X := (m + err) * 2 ^ n with hX
    rw [roundTop_eq (by omega : 1 ≤ q) hqW hW ln] at h2 h3 h4
    set a := rne X (W - q) with ha
    set E := natOps.add (ew + 2) (natOps.sub (ew + 2) (natOps.add (ew + 2) e (natOps.lit (ew + 2) off)) n) (natOps.shr 1 a (natOps.lit 32 q)) with hE
    set b := roundTop natOps W q (natOps.shl W (natOps.sub W m err) n) with hb
    have ex0 : natOps.mux 1 (natOps.eq m (natOps.lit W 0)) (natOps.eq err (natOps.lit W 0)) (natOps.lit 1 0) = 0 := by
      by_cases c : m = 0
      · have : err ≠ 0 := by omega
        simp [natOps, c, this]
      · simp [natOps, c]
    rw [ex0] at h4
    have m0 : ∀ u v y : ℕ, natOps.mux 1 (natOps.mux 1 0 u (natOps.lit 1 0)) v y = y % 2 := fun u v y => by simp [natOps]
    rw [m0] at h4
    have o1 : ∀ u v : ℕ, or1 natOps u v % 2 = 0 → u = 0 ∧ v % 2 = 0 := fun u v k => by
      by_cases c : u = 0
      · simp [or1, natOps, c] at k ⊢; omega
      · simp [or1, natOps, c] at k
    have o2 : ∀ u v : ℕ, or1 natOps u v = 0 → u = 0 ∧ v % 2 = 0 := fun u v k => o1 u v (by rw [k])
    obtain ⟨k1, k2⟩ := o1 _ _ h4
    obtain ⟨k3, k4⟩ := o2 _ _ k1
    obtain ⟨k5, k6⟩ := o2 _ _ k3
    obtain ⟨k7, k8⟩ := o2 _ _ k5
    obtain ⟨k9, k10⟩ := o1 _ _ k4
    have e01 : ∀ u v : ℕ, natOps.eq u v % 2 = 0 → u ≠ v := fun u v k c => by simp [natOps, c] at k
    have z1 : natOps.lit 1 0 = 0 := by simp [natOps]
    have lm : err < m := by
      have := e01 _ _ k6; rw [z1] at this
      by_contra c; exact this (by simp [natOps, c])
    have ab : a = b := by
      have := e01 _ _ k2; rw [z1] at this
      by_contra c; exact this (by simp [natOps, c])
    have E0 : E ≠ 0 := by
      have := e01 _ _ k10; rwa [show natOps.lit (ew + 2) 0 = 0 by simp [natOps]] at this
    have su : natOps.sub W m err = m - err := by
      show (m + (2 ^ W - err % 2 ^ W)) % 2 ^ W = _
      rw [em, show m + (2 ^ W - err) = (m - err) + 2 ^ W by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    have ls : (m - err) * 2 ^ n ≤ X := Nat.mul_le_mul_right _ (by omega)
    have lw : natOps.shl W (natOps.sub W m err) n = (m - err) * 2 ^ n := by
      rw [su]; exact Nat.mod_eq_of_lt (lt_of_le_of_lt ls ln)
    have W32 : natOps.lit 32 (W - 1) = W - 1 := Nat.mod_eq_of_lt (by omega)
    have low1 : 2 ^ (W - 1) ≤ (m - err) * 2 ^ n := by
      have := e01 _ _ k8; rw [z1, lw, W32] at this
      by_contra c
      exact this (by show _ / 2 ^ (W - 1) % 2 ^ 1 = 0; rw [Nat.div_eq_of_lt (not_le.1 c)]; rfl)
    have bb : b = rne ((m - err) * 2 ^ n) (W - q) := by rw [hb, lw]; exact roundTop_eq (by omega) hqW hW (lt_of_le_of_lt ls ln)
    -- the leading bits
    have two : 2 ^ q = 2 ^ (q - 1) * 2 := by rw [← pow_succ]; congr 1; omega
    have q32 : natOps.lit 32 q = q := Nat.mod_eq_of_lt (by omega)
    have t1 : 2 ^ (q - 1) ≤ X / 2 ^ (W - q) := by
      rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add, show q - 1 + (W - q) = W - 1 by omega]; exact l2
    have t2 : X / 2 ^ (W - q) < 2 ^ q := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show q + (W - q) = W by omega]; exact ln
    have a1 : 2 ^ (q - 1) ≤ a := by rw [ha]; unfold rne; omega
    have a2 : a ≤ 2 ^ q := by rw [ha]; unfold rne; split_ifs <;> omega
    set r := natOps.shr 1 a (natOps.lit 32 q) with hr
    have rv : (a < 2 ^ q ∧ r = 0) ∨ (a = 2 ^ q ∧ r = 1) := by
      rcases Nat.lt_or_ge a (2 ^ q) with c | c
      · left; refine ⟨c, ?_⟩; rw [hr, q32]; show a / 2 ^ q % 2 ^ 1 = 0; rw [Nat.div_eq_of_lt c]; rfl
      · right; have : a = 2 ^ q := by omega
        refine ⟨this, ?_⟩; rw [hr, q32]; show a / 2 ^ q % 2 ^ 1 = 1; rw [this, Nat.div_self (by positivity)]; rfl
    have r1 : r ≤ 1 := by omega
    -- the exponent field
    set K := 2 ^ (ew + 1) with hK
    have MK : 2 ^ (ew + 2) = 2 * K := by rw [hK, pow_succ 2 (ew + 1)]; ring
    have K0 : 0 < K := by positivity
    have nM : n < 2 ^ (ew + 2) := lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by norm_num) hcb')
    have Elt : E < 2 ^ (ew + 2) := Nat.mod_lt _ (by positivity)
    have EK : E < K := by
      have : natOps.shr 1 E (natOps.lit 32 (ew + 1)) = 0 := k9
      by_contra c
      rw [show natOps.lit 32 (ew + 1) = ew + 1 from Nat.mod_eq_of_lt hew] at this
      have d : E / 2 ^ (ew + 1) = 1 := by rw [Nat.div_eq_iff (by positivity)]; rw [← hK]; omega
      have : E / 2 ^ (ew + 1) % 2 ^ 1 = 0 := this
      rw [d] at this; norm_num at this
    have EF : (E : ℤ) = e + sg - n + r := by
      have q1 := Nat.div_add_mod (e + off % 2 ^ (ew + 2)) (2 ^ (ew + 2))
      have q2 := Nat.div_add_mod ((e + off % 2 ^ (ew + 2)) % 2 ^ (ew + 2) + (2 ^ (ew + 2) - n % 2 ^ (ew + 2))) (2 ^ (ew + 2))
      have q3 := Nat.div_add_mod (((e + off % 2 ^ (ew + 2)) % 2 ^ (ew + 2) + (2 ^ (ew + 2) - n % 2 ^ (ew + 2))) % 2 ^ (ew + 2) + r) (2 ^ (ew + 2))
      have Ed : E = (((e + off % 2 ^ (ew + 2)) % 2 ^ (ew + 2) + (2 ^ (ew + 2) - n % 2 ^ (ew + 2))) % 2 ^ (ew + 2) + r) % 2 ^ (ew + 2) := rfl
      rw [← Ed] at q3
      rw [Nat.mod_eq_of_lt hoff'] at q1 q2 q3; rw [Nat.mod_eq_of_lt nM] at q2 q3
      generalize (e + off) / 2 ^ (ew + 2) = u1 at q1
      generalize ((e + off) % 2 ^ (ew + 2) + (2 ^ (ew + 2) - n)) / 2 ^ (ew + 2) = u2 at q2
      generalize (((e + off) % 2 ^ (ew + 2) + (2 ^ (ew + 2) - n)) % 2 ^ (ew + 2) + r) / 2 ^ (ew + 2) = u3 at q3
      have Mz : ((2:ℤ) ^ (ew + 2)) = 2 * K := by exact_mod_cast MK
      have Kz : ((2:ℤ) ^ (ew + 1)) = K := by rw [hK]; push_cast; rfl
      rw [Mz] at hoff; rw [Kz] at lo up; rw [MK] at q1 q2 q3 nM
      zify [nM.le] at q1 q2 q3
      obtain ⟨u, hu⟩ : ∃ u : ℤ, (E : ℤ) - (e + sg - n + r) = 2 * K * u := by
        rcases hoff with c | c
        · exact ⟨1 - u1 - u2 - u3, by linarith⟩
        · exact ⟨2 - u1 - u2 - u3, by linarith⟩
      have KZ : (0:ℤ) < K := by exact_mod_cast K0
      have EZ : (E:ℤ) < K := by exact_mod_cast EK
      have b1 : 2 * (K:ℤ) * u < 2 * K * 1 := by rw [← hu]; omega
      have b2 : 2 * (K:ℤ) * (-1) < 2 * K * u := by rw [← hu]; omega
      have c1 := lt_of_mul_lt_mul_left b1 (by omega)
      have c2 := lt_of_mul_lt_mul_left b2 (by omega)
      have : u = 0 := by omega
      rw [this] at hu; omega
    have x2 : 4 ≤ 2 ^ x := by calc 4 = 2 ^ 2 := rfl
                              _ ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx
    have xK : 2 ^ x ≤ K := Nat.pow_le_pow_right (by norm_num) hxe
    have nz : or1 natOps (natOps.eq (m + err) (natOps.lit W 0)) (or1 natOps (natOps.shr 1 E (natOps.lit 32 (ew + 1))) (natOps.eq E (natOps.lit (ew + 2) 0))) = 0 := by
      have zz : ∀ v : ℕ, v ≠ 0 → natOps.eq v (natOps.lit W 0) = 0 := fun v hv => by simp [natOps, hv]
      rw [k9, zz _ z]; simp [or1, natOps, E0]
    have iv : natOps.mux 1 (natOps.shr 1 E (natOps.lit 32 (ew + 1))) (natOps.lit 1 0) (natOps.lt (natOps.lit (ew + 2) (2 ^ x - 2)) E) = if 2 ^ x - 2 < E then 1 else 0 := by
      rw [k9]
      have : natOps.lit (ew + 2) (2 ^ x - 2) = 2 ^ x - 2 := Nat.mod_eq_of_lt (by omega)
      rw [this]; by_cases c : 2 ^ x - 2 < E <;> simp [natOps, c]
    rw [nz, iv] at h2 h3
    have big0 : big = 0 := k7
    refine ⟨h1.symm, big0, Or.inr fun y y1 y2 => ?_⟩
    -- the real numbers
    set p : ℤ := (W : ℤ) - 1 - n with hp
    have P : (0:ℝ) < 2 ^ n := by positivity
    have lo1 : (2:ℝ) ^ p ≤ y := by
      refine le_trans ?_ y1
      have : (2:ℝ) ^ (W - 1) ≤ ((m:ℝ) - err) * 2 ^ n := by
        have := low1; rw [← Nat.cast_le (α := ℝ)] at this; push_cast [Nat.cast_sub lm.le] at this; exact this
      rw [hp, zpow_sub₀ (by norm_num), zpow_natCast, div_le_iff₀ P, show ((W:ℤ) - 1) = ((W - 1 : ℕ) : ℤ) by omega, zpow_natCast]; exact this
    have hi1 : y < (2:ℝ) ^ (p + 1) := by
      refine lt_of_le_of_lt y2 ?_
      have : ((m:ℝ) + err) * 2 ^ n < 2 ^ W := by exact_mod_cast ln
      rw [hp, show (W:ℤ) - 1 - n + 1 = (W:ℤ) - n by ring, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, lt_div_iff₀ P]; exact this
    have y0 : 0 < y := lt_of_lt_of_le (by positivity) lo1
    have lg := log_eq lo1 hi1
    have sc : ∀ v : ℝ, v / 2 ^ (p - ((q:ℤ) - 1)) = v * 2 ^ n / 2 ^ (W - q) := fun v => by
      rw [hp, show (W:ℤ) - 1 - n - ((q:ℤ) - 1) = ((W - q : ℕ) : ℤ) - n by omega, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]; field_simp
    have k1' : 1 ≤ W - q := by omega
    have R1 : rndEven (((m:ℝ) + err) / 2 ^ (p - ((q:ℤ) - 1))) = a := by
      rw [sc, ha, rne_real _ _ k1', hX]; push_cast; rfl
    have R2 : rndEven (((m:ℝ) - err) / 2 ^ (p - ((q:ℤ) - 1))) = a := by
      rw [sc, ab, bb, rne_real _ _ k1']; push_cast [Nat.cast_sub lm.le]; rfl
    have pp : (0:ℝ) < 2 ^ (p - ((q:ℤ) - 1)) := by positivity
    have R : rndEven (y / 2 ^ (p - ((q:ℤ) - 1))) = a := by
      apply le_antisymm
      · rw [← R1]; exact rndEven_mono (div_le_div_of_nonneg_right y2 pp.le)
      · rw [← R2]; exact rndEven_mono (div_le_div_of_nonneg_right y1 pp.le)
    have RT : rndTo q y = a * 2 ^ (p - ((q:ℤ) - 1)) := by unfold rndTo; rw [lg, R]; simp
    have q1 : (1:ℤ) ≤ q := by omega
    refine ⟨y0, ?_⟩
    by_cases c : 2 ^ x - 2 < E
    · right
      rw [if_pos c] at h2 h3
      have ex1 : ex = 2 ^ x - 1 := by rw [← h2]; simp only [natOps, if_true, one_ne_zero, if_false, Nat.mod_mod]; exact Nat.mod_eq_of_lt (by omega)
      have f0 : f = 0 := by rw [← h3]; simp [or1, natOps]
      refine ⟨ex1, f0, ?_⟩
      have g : (((2 ^ x - 1 : ℕ) : ℤ)) ≤ e + sg - n + r := by rw [← EF]; omega
      calc (2:ℝ) ^ (((2 ^ x - 1 : ℕ) : ℤ) - (e + sg - ((W : ℤ) - 1))) ≤ 2 ^ (p + r) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ ≤ rndTo q y := by
          rw [RT]
          have hh : (2:ℝ) ^ (p + r) = ((2 ^ (q - 1) * 2 ^ r : ℕ) : ℝ) * 2 ^ (p - ((q:ℤ) - 1)) := by
            push_cast; rw [← zpow_natCast (2:ℝ) (q - 1), ← zpow_natCast (2:ℝ) r, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; congr 1; omega
          rw [hh]; apply mul_le_mul_of_nonneg_right _ pp.le
          rcases rv with ⟨_, w⟩ | ⟨v, w⟩
          · rw [w]; simpa using (by exact_mod_cast a1 : ((2 ^ (q - 1) : ℕ) : ℝ) ≤ a)
          · rw [w, v, two]; simp
    · left
      rw [if_neg c] at h2 h3
      have exE : ex = E := by
        rw [← h2]; simp only [natOps, if_true, Nat.zero_mod, pow_zero, Nat.div_one, Nat.mod_mod]; exact Nat.mod_eq_of_lt (by omega)
      have q2 : 0 < 2 ^ (q - 1) := by positivity
      refine ⟨by omega, by omega, by rw [← h3]; exact Nat.mod_lt _ q2, ?_⟩
      rw [RT, exE, EF]
      rcases rv with ⟨v, w⟩ | ⟨v, w⟩
      · have fv : f = a % 2 ^ (q - 1) := by rw [← h3, w]; simp [or1, natOps]
        have av : 2 ^ (q - 1) + f = a := by
          rw [fv]; have := Nat.div_add_mod a (2 ^ (q - 1))
          have d : a / 2 ^ (q - 1) = 1 := by rw [Nat.div_eq_iff q2]; omega
          rw [d] at this; omega
        rw [av, w]; congr 2; push_cast; omega
      · have fv : f = 0 := by rw [← h3, w]; simp [or1, natOps]
        rw [fv, v, w, two, add_zero]; push_cast
        rw [mul_assoc]; congr 1
        rw [← zpow_one_add₀ (by norm_num)]; congr 1; omega


end KC.Hw

#print axioms KC.Hw.finish_sound
