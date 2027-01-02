import One.G.Rsqrt

/-!
# exp of fp32: the definition, and why an enclosure of whole numbers reaches it

`ExpDef x r`: r is exp (val x) rounded once to fp32, half to even (from 2^128 - 2^103 on: +∞; small values go to the
subnormal numbers or to +0); exp (+∞) = +∞, exp (-∞) = +0, a NaN gives 0x7fc00000.

`alg x`: the plan in whole numbers. With y = x / 2^s (|y| < 1/2): the Taylor sum of 18 terms by Horner, a lower and an
upper whole number at 2^62 for each step (floor on both sides, one more on the upper side), `exp_bound` for the rest;
then s squarings of a lower and an upper number m 2^(e - 2^17), each with floor (and one more above); then both are
rounded by `rounded_steps`. If the two roundings agree, that is the answer; otherwise the answer is the reserved NaN
0x7fc00001 (the flag: compute again by another way). `alg_right`: every answer other than 0x7fc00001 is `ExpDef`.
-/

set_option linter.all false
set_option maxRecDepth 20000
set_option exponentiation.threshold 600

namespace One.F32

open Real

/-! ## The definition -/

/-- `r` is the real `T ≥ 0` (in units of 2^-298) rounded once to fp32, half to even; as `Rounded`, for a real -/
structure RoundedR (T : ℝ) (r : BitVec 32) : Prop where
  sign : neg r = false
  large : 2 ^ 426 - 2 ^ 401 ≤ T → isInf r
  finite : T < 2 ^ 426 - 2 ^ 401 → Finite r
  nearest : T < 2 ^ 426 - 2 ^ 401 → ∀ s, Finite s → |(units r : ℝ) * 2 ^ 149 - T| ≤ |(units s : ℝ) * 2 ^ 149 - T|
  tie : T < 2 ^ 426 - 2 ^ 401 → ∀ s, Finite s → units s ≠ units r →
    |(units r : ℝ) * 2 ^ 149 - T| = |(units s : ℝ) * 2 ^ 149 - T| → r.toNat % 2 = 0

/-- **The definition of exp for fp32.** -/
structure ExpDef (x r : BitVec 32) : Prop where
  fin : Finite x → RoundedR (exp (val x) * 2 ^ 298) r
  pinf : isInf x → neg x = false → r = 0x7f800000#32
  minf : isInf x → neg x = true → r = 0#32
  nan : isNaN x → r = 0x7fc00000#32

/-! ## Between two roundings that agree -/

theorem fin_not_inf {r : BitVec 32} (h1 : Finite r) (h2 : isInf r) : False := by
  unfold Finite at h1; unfold isInf at h2; omega

/-- the set where `R` is at least as near as `S` is an interval -/
theorem near_between {R S a b T : ℝ} (ha : a ≤ T) (hb : T ≤ b) (h1 : |R - a| ≤ |S - a|) (h2 : |R - b| ≤ |S - b|) :
    |R - T| ≤ |S - T| := by
  rw [← sq_le_sq] at *
  rcases le_total 0 (R - S) with h | h
  · nlinarith [mul_nonneg h (sub_nonneg.2 ha)]
  · nlinarith [mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 hb)]

theorem tie_inside {R S a b T : ℝ} (ha : a < T) (hb : T < b) (h1 : |R - a| ≤ |S - a|) (h2 : |R - b| ≤ |S - b|)
    (h : |R - T| = |S - T|) : R = S := by
  have e : (R - T) ^ 2 = (S - T) ^ 2 := by rw [← sq_abs, h, sq_abs]
  rw [← sq_le_sq] at h1 h2
  have k1 : (R - S) * (T - a) ≤ 0 := by nlinarith
  have k2 : 0 ≤ (R - S) * (b - T) := by nlinarith
  have p1 : 0 < T - a := by linarith
  have p2 : 0 < b - T := by linarith
  have : R - S ≤ 0 := by
    by_contra hc; push_neg at hc; nlinarith
  have : 0 ≤ R - S := by
    by_contra hc; push_neg at hc; nlinarith
  linarith

/-- **If the lower and the upper whole number round to the same `r`, every real between them rounds to `r`.** -/
theorem rounded_between {zl zu : ℤ} {T : ℝ} {r : BitVec 32} (hL : Rounded zl r) (hU : Rounded zu r) (h0 : 0 ≤ zl)
    (h1 : (zl : ℝ) ≤ T) (h2 : T ≤ zu) : RoundedR T r := by
  have th : ((2 : ℤ) ^ 426 - 2 ^ 401 : ℤ) = ((2 : ℝ) ^ 426 - 2 ^ 401 : ℝ) := by push_cast; ring
  have azl : |zl| = zl := abs_of_nonneg h0
  have azu : |zu| = zu := abs_of_nonneg (by have : (zl : ℝ) ≤ zu := le_trans h1 h2; exact_mod_cast le_trans h0 (by exact_mod_cast this))
  have hlT : ∀ h : T < 2 ^ 426 - 2 ^ 401, |zl| < 2 ^ 426 - 2 ^ 401 := by
    intro h; rw [azl]; have : (zl : ℝ) < ((2 : ℤ) ^ 426 - 2 ^ 401 : ℤ) := by rw [th]; linarith
    exact_mod_cast this
  have huT : ∀ h : T < 2 ^ 426 - 2 ^ 401, |zu| < 2 ^ 426 - 2 ^ 401 := by
    intro h; by_contra hc; push_neg at hc
    exact fin_not_inf (hL.finite (hlT h)) (hU.large hc)
  have cast_near : ∀ (z : ℤ) (s : BitVec 32), (|units r * 2 ^ 149 - z| ≤ |units s * 2 ^ 149 - z|) →
      |(units r : ℝ) * 2 ^ 149 - z| ≤ |(units s : ℝ) * 2 ^ 149 - z| := by
    intro z s h; exact_mod_cast h
  refine ⟨?_, fun h => ?_, fun h => hL.finite (hlT h), fun h s hs => ?_, fun h s hs hne he => ?_⟩
  · rw [hL.sign]; simp; exact h0
  · apply hU.large; rw [azu]
    have : ((2 : ℤ) ^ 426 - 2 ^ 401 : ℤ) ≤ (zu : ℝ) := by rw [th]; linarith
    exact_mod_cast this
  · exact near_between h1 h2 (cast_near _ _ (hL.nearest (hlT h) s hs)) (cast_near _ _ (hU.nearest (huT h) s hs))
  · rcases eq_or_lt_of_le h1 with e1 | e1
    · apply hL.tie (hlT h) s hs hne; rw [← e1] at he; exact_mod_cast he
    rcases eq_or_lt_of_le h2 with e2 | e2
    · apply hU.tie (huT h) s hs hne; rw [e2] at he; exact_mod_cast he
    exfalso; apply hne
    have := tie_inside e1 e2 (cast_near _ _ (hL.nearest (hlT h) s hs)) (cast_near _ _ (hU.nearest (huT h) s hs)) he
    have : (units s : ℝ) = units r := by
      have h149 : (0 : ℝ) < 2 ^ 149 := by positivity
      nlinarith
    exact_mod_cast this

/-! ## Rounding a whole number -/

/-- the rounding of `rounded_steps` at the place `place z` -/
def rz (z : ℕ) : ℕ :=
  min ((place z - 149) * 8388608 + z / 2 ^ place z +
    (if 2 ^ place z < 2 * (z % 2 ^ place z) ∨ 2 * (z % 2 ^ place z) = 2 ^ place z ∧ z / 2 ^ place z % 2 = 1 then 1 else 0))
    2139095040

theorem rz_rounded (z : ℕ) : Rounded (z : ℤ) (BitVec.ofNat 32 (rz z)) := by
  obtain ⟨a, b, c⟩ := place_ok z
  have := rounded_steps (z := (z : ℤ)) (p := place z) (up := _) a (by simpa using b) (by simpa using c) rfl
  simpa [pack, rz, show ¬ ((z : ℤ) < 0) by omega] using this

theorem rz_le (z : ℕ) : rz z ≤ 2139095040 := min_le_right _ _

/-! ## Horner, and the chain of whole numbers beside it -/

def idx : List ℕ := [17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]

noncomputable def hfold (y : ℝ) (l : List ℕ) (h : ℝ) : ℝ := l.foldl (fun (h : ℝ) (i : ℕ) => 1 + y * h / (i : ℝ)) h

theorem horner_eq (y : ℝ) : hfold y idx 1 = ∑ m ∈ Finset.range 18, y ^ m / (m.factorial : ℝ) := by
  simp only [hfold, idx, List.foldl, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring

/-- one step of the two whole numbers: `sg = 0` for y ≥ 0, else y < 0 -/
def cstep (M t sg : ℕ) (p : ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  if sg = 0 then (2 ^ 62 + M * p.1 / 2 ^ t / i, 2 ^ 62 + M * p.2 / 2 ^ t / i + 1)
  else (2 ^ 62 - (M * p.2 / 2 ^ t / i + 1), 2 ^ 62 - M * p.1 / 2 ^ t / i)

def chain (M t sg : ℕ) : ℕ × ℕ := idx.foldl (cstep M t sg) (2 ^ 62, 2 ^ 62)

theorem fl_bounds (a d : ℕ) (hd : 0 < d) : ((a / d : ℕ) : ℝ) * d ≤ a ∧ (a : ℝ) < ((a / d : ℕ) + 1) * d := by
  have e := Nat.div_add_mod a d
  have r := Nat.mod_lt a hd
  constructor
  · have : (a / d) * d ≤ a := Nat.div_mul_le_self a d
    exact_mod_cast this
  · have e2 : (a / d + 1) * d = d * (a / d) + d := by ring
    have : a < (a / d + 1) * d := by omega
    exact_mod_cast this

/-- the floor of `M P / 2^t / i` against `Y P / i` with `Y = M / 2^t` -/
theorem q_bounds (M P t i : ℕ) (hi : 1 ≤ i) :
    ((M * P / 2 ^ t / i : ℕ) : ℝ) ≤ (M : ℝ) / 2 ^ t * P / i ∧ (M : ℝ) / 2 ^ t * P / i < (M * P / 2 ^ t / i : ℕ) + 1 := by
  rw [Nat.div_div_eq_div_mul]
  have hd : 0 < 2 ^ t * i := by positivity
  obtain ⟨a, b⟩ := fl_bounds (M * P) (2 ^ t * i) hd
  have hD : (0 : ℝ) < (2 : ℝ) ^ t * i := by positivity
  have e : (M : ℝ) / 2 ^ t * P / i = (M * P : ℕ) / ((2 ^ t * i : ℕ) : ℝ) := by push_cast; field_simp
  rw [e]
  push_cast at a b ⊢
  constructor
  · rw [le_div_iff₀ hD]; linarith
  · rw [div_lt_iff₀ hD]; linarith

/-- y ≥ 0: the two whole numbers stay around 2^62 times the Horner value -/
theorem chain_pos (M t : ℕ) (l : List ℕ) (hl : ∀ i ∈ l, 1 ≤ i) (L U : ℕ) (h : ℝ) (h1 : (L : ℝ) ≤ 2 ^ 62 * h) (h2 : 2 ^ 62 * h ≤ U) :
    ((l.foldl (cstep M t 0) (L, U)).1 : ℝ) ≤ 2 ^ 62 * hfold ((M : ℝ) / 2 ^ t) l h ∧
      2 ^ 62 * hfold ((M : ℝ) / 2 ^ t) l h ≤ (l.foldl (cstep M t 0) (L, U)).2 := by
  induction l generalizing L U h with
  | nil => exact ⟨h1, h2⟩
  | cons i l ih =>
    have hi : 1 ≤ i := hl i (by simp)
    simp only [List.foldl, hfold] at *
    apply ih (fun j hj => hl j (by simp [hj]))
    · have hY : (0 : ℝ) ≤ (M : ℝ) / 2 ^ t := by positivity
      have hI : (0 : ℝ) < i := by exact_mod_cast hi
      obtain ⟨a, _⟩ := q_bounds M L t i hi
      have : (M : ℝ) / 2 ^ t * L / i ≤ (M : ℝ) / 2 ^ t * (2 ^ 62 * h) / i := by
        apply div_le_div_of_nonneg_right _ hI.le; exact mul_le_mul_of_nonneg_left h1 hY
      simp only [cstep, if_pos rfl]; push_cast
      have e : (2 : ℝ) ^ 62 * (1 + (M : ℝ) / 2 ^ t * h / i) = 2 ^ 62 + (M : ℝ) / 2 ^ t * (2 ^ 62 * h) / i := by ring
      rw [e]; linarith
    · have hY : (0 : ℝ) ≤ (M : ℝ) / 2 ^ t := by positivity
      have hI : (0 : ℝ) < i := by exact_mod_cast hi
      obtain ⟨_, b⟩ := q_bounds M U t i hi
      have : (M : ℝ) / 2 ^ t * (2 ^ 62 * h) / i ≤ (M : ℝ) / 2 ^ t * U / i := by
        apply div_le_div_of_nonneg_right _ hI.le; exact mul_le_mul_of_nonneg_left h2 hY
      simp only [cstep, if_pos rfl]; push_cast
      have e : (2 : ℝ) ^ 62 * (1 + (M : ℝ) / 2 ^ t * h / i) = 2 ^ 62 + (M : ℝ) / 2 ^ t * (2 ^ 62 * h) / i := by ring
      rw [e]; linarith

theorem cast_tsub_le (a b : ℕ) (c : ℝ) (hc : 0 ≤ c) (h : (a : ℝ) - b ≤ c) : ((a - b : ℕ) : ℝ) ≤ c := by
  rcases le_total b a with hb | hb
  · rw [Nat.cast_sub hb]; exact h
  · rw [Nat.sub_eq_zero_of_le hb]; simpa using hc

theorem le_cast_tsub (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with hb | hb
  · rw [Nat.cast_sub hb]
  · rw [Nat.sub_eq_zero_of_le hb]; have : (a : ℝ) ≤ b := by exact_mod_cast hb
    simp; linarith

/-- y < 0 (`sg = 1`, y = -Y with Y ≤ 1/2): the same, and the Horner value stays in [0, 1] -/
theorem chain_neg (M t : ℕ) (hY2 : (M : ℝ) / 2 ^ t ≤ 1 / 2) (l : List ℕ) (hl : ∀ i ∈ l, 1 ≤ i) (L U : ℕ) (h : ℝ)
    (h0 : 0 ≤ h) (h3 : h ≤ 1) (h1 : (L : ℝ) ≤ 2 ^ 62 * h) (h2 : 2 ^ 62 * h ≤ U) :
    ((l.foldl (cstep M t 1) (L, U)).1 : ℝ) ≤ 2 ^ 62 * hfold (-((M : ℝ) / 2 ^ t)) l h ∧
      2 ^ 62 * hfold (-((M : ℝ) / 2 ^ t)) l h ≤ (l.foldl (cstep M t 1) (L, U)).2 := by
  induction l generalizing L U h with
  | nil => exact ⟨h1, h2⟩
  | cons i l ih =>
    have hi : 1 ≤ i := hl i (by simp)
    simp only [List.foldl, hfold] at *
    have hY : (0 : ℝ) ≤ (M : ℝ) / 2 ^ t := by positivity
    have hI : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hI0 : (0 : ℝ) < i := by linarith
    have hq : (M : ℝ) / 2 ^ t * h / i ≤ 1 / 2 := by
      rw [div_le_iff₀ hI0]; nlinarith [mul_le_mul h3 hY2 hY (by norm_num : (0:ℝ) ≤ 1)]
    have hq0 : 0 ≤ (M : ℝ) / 2 ^ t * h / i := by positivity
    have e : 1 + -((M : ℝ) / 2 ^ t) * h / i = 1 - (M : ℝ) / 2 ^ t * h / i := by ring
    rw [e]
    apply ih (fun j hj => hl j (by simp [hj])) _ _ _ (by linarith) (by linarith)
    · obtain ⟨_, b⟩ := q_bounds M U t i hi
      have : (M : ℝ) / 2 ^ t * (2 ^ 62 * h) / i ≤ (M : ℝ) / 2 ^ t * U / i := by
        apply div_le_div_of_nonneg_right _ hI0.le; exact mul_le_mul_of_nonneg_left h2 hY
      simp only [cstep, if_neg one_ne_zero]
      apply cast_tsub_le _ _ _ (by nlinarith)
      push_cast
      have e : (2 : ℝ) ^ 62 * (1 - (M : ℝ) / 2 ^ t * h / i) = 2 ^ 62 - (M : ℝ) / 2 ^ t * (2 ^ 62 * h) / i := by ring
      rw [e]; linarith
    · obtain ⟨a, _⟩ := q_bounds M L t i hi
      have : (M : ℝ) / 2 ^ t * L / i ≤ (M : ℝ) / 2 ^ t * (2 ^ 62 * h) / i := by
        apply div_le_div_of_nonneg_right _ hI0.le; exact mul_le_mul_of_nonneg_left h1 hY
      simp only [cstep, if_neg one_ne_zero]
      refine le_trans ?_ (le_cast_tsub _ _)
      push_cast
      have e : (2 : ℝ) ^ 62 * (1 - (M : ℝ) / 2 ^ t * h / i) = 2 ^ 62 - (M : ℝ) / 2 ^ t * (2 ^ 62 * h) / i := by ring
      rw [e]; linarith

/-- the Taylor sum of 18 terms is within 2^-62 of exp for |y| ≤ 1/2 -/
theorem taylor18 (y : ℝ) (hy : |y| ≤ 1 / 2) : |exp y - hfold y idx 1| ≤ 1 / 2 ^ 62 := by
  rw [horner_eq]
  have b := Real.exp_bound (x := y) (by linarith) (n := 18) (by norm_num)
  refine le_trans b ?_
  have : |y| ^ 18 ≤ (1 / 2) ^ 18 := pow_le_pow_left₀ (abs_nonneg y) hy 18
  have c : (0 : ℝ) ≤ ((Nat.succ 18 : ℕ) : ℝ) / ((Nat.factorial 18 : ℕ) * (18 : ℕ)) := by positivity
  calc |y| ^ 18 * (((Nat.succ 18 : ℕ) : ℝ) / ((Nat.factorial 18 : ℕ) * (18 : ℕ))) ≤ (1 / 2) ^ 18 * (((Nat.succ 18 : ℕ) : ℝ) / ((Nat.factorial 18 : ℕ) * (18 : ℕ))) :=
        mul_le_mul_of_nonneg_right this c
    _ ≤ 1 / 2 ^ 62 := by norm_num [Nat.factorial]

/-- **the enclosure of exp y after the chain** -/
theorem chain_encl (M t sg : ℕ) (hsg : sg = 0 ∨ sg = 1) (hY2 : (M : ℝ) / 2 ^ t ≤ 1 / 2) :
    (((chain M t sg).1 - 1 : ℕ) : ℝ) ≤ 2 ^ 62 * exp ((if sg = 0 then 1 else -1) * ((M : ℝ) / 2 ^ t)) ∧
      2 ^ 62 * exp ((if sg = 0 then 1 else -1) * ((M : ℝ) / 2 ^ t)) ≤ (((chain M t sg).2 + 1 : ℕ) : ℝ) := by
  have hl : ∀ i ∈ idx, 1 ≤ i := by decide
  have hY : (0 : ℝ) ≤ (M : ℝ) / 2 ^ t := by positivity
  have key : ∀ y : ℝ, |y| ≤ 1 / 2 → ((chain M t sg).1 : ℝ) ≤ 2 ^ 62 * hfold y idx 1 → 2 ^ 62 * hfold y idx 1 ≤ (chain M t sg).2 →
      (((chain M t sg).1 - 1 : ℕ) : ℝ) ≤ 2 ^ 62 * exp y ∧ 2 ^ 62 * exp y ≤ (((chain M t sg).2 + 1 : ℕ) : ℝ) := by
    intro y hy a b
    have tb := abs_le.1 (taylor18 y hy)
    have p1 := mul_le_mul_of_nonneg_left tb.2 (by positivity : (0 : ℝ) ≤ 2 ^ 62)
    have p2 := mul_le_mul_of_nonneg_left tb.1 (by positivity : (0 : ℝ) ≤ 2 ^ 62)
    have e : (2 : ℝ) ^ 62 * (1 / 2 ^ 62) = 1 := by norm_num
    have e2 : (2 : ℝ) ^ 62 * -(1 / 2 ^ 62) = -1 := by norm_num
    rw [e] at p1; rw [e2] at p2
    constructor
    · apply cast_tsub_le _ _ _ (by positivity); push_cast; nlinarith
    · push_cast; nlinarith
  rcases hsg with rfl | rfl
  · rw [show ((if (0 : ℕ) = 0 then (1 : ℝ) else -1) * ((M : ℝ) / 2 ^ t)) = (M : ℝ) / 2 ^ t by simp]
    obtain ⟨a, b⟩ := chain_pos M t idx hl (2 ^ 62) (2 ^ 62) 1 (by norm_num) (by norm_num)
    exact key _ (by rw [abs_of_nonneg hY]; exact hY2) (by simpa [chain] using a) (by simpa [chain] using b)
  · rw [show ((if (1 : ℕ) = 0 then (1 : ℝ) else -1) * ((M : ℝ) / 2 ^ t)) = -((M : ℝ) / 2 ^ t) by simp]
    obtain ⟨a, b⟩ := chain_neg M t hY2 idx hl (2 ^ 62) (2 ^ 62) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact key _ (by rw [abs_neg, abs_of_nonneg hY]; exact hY2) (by simpa [chain] using a) (by simpa [chain] using b)

/-! ## Numbers m 2^(e - 2^17), and squaring -/

noncomputable def fv (p : ℕ × ℕ) : ℝ := (p.1 : ℝ) * (2 : ℝ) ^ ((p.2 : ℤ) - 2 ^ 17)

def nL1 (p : ℕ × ℕ) : ℕ × ℕ := if 2 ^ 62 ≤ p.1 then (p.1 / 2, p.2 + 1) else p
def nU1 (p : ℕ × ℕ) : ℕ × ℕ := if 2 ^ 62 ≤ p.1 then ((p.1 + 1) / 2, p.2 + 1) else p
def nLeft (p : ℕ × ℕ) : ℕ × ℕ := if p.1 < 2 ^ 60 ∧ 1 ≤ p.2 then (2 * p.1, p.2 - 1) else p
def normL (p : ℕ × ℕ) : ℕ × ℕ := nLeft^[62] (nL1 (nL1 p))
def normU (p : ℕ × ℕ) : ℕ × ℕ := nLeft^[62] (nU1 (nU1 p))
def sqL (p : ℕ × ℕ) : ℕ × ℕ := normL (p.1 * p.1 / 2 ^ 61, 2 * p.2 + 61 - 2 ^ 17)
def sqU (p : ℕ × ℕ) : ℕ × ℕ := normU (p.1 * p.1 / 2 ^ 61 + 1, 2 * p.2 + 61 - 2 ^ 17)
def badE (p : ℕ × ℕ) : Bool := decide (2 * p.2 + 61 < 2 ^ 17)
def sqs (st : (ℕ × ℕ) × (ℕ × ℕ) × Bool) : (ℕ × ℕ) × (ℕ × ℕ) × Bool :=
  (sqL st.1, sqU st.2.1, st.2.2 || badE st.1 || badE st.2.1)

theorem fv_nonneg (p : ℕ × ℕ) : 0 ≤ fv p := by unfold fv; positivity

theorem zp_succ (e : ℕ) : (2 : ℝ) ^ (((e + 1 : ℕ) : ℤ) - 2 ^ 17) = 2 * (2 : ℝ) ^ ((e : ℤ) - 2 ^ 17) := by
  rw [show ((e + 1 : ℕ) : ℤ) - 2 ^ 17 = ((e : ℤ) - 2 ^ 17) + 1 by push_cast; ring, zpow_add_one₀ (by norm_num)]; ring

theorem fv_nL1 (p : ℕ × ℕ) : fv (nL1 p) ≤ fv p := by
  unfold nL1; split
  · unfold fv; simp only; rw [zp_succ]
    have : ((p.1 / 2 : ℕ) : ℝ) * 2 ≤ p.1 := by exact_mod_cast Nat.div_mul_le_self p.1 2
    have hz : (0 : ℝ) ≤ (2 : ℝ) ^ ((p.2 : ℤ) - 2 ^ 17) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this hz]
  · exact le_refl _

theorem fv_nU1 (p : ℕ × ℕ) : fv p ≤ fv (nU1 p) := by
  unfold nU1; split
  · unfold fv; simp only; rw [zp_succ]
    have : (p.1 : ℝ) ≤ (((p.1 + 1) / 2 : ℕ) : ℝ) * 2 := by
      have : p.1 ≤ (p.1 + 1) / 2 * 2 := by omega
      exact_mod_cast this
    have hz : (0 : ℝ) ≤ (2 : ℝ) ^ ((p.2 : ℤ) - 2 ^ 17) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this hz]
  · exact le_refl _

theorem fv_nLeft (p : ℕ × ℕ) : fv (nLeft p) = fv p := by
  unfold nLeft; split
  · rename_i h; unfold fv; simp only
    have : (2 : ℝ) ^ ((p.2 : ℤ) - 2 ^ 17) = 2 * (2 : ℝ) ^ (((p.2 - 1 : ℕ) : ℤ) - 2 ^ 17) := by
      rw [← zp_succ]; congr 2; omega
    rw [this]; push_cast; ring
  · rfl

theorem fv_iter (n : ℕ) (p : ℕ × ℕ) : fv (nLeft^[n] p) = fv p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', fv_nLeft, ih]

theorem fv_normL (p : ℕ × ℕ) : fv (normL p) ≤ fv p := by
  unfold normL; rw [fv_iter]; exact le_trans (fv_nL1 _) (fv_nL1 _)

theorem fv_normU (p : ℕ × ℕ) : fv p ≤ fv (normU p) := by
  unfold normU; rw [fv_iter]; exact le_trans (fv_nU1 _) (fv_nU1 _)

attribute [irreducible] normL normU

theorem sq_pow (p : ℕ × ℕ) (hb : badE p = false) (q : ℕ) :
    fv (q, 2 * p.2 + 61 - 2 ^ 17) = (q : ℝ) * 2 ^ 61 * ((2 : ℝ) ^ ((p.2 : ℤ) - 2 ^ 17)) ^ 2 := by
  unfold badE at hb; simp at hb
  unfold fv; simp only
  have e : ((2 * p.2 + 61 - 2 ^ 17 : ℕ) : ℤ) - 2 ^ 17 = 61 + ((p.2 : ℤ) - 2 ^ 17) * 2 := by omega
  rw [e, zpow_add₀ (by norm_num), zpow_mul]; norm_num; ring

theorem fv_sqL (p : ℕ × ℕ) (hb : badE p = false) : fv (sqL p) ≤ fv p ^ 2 := by
  refine le_trans (fv_normL _) ?_
  rw [sq_pow p hb]
  have hz : (0 : ℝ) ≤ ((2 : ℝ) ^ ((p.2 : ℤ) - 2 ^ 17)) ^ 2 := by positivity
  obtain ⟨a, _⟩ := fl_bounds (p.1 * p.1) (2 ^ 61) (by positivity)
  have e : fv p ^ 2 = ((p.1 * p.1 : ℕ) : ℝ) * ((2 : ℝ) ^ ((p.2 : ℤ) - 2 ^ 17)) ^ 2 := by unfold fv; push_cast; ring
  rw [e]; push_cast at a ⊢; nlinarith

theorem fv_sqU (p : ℕ × ℕ) (hb : badE p = false) : fv p ^ 2 ≤ fv (sqU p) := by
  refine le_trans ?_ (fv_normU _)
  rw [sq_pow p hb]
  have hz : (0 : ℝ) ≤ ((2 : ℝ) ^ ((p.2 : ℤ) - 2 ^ 17)) ^ 2 := by positivity
  obtain ⟨_, b⟩ := fl_bounds (p.1 * p.1) (2 ^ 61) (by positivity)
  have e : fv p ^ 2 = ((p.1 * p.1 : ℕ) : ℝ) * ((2 : ℝ) ^ ((p.2 : ℤ) - 2 ^ 17)) ^ 2 := by unfold fv; push_cast; ring
  rw [e]; push_cast at b ⊢; nlinarith

/-- **s squarings keep the enclosure, if no exponent was cut** -/
theorem sqs_encl (n : ℕ) (st : (ℕ × ℕ) × (ℕ × ℕ) × Bool) (X : ℝ) (h1 : fv st.1 ≤ X) (h2 : X ≤ fv st.2.1)
    (hb : (sqs^[n] st).2.2 = false) : fv (sqs^[n] st).1 ≤ X ^ (2 ^ n) ∧ X ^ (2 ^ n) ≤ fv (sqs^[n] st).2.1 := by
  induction n with
  | zero => simpa using ⟨h1, h2⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hb ⊢
    simp only [sqs, Bool.or_eq_false_iff] at hb
    obtain ⟨⟨b0, b1⟩, b2⟩ := hb
    obtain ⟨a1, a2⟩ := ih b0
    have hX : 0 ≤ X ^ 2 ^ n := le_trans (fv_nonneg _) a1
    rw [pow_succ, pow_mul]
    exact ⟨le_trans (fv_sqL _ b1) (pow_le_pow_left₀ (fv_nonneg _) a1 2),
      le_trans (pow_le_pow_left₀ hX a2 2) (fv_sqU _ b2)⟩

/-! ## The plan in whole numbers -/

def emant (x : BitVec 32) : ℕ := if expo x = 0 then frac x else 2 ^ 23 + frac x
def e1 (x : BitVec 32) : ℕ := max (expo x) 1
def sN (x : BitVec 32) : ℕ := e1 x - 125
def tN (x : BitVec 32) : ℕ := 150 + sN x - e1 x
def sgN (x : BitVec 32) : ℕ := if neg x then 1 else 0

def start (x : BitVec 32) : (ℕ × ℕ) × (ℕ × ℕ) × Bool :=
  (normL ((chain (emant x) (tN x) (sgN x)).1 - 1, 2 ^ 17 - 62), normU ((chain (emant x) (tN x) (sgN x)).2 + 1, 2 ^ 17 - 62), false)

def fin (x : BitVec 32) : (ℕ × ℕ) × (ℕ × ℕ) × Bool := sqs^[sN x] (start x)

def zOf (p : ℕ × ℕ) : ℕ := p.1 * 2 ^ (p.2 + 298 - 2 ^ 17)

/-- the reserved answer: flag 1, compute again -/
def Rf : ℕ := 0x7fc00001

def alg (x : BitVec 32) : ℕ :=
  if expo x = 255 then (if frac x ≠ 0 then 0x7fc00000 else if neg x then 0 else 0x7f800000)
  else if 134 ≤ expo x then (if neg x then 0 else 0x7f800000)
  else if (fin x).2.2 || decide ((fin x).1.2 + 298 < 2 ^ 17) || decide ((fin x).2.1.2 + 298 < 2 ^ 17) ||
      !(decide (2 ^ 60 ≤ (fin x).1.1 ∧ (fin x).1.1 < 2 ^ 62 ∧ 2 ^ 60 ≤ (fin x).2.1.1 ∧ (fin x).2.1.1 < 2 ^ 62)) then Rf
  else if rz (zOf (fin x).1) = rz (zOf (fin x).2.1) then rz (zOf (fin x).1) else Rf

/-! ## Why -/

theorem exp_size_eq (x : BitVec 32) : size x = emant x * 2 ^ (e1 x - 1) := by
  unfold size emant e1; split <;> rename_i h
  · simp [h]
  · congr 2; omega

theorem val_eq (x : BitVec 32) (h : expo x < 134) :
    val x = ((2 ^ sN x : ℕ) : ℝ) * ((if sgN x = 0 then 1 else -1) * ((emant x : ℝ) / 2 ^ tN x)) := by
  have hst : sN x + 149 = tN x + (e1 x - 1) := by simp only [tN, sN, e1]; omega
  have key : (2 : ℝ) ^ sN x * ((emant x : ℝ) / 2 ^ tN x) = (size x : ℝ) / 2 ^ 149 := by
    rw [exp_size_eq]; push_cast
    calc (2 : ℝ) ^ sN x * ((emant x : ℝ) / 2 ^ tN x) = (emant x : ℝ) * 2 ^ sN x / 2 ^ tN x := by ring
      _ = (emant x : ℝ) * 2 ^ (e1 x - 1) / 2 ^ 149 := by
        rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc, mul_assoc, ← pow_add, ← pow_add]
        congr 2; omega
  unfold val units sgN
  by_cases hn : neg x = true
  · simp only [hn, if_true, if_neg one_ne_zero]; push_cast
    rw [show (2 : ℝ) ^ sN x * (-1 * ((emant x : ℝ) / 2 ^ tN x)) = -((2 : ℝ) ^ sN x * ((emant x : ℝ) / 2 ^ tN x)) by ring, key]
    ring
  · simp only [hn, if_false, Bool.false_eq_true, if_pos rfl]; push_cast
    rw [one_mul, key]

theorem y_small (x : BitVec 32) (h : expo x < 134) : (emant x : ℝ) / 2 ^ tN x ≤ 1 / 2 := by
  have hm : emant x < 2 ^ 24 := by
    unfold emant; have := Nat.mod_lt x.toNat (show 0 < 2 ^ 23 by norm_num); unfold frac; split <;> omega
  have ht : 25 ≤ tN x := by unfold tN sN e1; omega
  rw [div_le_iff₀ (by positivity)]
  have : (2 : ℝ) ^ 25 ≤ 2 ^ tN x := pow_le_pow_right₀ (by norm_num) ht
  have : (emant x : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hm.le
  nlinarith

theorem fv_z (p : ℕ × ℕ) (h : ¬ (p.2 + 298 < 2 ^ 17)) : fv p * 2 ^ 298 = (zOf p : ℝ) := by
  unfold fv zOf
  generalize hk : p.2 + 298 - 2 ^ 17 = k
  have hk' : ((p.2 : ℤ) - 2 ^ 17) + ((298 : ℕ) : ℤ) = (k : ℤ) := by omega
  have e : (2 : ℝ) ^ ((p.2 : ℤ) - 2 ^ 17) * 2 ^ 298 = 2 ^ k := by
    rw [← zpow_natCast (2 : ℝ) 298, ← zpow_add₀ (by norm_num), hk', zpow_natCast]
  rw [mul_assoc, e]; push_cast; rfl

theorem start_encl (x : BitVec 32) (h : expo x < 134) :
    fv (start x).1 ≤ exp ((if sgN x = 0 then 1 else -1) * ((emant x : ℝ) / 2 ^ tN x)) ∧
      exp ((if sgN x = 0 then 1 else -1) * ((emant x : ℝ) / 2 ^ tN x)) ≤ fv (start x).2.1 := by
  have hsg : sgN x = 0 ∨ sgN x = 1 := by unfold sgN; split <;> simp
  obtain ⟨a, b⟩ := chain_encl (emant x) (tN x) (sgN x) hsg (y_small x h)
  have e62 : (2 : ℝ) ^ (((2 ^ 17 - 62 : ℕ) : ℤ) - 2 ^ 17) = 1 / 2 ^ 62 := by
    rw [show (((2 ^ 17 - 62 : ℕ) : ℤ) - 2 ^ 17) = -62 by norm_num, zpow_neg]; norm_num
  simp only [start]
  constructor
  · refine le_trans (fv_normL ((chain (emant x) (tN x) (sgN x)).1 - 1, 2 ^ 17 - 62)) ?_
    unfold fv; simp only; rw [e62]
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  · refine le_trans ?_ (fv_normU ((chain (emant x) (tN x) (sgN x)).2 + 1, 2 ^ 17 - 62))
    unfold fv; simp only; rw [e62]
    rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith

theorem exp_ge : (2 : ℝ) ^ 128 ≤ exp 128 := by
  have h := Real.add_one_le_exp 1
  have : exp 128 = exp 1 ^ 128 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]; exact pow_le_pow_left₀ (by norm_num) (by linarith) 128

theorem exp_gt : (2 : ℝ) ^ 150 < exp 128 := by
  have h := Real.exp_one_gt_d9
  have : exp 128 = exp 1 ^ 128 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc (2 : ℝ) ^ 150 < (2.7182818283 : ℝ) ^ 128 := by norm_num
    _ ≤ exp 1 ^ 128 := pow_le_pow_left₀ (by norm_num) h.le 128

theorem big_val (x : BitVec 32) (h1 : 134 ≤ expo x) : 128 ≤ |val x| := by
  have hs : 2 ^ 156 ≤ size x := by
    unfold size; rw [if_neg (by omega)]
    calc 2 ^ 156 = 2 ^ 23 * 2 ^ 133 := by norm_num
      _ ≤ (2 ^ 23 + frac x) * 2 ^ (expo x - 1) := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hs' : (2 : ℝ) ^ 156 ≤ size x := by exact_mod_cast hs
  unfold val units; split
  · push_cast; rw [abs_div, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ size x), abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 149)]
    rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((size x : ℤ) : ℝ)), abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 149)]
    push_cast; rw [le_div_iff₀ (by positivity)]; nlinarith

theorem roundedR_inf (T : ℝ) (h : 2 ^ 426 - 2 ^ 401 ≤ T) : RoundedR T 0x7f800000#32 :=
  ⟨by decide, fun _ => by unfold isInf expo frac; decide, fun h' => absurd h (not_le.2 h'), fun h' => absurd h (not_le.2 h'), fun h' => absurd h (not_le.2 h')⟩

theorem roundedR_zero (T : ℝ) (h0 : 0 ≤ T) (h : T < 2 ^ 148) : RoundedR T 0#32 := by
  have hu : units (0#32) = 0 := by decide
  refine ⟨by decide, fun h' => ?_, fun _ => by unfold Finite expo; decide, fun _ s _ => ?_, fun _ _ _ _ _ => by decide⟩
  · exfalso; have : (2 : ℝ) ^ 148 ≤ 2 ^ 426 - 2 ^ 401 := by norm_num
    linarith
  · rw [hu]; simp only [Int.cast_zero, zero_mul, zero_sub, abs_neg, abs_of_nonneg h0]
    rcases lt_trichotomy (units s) 0 with hs | hs | hs
    · have : (units s : ℝ) ≤ -1 := by exact_mod_cast (show units s ≤ -1 by omega)
      rw [abs_of_neg (by nlinarith)]; nlinarith
    · rw [hs]; simp [abs_of_nonneg h0]
    · have : (1 : ℝ) ≤ units s := by exact_mod_cast (show 1 ≤ units s by omega)
      have h149 : (2 : ℝ) ^ 149 = 2 * 2 ^ 148 := by norm_num
      rw [abs_of_nonneg (by nlinarith)]; nlinarith

/-- **Every answer of `alg` other than the reserved 0x7fc00001 is the definition's answer.** -/
theorem alg_right (x : BitVec 32) (hr : alg x ≠ Rf) : ExpDef x (BitVec.ofNat 32 (alg x)) := by
  have hE : expo x < 256 := Nat.mod_lt _ (by norm_num)
  refine ⟨fun hf => ?_, fun hi hn => ?_, fun hi hn => ?_, fun hn => ?_⟩
  · have hf' : expo x < 255 := hf
    by_cases hb : 134 ≤ expo x
    · have ha : alg x = if neg x then 0 else 0x7f800000 := by unfold alg; rw [if_neg (by omega), if_pos hb]
      have hv := big_val x hb
      by_cases hn : neg x = true
      · rw [ha, if_pos hn]
        have hv' : val x ≤ -128 := by
          unfold val units at hv ⊢; rw [if_pos hn] at hv ⊢
          have : (0 : ℝ) ≤ size x / 2 ^ 149 := by positivity
          push_cast at hv ⊢; rw [neg_div, abs_neg, abs_of_nonneg this] at hv; rw [neg_div]; linarith
        apply roundedR_zero _ (by positivity)
        have e1 : exp (val x) ≤ exp (-128) := Real.exp_le_exp.2 hv'
        have e2 : exp (-128) * exp 128 = 1 := by rw [← Real.exp_add]; norm_num
        have e3 := exp_gt
        have : exp (-128) < 1 / 2 ^ 150 := by
          rw [lt_div_iff₀ (by positivity)]; nlinarith [Real.exp_pos (-128)]
        have : exp (val x) * 2 ^ 298 < 1 / 2 ^ 150 * 2 ^ 298 := by nlinarith [Real.exp_pos (val x)]
        have e4 : (1 : ℝ) / 2 ^ 150 * 2 ^ 298 = 2 ^ 148 := by norm_num
        linarith
      · rw [ha, if_neg hn]
        have hv' : 128 ≤ val x := by
          unfold val units at hv ⊢; rw [if_neg hn] at hv ⊢
          rwa [abs_of_nonneg (by positivity)] at hv
        apply roundedR_inf
        have : exp 128 ≤ exp (val x) := Real.exp_le_exp.2 hv'
        have := exp_ge
        have : (2 : ℝ) ^ 426 - 2 ^ 401 ≤ 2 ^ 128 * 2 ^ 298 := by norm_num
        nlinarith
    · push_neg at hb
      have hbad : ((fin x).2.2 || decide ((fin x).1.2 + 298 < 2 ^ 17) || decide ((fin x).2.1.2 + 298 < 2 ^ 17) ||
          !(decide (2 ^ 60 ≤ (fin x).1.1 ∧ (fin x).1.1 < 2 ^ 62 ∧ 2 ^ 60 ≤ (fin x).2.1.1 ∧ (fin x).2.1.1 < 2 ^ 62))) = false := by
        cases hcb : ((fin x).2.2 || decide ((fin x).1.2 + 298 < 2 ^ 17) || decide ((fin x).2.1.2 + 298 < 2 ^ 17) ||
          !(decide (2 ^ 60 ≤ (fin x).1.1 ∧ (fin x).1.1 < 2 ^ 62 ∧ 2 ^ 60 ≤ (fin x).2.1.1 ∧ (fin x).2.1.1 < 2 ^ 62)))
        · rfl
        · exfalso; apply hr; unfold alg; rw [if_neg (by omega), if_neg (by omega), if_pos hcb]
      have hbad' := hbad
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbad
      obtain ⟨⟨⟨b0, b1⟩, b2⟩, b3⟩ := hbad
      have heq : rz (zOf (fin x).1) = rz (zOf (fin x).2.1) := by
        by_contra hc; apply hr; unfold alg
        rw [if_neg (by omega), if_neg (by omega), if_neg (by rw [hbad']; simp), if_neg hc]
      have ha : alg x = rz (zOf (fin x).1) := by
        unfold alg; rw [if_neg (by omega), if_neg (by omega), if_neg (by rw [hbad']; simp), if_pos heq]
      rw [ha]
      obtain ⟨s1, s2⟩ := start_encl x hb
      obtain ⟨f1, f2⟩ := sqs_encl (sN x) (start x) _ s1 s2 b0
      have hx : exp ((if sgN x = 0 then 1 else -1) * ((emant x : ℝ) / 2 ^ tN x)) ^ (2 ^ sN x) = exp (val x) := by
        rw [val_eq x hb, Real.exp_nat_mul]
      rw [hx] at f1 f2
      have hL := rz_rounded (zOf (fin x).1)
      have hU := rz_rounded (zOf (fin x).2.1)
      rw [← heq] at hU
      apply rounded_between hL hU (by positivity)
      · have := fv_z _ b1; rw [Int.cast_natCast, ← this]; exact mul_le_mul_of_nonneg_right f1 (by positivity)
      · have := fv_z _ b2; rw [Int.cast_natCast, ← this]; exact mul_le_mul_of_nonneg_right f2 (by positivity)
  · obtain ⟨h1, h2⟩ := hi
    unfold alg; rw [if_pos h1, if_neg (by simpa using h2), if_neg (by simpa using hn)]
  · obtain ⟨h1, h2⟩ := hi
    unfold alg; rw [if_pos h1, if_neg (by simpa using h2), if_pos hn]
  · obtain ⟨h1, h2⟩ := hn
    unfold alg; rw [if_pos h1, if_pos h2]

end One.F32
