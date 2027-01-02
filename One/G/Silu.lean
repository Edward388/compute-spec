import One.G.SiluNat
import One.G.Exp
import One.G.RoundB

/-!
# silu of bf16: the definition, and why the whole numbers `zl x`, `zu x` of `SiluNat.lean` lie around it

`SiluDef x r`: for a finite x, r has the sign of x and its magnitude is |silu x| = |x / (1 + e^-x)| rounded once to bf16,
half to even (subnormal results kept; a result too small gives ±0); silu(+∞) = +∞, silu(-∞) = -0, a NaN gives 0x7fc0.
(The record's table, `compute-spec/pytorch/tables.c`, is the same rounding done by MPFR.)
-/

set_option linter.all false
set_option maxRecDepth 20000
set_option exponentiation.threshold 700

namespace One.G.SL
open One Real

/-! ## The definition -/

/-- the value of a finite bf16 number -/
noncomputable def sv (x : BitVec 16) : ℝ := (units x : ℝ) / 2 ^ 133

noncomputable def silu (v : ℝ) : ℝ := v / (1 + exp (-v))

/-- `r` is the real `T ≥ 0` (in units of 2^-298) rounded once to bf16, half to even: `One.B16.Rounded`, for a real -/
structure RoundedR (T : ℝ) (r : BitVec 16) : Prop where
  sign : neg r = false
  large : 2 ^ 426 - 2 ^ 417 ≤ T → isInf r
  finite : T < 2 ^ 426 - 2 ^ 417 → Finite r
  nearest : T < 2 ^ 426 - 2 ^ 417 → ∀ s, Finite s → |(units r : ℝ) * 2 ^ 165 - T| ≤ |(units s : ℝ) * 2 ^ 165 - T|
  tie : T < 2 ^ 426 - 2 ^ 417 → ∀ s, Finite s → units s ≠ units r →
    |(units r : ℝ) * 2 ^ 165 - T| = |(units s : ℝ) * 2 ^ 165 - T| → r.toNat % 2 = 0

/-- **The definition of silu for bf16.** -/
structure SiluDef (x r : BitVec 16) : Prop where
  nan : isNaN x → r = 0x7fc0#16
  pinf : isInf x → neg x = false → r = 0x7f80#16
  minf : isInf x → neg x = true → r = 0x8000#16
  fin : Finite x → neg r = neg x ∧ RoundedR (|silu (sv x)| * 2 ^ 298) (B16.pack false (B16.mag r))

/-! ## Between two roundings that agree -/

theorem fin_not_inf {r : BitVec 16} (h1 : Finite r) (h2 : isInf r) : False := by
  unfold Finite at h1; unfold isInf at h2; omega

theorem rounded_between {zl zu : ℤ} {T : ℝ} {r : BitVec 16} (hL : B16.Rounded zl r) (hU : B16.Rounded zu r) (h0 : 0 ≤ zl)
    (h1 : (zl : ℝ) ≤ T) (h2 : T ≤ zu) : RoundedR T r := by
  have th : ((2 : ℤ) ^ 426 - 2 ^ 417 : ℤ) = ((2 : ℝ) ^ 426 - 2 ^ 417 : ℝ) := by push_cast; ring
  have azl : |zl| = zl := abs_of_nonneg h0
  have azu : |zu| = zu := abs_of_nonneg (by have : (zl : ℝ) ≤ zu := le_trans h1 h2; exact_mod_cast le_trans h0 (by exact_mod_cast this))
  have hlT : ∀ h : T < 2 ^ 426 - 2 ^ 417, |zl| < 2 ^ 426 - 2 ^ 417 := by
    intro h; rw [azl]; have : (zl : ℝ) < ((2 : ℤ) ^ 426 - 2 ^ 417 : ℤ) := by rw [th]; linarith
    exact_mod_cast this
  have huT : ∀ h : T < 2 ^ 426 - 2 ^ 417, |zu| < 2 ^ 426 - 2 ^ 417 := by
    intro h; by_contra hc; push_neg at hc
    exact fin_not_inf (hL.finite (hlT h)) (hU.large hc)
  have cast_near : ∀ (z : ℤ) (s : BitVec 16), (|units r * 2 ^ 165 - z| ≤ |units s * 2 ^ 165 - z|) →
      |(units r : ℝ) * 2 ^ 165 - z| ≤ |(units s : ℝ) * 2 ^ 165 - z| := by
    intro z s h; exact_mod_cast h
  refine ⟨?_, fun h => ?_, fun h => hL.finite (hlT h), fun h s hs => ?_, fun h s hs hne he => ?_⟩
  · rw [hL.sign]; simp; exact h0
  · apply hU.large; rw [azu]
    have : ((2 : ℤ) ^ 426 - 2 ^ 417 : ℤ) ≤ (zu : ℝ) := by rw [th]; linarith
    exact_mod_cast this
  · exact F32.near_between h1 h2 (cast_near _ _ (hL.nearest (hlT h) s hs)) (cast_near _ _ (hU.nearest (huT h) s hs))
  · rcases eq_or_lt_of_le h1 with e1 | e1
    · apply hL.tie (hlT h) s hs hne; rw [← e1] at he; exact_mod_cast he
    rcases eq_or_lt_of_le h2 with e2 | e2
    · apply hU.tie (huT h) s hs hne; rw [e2] at he; exact_mod_cast he
    exfalso; apply hne
    have := F32.tie_inside e1 e2 (cast_near _ _ (hL.nearest (hlT h) s hs)) (cast_near _ _ (hU.nearest (huT h) s hs)) he
    have : (units s : ℝ) = units r := by
      have h165 : (0 : ℝ) < 2 ^ 165 := by positivity
      nlinarith
    exact_mod_cast this

theorem pl_eq (n : ℕ) : pl n = B16.place n := by unfold pl B16.place; rw [Nat.log2_eq_log_two]

theorem rb_rounded (z : ℕ) : B16.Rounded (z : ℤ) (B16.pack false (rb z)) := by
  obtain ⟨a, b, c⟩ := B16.place_ok z
  have := B16.rounded_steps (z := (z : ℤ)) (p := B16.place z) (up := _) a (by simpa using b) (by simpa using c) rfl
  have e1 : decide ((z : ℤ) < 0) = false := by simp
  rw [e1] at this
  convert this using 2
  simp [rb, upOf, pl_eq]

theorem rb_le (z : ℕ) : rb z ≤ 32640 := min_le_right _ _

/-- **If the two whole numbers round to the same bf16, so does every real between them.** -/
theorem rb_between {T : ℝ} {zl zu : ℕ} (h1 : (zl : ℝ) ≤ T) (h2 : T ≤ zu) (he : rb zl = rb zu) :
    RoundedR T (B16.pack false (rb zl)) :=
  rounded_between (rb_rounded zl) (by rw [he]; exact rb_rounded zu) (by positivity) (by exact_mod_cast h1) (by exact_mod_cast h2)

/-! ## Fields, and |silu x| -/

theorem expo_eq (x : BitVec 16) : expo x = exN x.toNat := by
  have := x.isLt; unfold expo exN magN; omega
theorem frac_eq (x : BitVec 16) : frac x = frN x.toNat := by
  have := x.isLt; unfold frac frN magN; omega
theorem neg_eq (x : BitVec 16) : neg x = decide (sgN x.toNat ≠ 0) := by
  have := x.isLt; unfold neg sgN; simp only [decide_eq_decide]; omega
theorem size_eq (x : BitVec 16) : size x = szN x.toNat := by
  unfold size szN; rw [expo_eq, frac_eq]; split <;> simp [*]; ring

/-- |x| in whole units: A = size / 2^133 -/
noncomputable def av (x : BitVec 16) : ℝ := (size x : ℝ) / 2 ^ 133

theorem av_nonneg (x : BitVec 16) : 0 ≤ av x := by unfold av; positivity

theorem sv_eq (x : BitVec 16) : sv x = if neg x then -av x else av x := by
  unfold sv av units; split <;> push_cast <;> ring

theorem silu_pos (a : ℝ) (h : 0 ≤ a) : |silu a| = a / (1 + exp (-a)) := by
  unfold silu; rw [abs_of_nonneg (by positivity)]

theorem silu_neg (a : ℝ) (h : 0 ≤ a) : |silu (-a)| = a * exp (-a) / (1 + exp (-a)) := by
  unfold silu; rw [neg_neg, abs_div, abs_neg, abs_of_nonneg h, abs_of_pos (by positivity)]
  have e1 : exp (-a) * exp a = 1 := by rw [← Real.exp_add]; simp
  rw [div_eq_div_iff (by positivity) (by positivity)]
  nlinarith [e1]

theorem abs_silu (x : BitVec 16) :
    |silu (sv x)| = if neg x then av x * exp (-av x) / (1 + exp (-av x)) else av x / (1 + exp (-av x)) := by
  rw [sv_eq]; split
  · exact silu_neg _ (av_nonneg x)
  · exact silu_pos _ (av_nonneg x)

/-! ## |x| ≤ 1: silu x is near x / 2 -/

theorem sig_lo (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : 1 / 2 + a / 8 ≤ 1 / (1 + exp (-a)) := by
  have hu := Real.quadratic_le_exp_of_nonneg h0
  have hp : 0 < exp a := exp_pos a
  have e : 1 / (1 + exp (-a)) = exp a / (exp a + 1) := by
    rw [Real.exp_neg]; field_simp
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 4 - a) (sub_nonneg.2 hu), mul_nonneg h0 (mul_nonneg h0 (by linarith : (0:ℝ) ≤ 1 - a)),
    mul_nonneg h0 h0]

theorem sig_hi (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : 1 / (1 + exp (-a)) ≤ 1 / 2 + a / 4 := by
  have hb := Real.exp_bound' h0 h1 (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
  norm_num at hb
  have hp : 0 < exp a := exp_pos a
  have e : 1 / (1 + exp (-a)) = exp a / (exp a + 1) := by
    rw [Real.exp_neg]; field_simp
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hb (by linarith : (0:ℝ) ≤ 2 - a), mul_nonneg h0 (mul_nonneg h0 h0),
    mul_nonneg (mul_nonneg h0 (mul_nonneg h0 h0)) h0]

/-- the whole numbers around |silu x| 2^298 for |x| ≤ 1 (as `zl`, `zu` in the first branch) -/
theorem tiny_encl (x : BitVec 16) (ha : av x ≤ 1) :
    (if neg x then (size x : ℝ) * 2 ^ 164 - (size x : ℝ) ^ 2 * 2 ^ 30 else (size x : ℝ) * 2 ^ 164 + (size x : ℝ) ^ 2 * 2 ^ 29)
      ≤ |silu (sv x)| * 2 ^ 298 ∧
    |silu (sv x)| * 2 ^ 298 ≤
      (if neg x then (size x : ℝ) * 2 ^ 164 - (size x : ℝ) ^ 2 * 2 ^ 29 else (size x : ℝ) * 2 ^ 164 + (size x : ℝ) ^ 2 * 2 ^ 30) := by
  have h0 := av_nonneg x
  have lo := sig_lo _ h0 ha
  have hi := sig_hi _ h0 ha
  have hS : (size x : ℝ) = av x * 2 ^ 133 := by unfold av; field_simp
  have k1 : (size x : ℝ) * 2 ^ 164 = av x * 2 ^ 298 / 2 := by rw [hS]; ring
  have k2 : (size x : ℝ) ^ 2 * 2 ^ 29 = av x * 2 ^ 298 * (av x / 8) := by rw [hS]; ring
  have k3 : (size x : ℝ) ^ 2 * 2 ^ 30 = av x * 2 ^ 298 * (av x / 4) := by rw [hS]; ring
  have hP : (0 : ℝ) ≤ av x * 2 ^ 298 := by positivity
  have q1 : av x / (1 + exp (-av x)) = av x * (1 / (1 + exp (-av x))) := by ring
  have q2 : av x * exp (-av x) / (1 + exp (-av x)) = av x - av x * (1 / (1 + exp (-av x))) := by
    have : 0 < 1 + exp (-av x) := by positivity
    field_simp; ring
  rw [abs_silu]
  split
  · rw [q2, k1, k2, k3]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hi hP, mul_le_mul_of_nonneg_left lo hP]
  · rw [q1, k1, k2, k3]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hi hP, mul_le_mul_of_nonneg_left lo hP]

/-! ## |x| ≥ 128 -/

theorem expm_small (a : ℝ) (h : 128 ≤ a) : exp (-a) ≤ 1 / 2 ^ 150 := by
  have g := F32.exp_gt
  have : exp (-a) ≤ exp (-128) := Real.exp_le_exp.2 (by linarith)
  refine le_trans this ?_
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith

theorem large_pos (a : ℝ) (h : 128 ≤ a) : a * (2047 / 2048) ≤ a / (1 + exp (-a)) ∧ a / (1 + exp (-a)) ≤ a := by
  have hE := expm_small a h
  have hE0 : 0 < exp (-a) := exp_pos _
  have hd : 0 < 1 + exp (-a) := by positivity
  constructor
  · rw [le_div_iff₀ hd]
    have : exp (-a) ≤ 1 / 2048 := le_trans hE (by norm_num)
    nlinarith
  · rw [div_le_iff₀ hd]; nlinarith

theorem large_neg (a : ℝ) (h : 128 ≤ a) : a * exp (-a) / (1 + exp (-a)) ≤ 1 / 2 ^ 142 := by
  have hE0 : 0 < exp (-a) := exp_pos _
  have hd : 1 ≤ 1 + exp (-a) := by linarith
  have k : a * exp (-a) ≤ 256 * exp (-128) := by
    have hb := Real.add_one_le_exp (a - 128)
    have e : exp (-a) * exp (a - 128) = exp (-128) := by rw [← Real.exp_add]; ring_nf
    have hq : 0 < exp (a - 128) := exp_pos _
    have : a ≤ 256 * exp (a - 128) := by nlinarith
    calc a * exp (-a) ≤ 256 * exp (a - 128) * exp (-a) := mul_le_mul_of_nonneg_right this hE0.le
      _ = 256 * exp (-128) := by rw [mul_assoc, mul_comm (exp (a - 128)), e]
  have g := expm_small 128 le_rfl
  calc a * exp (-a) / (1 + exp (-a)) ≤ a * exp (-a) := div_le_self (by nlinarith) hd
    _ ≤ 256 * exp (-128) := k
    _ ≤ 256 * (1 / 2 ^ 150) := by nlinarith
    _ = 1 / 2 ^ 142 := by norm_num

/-! ## The middle way: e^-y at 2^54 -/

/-- as `One.F32.chain_neg`, at 2^54 -/
theorem chain54 (M t : ℕ) (hY2 : (M : ℝ) / 2 ^ t ≤ 1 / 2) (l : List ℕ) (hl : ∀ i ∈ l, 1 ≤ i) (L U : ℕ) (h : ℝ)
    (h0 : 0 ≤ h) (h3 : h ≤ 1) (h1 : (L : ℝ) ≤ 2 ^ 54 * h) (h2 : 2 ^ 54 * h ≤ U) :
    ((l.foldl (cst M t) (L, U)).1 : ℝ) ≤ 2 ^ 54 * F32.hfold (-((M : ℝ) / 2 ^ t)) l h ∧
      2 ^ 54 * F32.hfold (-((M : ℝ) / 2 ^ t)) l h ≤ (l.foldl (cst M t) (L, U)).2 := by
  induction l generalizing L U h with
  | nil => exact ⟨h1, h2⟩
  | cons i l ih =>
    have hi : 1 ≤ i := hl i (by simp)
    simp only [List.foldl, F32.hfold] at *
    have hY : (0 : ℝ) ≤ (M : ℝ) / 2 ^ t := by positivity
    have hI : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hI0 : (0 : ℝ) < i := by linarith
    have hq : (M : ℝ) / 2 ^ t * h / i ≤ 1 / 2 := by
      rw [div_le_iff₀ hI0]; nlinarith [mul_le_mul h3 hY2 hY (by norm_num : (0:ℝ) ≤ 1)]
    have hq0 : 0 ≤ (M : ℝ) / 2 ^ t * h / i := by positivity
    have e : 1 + -((M : ℝ) / 2 ^ t) * h / i = 1 - (M : ℝ) / 2 ^ t * h / i := by ring
    rw [e]
    apply ih (fun j hj => hl j (by simp [hj])) _ _ _ (by linarith) (by linarith)
    · obtain ⟨_, b⟩ := F32.q_bounds M U t i hi
      have : (M : ℝ) / 2 ^ t * (2 ^ 54 * h) / i ≤ (M : ℝ) / 2 ^ t * U / i := by
        apply div_le_div_of_nonneg_right _ hI0.le; exact mul_le_mul_of_nonneg_left h2 hY
      simp only [cst]
      apply F32.cast_tsub_le _ _ _ (by nlinarith)
      push_cast
      have e : (2 : ℝ) ^ 54 * (1 - (M : ℝ) / 2 ^ t * h / i) = 2 ^ 54 - (M : ℝ) / 2 ^ t * (2 ^ 54 * h) / i := by ring
      rw [e]; linarith
    · obtain ⟨a, _⟩ := F32.q_bounds M L t i hi
      have : (M : ℝ) / 2 ^ t * L / i ≤ (M : ℝ) / 2 ^ t * (2 ^ 54 * h) / i := by
        apply div_le_div_of_nonneg_right _ hI0.le; exact mul_le_mul_of_nonneg_left h1 hY
      simp only [cst]
      refine le_trans ?_ (F32.le_cast_tsub _ _)
      push_cast
      have e : (2 : ℝ) ^ 54 * (1 - (M : ℝ) / 2 ^ t * h / i) = 2 ^ 54 - (M : ℝ) / 2 ^ t * (2 ^ 54 * h) / i := by ring
      rw [e]; linarith

/-- **the enclosure of e^-y after the chain** -/
theorem chn_encl (M t : ℕ) (hY2 : (M : ℝ) / 2 ^ t ≤ 1 / 2) :
    (((chn M t).1 - 1 : ℕ) : ℝ) ≤ 2 ^ 54 * exp (-((M : ℝ) / 2 ^ t)) ∧
      2 ^ 54 * exp (-((M : ℝ) / 2 ^ t)) ≤ (((chn M t).2 + 1 : ℕ) : ℝ) := by
  have hl : ∀ i ∈ F32.idx, 1 ≤ i := by decide
  have hY : (0 : ℝ) ≤ (M : ℝ) / 2 ^ t := by positivity
  obtain ⟨a, b⟩ := chain54 M t hY2 F32.idx hl (2 ^ 54) (2 ^ 54) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have tb := abs_le.1 (F32.taylor18 (-((M : ℝ) / 2 ^ t)) (by rw [abs_neg, abs_of_nonneg hY]; exact hY2))
  have p1 := mul_le_mul_of_nonneg_left tb.2 (by positivity : (0 : ℝ) ≤ 2 ^ 54)
  have p2 := mul_le_mul_of_nonneg_left tb.1 (by positivity : (0 : ℝ) ≤ 2 ^ 54)
  have e : (2 : ℝ) ^ 54 * (1 / 2 ^ 62) ≤ 1 := by norm_num
  have e2 : -1 ≤ (2 : ℝ) ^ 54 * -(1 / 2 ^ 62) := by norm_num
  simp only [chn] at *
  constructor
  · apply F32.cast_tsub_le _ _ _ (by positivity); push_cast; nlinarith
  · push_cast; nlinarith

/-! ## m 2^-f, and squaring -/

noncomputable def fw (p : ℕ × ℕ) : ℝ := (p.1 : ℝ) / 2 ^ p.2

theorem fw_nonneg (p : ℕ × ℕ) : 0 ≤ fw p := by unfold fw; positivity

theorem sh_le (m : ℕ) : 31 ≤ shOf m ∧ shOf m ≤ 32 := by unfold shOf; split <;> omega

theorem pow_sub2 (f s : ℕ) (h : s ≤ 2 * f) : (2 : ℝ) ^ (2 * f - s) * 2 ^ s = (2 ^ f) ^ 2 := by
  rw [← pow_add, ← pow_mul, Nat.sub_add_cancel h]; ring_nf

theorem fw_sqD (p : ℕ × ℕ) (hf : 32 ≤ p.2) : fw (sqD p) ≤ fw p ^ 2 := by
  obtain ⟨s1, s2⟩ := sh_le p.1
  unfold fw sqD; simp only
  have hs := pow_sub2 p.2 (shOf p.1) (by omega)
  obtain ⟨a, _⟩ := F32.fl_bounds (p.1 * p.1) (2 ^ shOf p.1) (by positivity)
  push_cast at a
  have h1 : (0 : ℝ) < 2 ^ (2 * p.2 - shOf p.1) := by positivity
  have h2 : (0 : ℝ) < 2 ^ shOf p.1 := by positivity
  rw [div_pow, div_le_div_iff₀ h1 (by positivity), ← hs]
  nlinarith

theorem fw_sqU (p : ℕ × ℕ) (hf : 32 ≤ p.2) : fw p ^ 2 ≤ fw (sqU p) := by
  obtain ⟨s1, s2⟩ := sh_le p.1
  unfold fw sqU; simp only
  have hs := pow_sub2 p.2 (shOf p.1) (by omega)
  obtain ⟨_, b⟩ := F32.fl_bounds (p.1 * p.1) (2 ^ shOf p.1) (by positivity)
  push_cast at b ⊢
  have h1 : (0 : ℝ) < 2 ^ (2 * p.2 - shOf p.1) := by positivity
  have h2 : (0 : ℝ) < 2 ^ shOf p.1 := by positivity
  rw [div_pow, div_le_div_iff₀ (by positivity) h1, ← hs]
  nlinarith

theorem sqB_encl (n : ℕ) (st : (ℕ × ℕ) × (ℕ × ℕ)) (X : ℝ) (h1 : fw st.1 ≤ X) (h2 : X ≤ fw st.2)
    (f1 : 32 ≤ st.1.2) (f2 : 32 ≤ st.2.2) :
    fw (sqB^[n] st).1 ≤ X ^ (2 ^ n) ∧ X ^ (2 ^ n) ≤ fw (sqB^[n] st).2 ∧ 32 ≤ (sqB^[n] st).1.2 ∧ 32 ≤ (sqB^[n] st).2.2 := by
  induction n with
  | zero => simpa using ⟨h1, h2, f1, f2⟩
  | succ n ih =>
    obtain ⟨a1, a2, a3, a4⟩ := ih
    rw [Function.iterate_succ_apply']
    have hX : 0 ≤ X ^ 2 ^ n := le_trans (fw_nonneg _) a1
    obtain ⟨s1, s2⟩ := sh_le (sqB^[n] st).1.1
    obtain ⟨s3, s4⟩ := sh_le (sqB^[n] st).2.1
    rw [pow_succ, pow_mul]
    refine ⟨le_trans (fw_sqD _ a3) (pow_le_pow_left₀ (fw_nonneg _) a1 2),
      le_trans (pow_le_pow_left₀ hX a2 2) (fw_sqU _ a4), ?_, ?_⟩
    · simp only [sqB, sqD]; omega
    · simp only [sqB, sqU]; omega

/-! ## x on the middle way: 117 ≤ ex ≤ 133 -/

theorem size_mid (x : BitVec 16) (h : 1 ≤ exN x.toNat) : (size x : ℝ) = (frN x.toNat + 128) * 2 ^ (exN x.toNat - 1) := by
  rw [size_eq]; unfold szN; rw [if_neg (by omega)]; push_cast; ring

theorem av_K (x : BitVec 16) (h : 1 ≤ exN x.toNat) : av x * 2 ^ 298 = (frN x.toNat + 128 : ℝ) * 2 ^ (exN x.toNat + 164) := by
  unfold av; rw [size_mid x h]
  have : (2 : ℝ) ^ (exN x.toNat - 1) * 2 ^ 165 = 2 ^ (exN x.toNat + 164) := by rw [← pow_add]; congr 1; omega
  field_simp; linear_combination this

theorem av_split (x : BitVec 16) (h1 : 117 ≤ exN x.toNat) (h2 : exN x.toNat ≤ 133) :
    av x = (2 ^ sN x.toNat : ℕ) * ((frN x.toNat + 128 : ℕ) / (2 : ℝ) ^ tN x.toNat) := by
  unfold av; rw [size_mid x (by omega)]
  have e : exN x.toNat - 1 + tN x.toNat = sN x.toNat + 133 := by unfold tN sN; split <;> omega
  have : (2 : ℝ) ^ (exN x.toNat - 1) * 2 ^ tN x.toNat = 2 ^ sN x.toNat * 2 ^ 133 := by rw [← pow_add, ← pow_add, e]
  push_cast; field_simp; linear_combination this

theorem y_half (x : BitVec 16) (h1 : 117 ≤ exN x.toNat) (h2 : exN x.toNat ≤ 133) :
    ((frN x.toNat + 128 : ℕ) : ℝ) / 2 ^ tN x.toNat ≤ 1 / 2 := by
  have hM : frN x.toNat + 128 < 256 := by unfold frN; omega
  have ht : 9 ≤ tN x.toNat := by unfold tN sN; split <;> omega
  rw [div_le_iff₀ (by positivity)]
  have : (2 : ℝ) ^ 9 ≤ 2 ^ tN x.toNat := pow_le_pow_right₀ (by norm_num) ht
  have : ((frN x.toNat + 128 : ℕ) : ℝ) ≤ 256 := by exact_mod_cast hM.le
  nlinarith

theorem st0_encl (M t : ℕ) (hY2 : (M : ℝ) / 2 ^ t ≤ 1 / 2) :
    fw ((((chn M t).1 - 1) / 2 ^ 22, 32)) ≤ exp (-((M : ℝ) / 2 ^ t)) ∧
      exp (-((M : ℝ) / 2 ^ t)) ≤ fw ((((chn M t).2 + 1) / 2 ^ 22 + 1, 32)) := by
  obtain ⟨a, b⟩ := chn_encl M t hY2
  obtain ⟨a1, _⟩ := F32.fl_bounds ((chn M t).1 - 1) (2 ^ 22) (by positivity)
  obtain ⟨_, b1⟩ := F32.fl_bounds ((chn M t).2 + 1) (2 ^ 22) (by positivity)
  unfold fw; simp only
  push_cast at a1 b1 a b ⊢
  constructor
  · rw [div_le_iff₀ (by positivity)]; nlinarith
  · rw [le_div_iff₀ (by positivity)]; nlinarith

/-- **e^-|x| between the two numbers after the squarings** -/
theorem stE_encl (x : BitVec 16) (h1 : 117 ≤ exN x.toNat) (h2 : exN x.toNat ≤ 133) :
    fw (stE x.toNat).1 ≤ exp (-av x) ∧ exp (-av x) ≤ fw (stE x.toNat).2 ∧ 32 ≤ (stE x.toNat).1.2 ∧ 32 ≤ (stE x.toNat).2.2 := by
  have hy := y_half x h1 h2
  obtain ⟨a, b⟩ := st0_encl _ _ hy
  have e : exp (-av x) = exp (-(((frN x.toNat + 128 : ℕ) : ℝ) / 2 ^ tN x.toNat)) ^ (2 ^ sN x.toNat) := by
    rw [av_split x h1 h2, ← Real.exp_nat_mul]; congr 1; ring
  rw [e]
  exact sqB_encl _ (st0 x.toNat) _ a b le_rfl le_rfl

theorem F_bounds (n : ℕ) (E : ℝ) (h1 : fw (stE n).1 ≤ E) (h2 : E ≤ fw (stE n).2) (f1 : 32 ≤ (stE n).1.2) (f2 : 32 ≤ (stE n).2.2) :
    (FL n : ℝ) ≤ 2 ^ 31 * (1 + E) ∧ 2 ^ 31 * (1 + E) ≤ FU n := by
  have k : ∀ f : ℕ, 32 ≤ f → (2 : ℝ) ^ (f - 31) * 2 ^ 31 = 2 ^ f := fun f hf => by rw [← pow_add]; congr 1; omega
  obtain ⟨a, _⟩ := F32.fl_bounds (stE n).1.1 (2 ^ ((stE n).1.2 - 31)) (by positivity)
  obtain ⟨_, b⟩ := F32.fl_bounds (stE n).2.1 (2 ^ ((stE n).2.2 - 31)) (by positivity)
  have k1 := k _ f1
  have k2 := k _ f2
  unfold fw at h1 h2
  unfold FL FU
  push_cast at a b ⊢
  have p1 : (0 : ℝ) < 2 ^ ((stE n).1.2 - 31) := by positivity
  have p2 : (0 : ℝ) < 2 ^ ((stE n).2.2 - 31) := by positivity
  rw [div_le_iff₀ (by positivity)] at h1
  rw [le_div_iff₀ (by positivity)] at h2
  constructor
  · rw [← k1] at h1; nlinarith
  · rw [← k2] at h2; nlinarith

theorem FL_pos (n : ℕ) : (0 : ℝ) < FL n := by unfold FL; positivity

set_option maxHeartbeats 4000000 in
/-- **the middle way: the two whole numbers lie around |silu x| 2^298** -/
theorem mid_encl (x : BitVec 16) (h1 : 117 ≤ exN x.toNat) (h2 : exN x.toNat ≤ 133) (hL : 726 ≤ eoL x.toNat) (hU : 726 ≤ eoU x.toNat) :
    (QL x.toNat * 2 ^ (eoL x.toNat - 726) : ℕ) ≤ |silu (sv x)| * 2 ^ 298 ∧
      |silu (sv x)| * 2 ^ 298 ≤ (QU x.toNat * 2 ^ (eoU x.toNat - 726) : ℕ) := by
  obtain ⟨e1, e2, f1, f2⟩ := stE_encl x h1 h2
  have E0 : 0 < exp (-av x) := exp_pos _
  obtain ⟨b1, b2⟩ := F_bounds x.toNat _ e1 e2 f1 f2
  have hFL := FL_pos x.toNat
  have hFU : (0 : ℝ) < FU x.toNat := by nlinarith
  have hK := av_K x (by omega)
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = av x * 2 ^ 298 := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hKdef]; exact mul_nonneg (av_nonneg x) (by positivity)
  have hT : |silu (sv x)| * 2 ^ 298 = if sgN x.toNat ≠ 0 then K * exp (-av x) / (1 + exp (-av x)) else K / (1 + exp (-av x)) := by
    rw [abs_silu, neg_eq, hKdef]
    by_cases hs : sgN x.toNat ≠ 0
    · simp only [hs, decide_true, if_true, ne_eq, not_false_eq_true]; ring
    · simp only [hs, decide_false, if_false, Bool.false_eq_true]; ring
  obtain ⟨qa, _⟩ := F32.fl_bounds (nL x.toNat) (FU x.toNat) (by unfold FU; positivity)
  obtain ⟨_, qb⟩ := F32.fl_bounds (nU x.toNat) (FL x.toNat) (by unfold FL; positivity)
  have d1 : (1 : ℝ) + exp (-av x) > 0 := by linarith
  rw [hT]
  unfold QL QU
  by_cases hs : sgN x.toNat ≠ 0
  · -- x < 0
    have hLe : eoL x.toNat = exN x.toNat + 898 - (stE x.toNat).1.2 := by unfold eoL; rw [if_pos hs]
    have hUe : eoU x.toNat = exN x.toNat + 898 - (stE x.toNat).2.2 := by unfold eoU; rw [if_pos hs]
    have pL : (2 : ℝ) ^ (eoL x.toNat - 726) * 2 ^ (stE x.toNat).1.2 = 2 ^ (exN x.toNat + 172) := by rw [← pow_add]; congr 1; omega
    have pU : (2 : ℝ) ^ (eoU x.toNat - 726) * 2 ^ (stE x.toNat).2.2 = 2 ^ (exN x.toNat + 172) := by rw [← pow_add]; congr 1; omega
    have nLe : (nL x.toNat : ℝ) = ((frN x.toNat + 128 : ℕ) : ℝ) * (stE x.toNat).1.1 * 2 ^ 23 := by unfold nL; rw [if_pos hs]; push_cast; ring
    have nUe : (nU x.toNat : ℝ) = ((frN x.toNat + 128 : ℕ) : ℝ) * (stE x.toNat).2.1 * 2 ^ 23 := by unfold nU; rw [if_pos hs]; push_cast; ring
    have kk : K * 2 ^ 31 = ((frN x.toNat + 128 : ℕ) : ℝ) * 2 ^ 23 * 2 ^ (exN x.toNat + 172) := by
      rw [hKdef, hK, show exN x.toNat + 172 = (exN x.toNat + 164) + 8 by ring, pow_add]; push_cast; ring
    unfold fw at e1 e2
    rw [if_pos hs]
    have P1 : (0 : ℝ) < 2 ^ (stE x.toNat).1.2 := by positivity
    have P2 : (0 : ℝ) < 2 ^ (stE x.toNat).2.2 := by positivity
    have P3 : (0 : ℝ) < 2 ^ (eoL x.toNat - 726) := by positivity
    have P4 : (0 : ℝ) < 2 ^ (eoU x.toNat - 726) := by positivity
    rw [div_le_iff₀ P1] at e1
    rw [le_div_iff₀ P2] at e2
    rw [nLe] at qa; rw [nUe] at qb
    push_cast
    constructor
    · rw [le_div_iff₀ d1]
      have A : (((nL x.toNat / FU x.toNat : ℕ) : ℝ) * 2 ^ (eoL x.toNat - 726) * (1 + exp (-av x))) * 2 ^ 31 ≤
          ((nL x.toNat / FU x.toNat : ℕ) : ℝ) * 2 ^ (eoL x.toNat - 726) * FU x.toNat := by
        have := mul_le_mul_of_nonneg_left b2 (by positivity : (0 : ℝ) ≤ ((nL x.toNat / FU x.toNat : ℕ) : ℝ) * 2 ^ (eoL x.toNat - 726))
        linarith
      have B := mul_le_mul_of_nonneg_right qa P3.le
      have C := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ ((frN x.toNat + 128 : ℕ) : ℝ) * 2 ^ 23 * 2 ^ (eoL x.toNat - 726))
      have D : ((frN x.toNat + 128 : ℕ) : ℝ) * 2 ^ 23 * 2 ^ (eoL x.toNat - 726) * (exp (-av x) * 2 ^ (stE x.toNat).1.2) =
          K * exp (-av x) * 2 ^ 31 := by
        rw [show ((frN x.toNat + 128 : ℕ) : ℝ) * 2 ^ 23 * 2 ^ (eoL x.toNat - 726) * (exp (-av x) * 2 ^ (stE x.toNat).1.2) =
          ((frN x.toNat + 128 : ℕ) : ℝ) * 2 ^ 23 * exp (-av x) * (2 ^ (eoL x.toNat - 726) * 2 ^ (stE x.toNat).1.2) by ring, pL]
        linear_combination (-exp (-av x)) * kk
      linarith
    · rw [div_le_iff₀ d1]
      have A : (((nU x.toNat / FL x.toNat : ℕ) : ℝ) + 1) * 2 ^ (eoU x.toNat - 726) * FL x.toNat ≤
          ((((nU x.toNat / FL x.toNat : ℕ) : ℝ) + 1) * 2 ^ (eoU x.toNat - 726) * (1 + exp (-av x))) * 2 ^ 31 := by
        have := mul_le_mul_of_nonneg_left b1 (by positivity : (0 : ℝ) ≤ (((nU x.toNat / FL x.toNat : ℕ) : ℝ) + 1) * 2 ^ (eoU x.toNat - 726))
        linarith
      have B := mul_le_mul_of_nonneg_right qb.le P4.le
      have C := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ ((frN x.toNat + 128 : ℕ) : ℝ) * 2 ^ 23 * 2 ^ (eoU x.toNat - 726))
      have D : ((frN x.toNat + 128 : ℕ) : ℝ) * 2 ^ 23 * 2 ^ (eoU x.toNat - 726) * (exp (-av x) * 2 ^ (stE x.toNat).2.2) =
          K * exp (-av x) * 2 ^ 31 := by
        rw [show ((frN x.toNat + 128 : ℕ) : ℝ) * 2 ^ 23 * 2 ^ (eoU x.toNat - 726) * (exp (-av x) * 2 ^ (stE x.toNat).2.2) =
          ((frN x.toNat + 128 : ℕ) : ℝ) * 2 ^ 23 * exp (-av x) * (2 ^ (eoU x.toNat - 726) * 2 ^ (stE x.toNat).2.2) by ring, pU]
        linear_combination (-exp (-av x)) * kk
      linarith
  · -- x > 0
    have hLe : eoL x.toNat = exN x.toNat + 866 := by unfold eoL; rw [if_neg hs]
    have hUe : eoU x.toNat = exN x.toNat + 866 := by unfold eoU; rw [if_neg hs]
    have nLe : (nL x.toNat : ℝ) = ((frN x.toNat + 128 : ℕ) : ℝ) * 2 ^ 55 := by unfold nL; rw [if_neg hs]; push_cast; ring
    have nUe : (nU x.toNat : ℝ) = ((frN x.toNat + 128 : ℕ) : ℝ) * 2 ^ 55 := by unfold nU; rw [if_neg hs]; push_cast; ring
    have kk : K * 2 ^ 31 = ((frN x.toNat + 128 : ℕ) : ℝ) * 2 ^ 55 * 2 ^ (exN x.toNat + 140) := by
      rw [hKdef, hK]; push_cast; ring
    rw [if_neg hs, hLe, hUe, show exN x.toNat + 866 - 726 = exN x.toNat + 140 by omega]
    rw [nLe] at qa; rw [nUe] at qb
    have P3 : (0 : ℝ) < 2 ^ (exN x.toNat + 140) := by positivity
    push_cast
    constructor
    · rw [le_div_iff₀ d1]
      have A := mul_le_mul_of_nonneg_left b2 (by positivity : (0 : ℝ) ≤ ((nL x.toNat / FU x.toNat : ℕ) : ℝ) * 2 ^ (exN x.toNat + 140))
      have B := mul_le_mul_of_nonneg_right qa P3.le
      linarith
    · rw [div_le_iff₀ d1]
      have A := mul_le_mul_of_nonneg_left b1 (by positivity : (0 : ℝ) ≤ (((nU x.toNat / FL x.toNat : ℕ) : ℝ) + 1) * 2 ^ (exN x.toNat + 140))
      have B := mul_le_mul_of_nonneg_right qb.le P3.le
      linarith

end One.G.SL
