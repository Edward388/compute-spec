import KC.Matmul

/-!
# A block of a GPU matrix unit: align, cut, add, round

The block model and the bound it leads to are due to Certunda (Zhang, Dimitrov, Bojja
Venkatakrishnan, Hamidi Dehshali, arXiv 2612.12468: Assumption 4.4, Lemma 4.5 and the
steps behind Equation (5)), which builds on published measurements of the hardware. The paper
proves the bound by hand. Our share is only a proof that Lean checks.

One block takes an accumulator `a` and exact products `t i`. It cuts every product to a
multiple of `2^(k-w)`, cuts the accumulator to a multiple of `2^(m-w)`, adds, and rounds. The
chips differ in the parameters: which terms fix the scales `k` and `m`, the window `w`, and the
roundings. That a real chip follows this model is NOT proved here.
Overflow, infinities and NaN are not modelled. Subnormal outputs are, including flushing.
-/

namespace KC

/-- `r q x` is a multiple of `q` less than one step `q` away from `x`. -/
structure GridRound (r : ℝ → ℝ → ℝ) : Prop where
  err : ∀ {q : ℝ}, 0 < q → ∀ x, |r q x - x| < q
  mono : ∀ {q : ℝ}, 0 < q → Monotone (r q)
  fix : ∀ {q : ℝ}, 0 < q → ∀ n : ℤ, r q (n * q) = n * q

/-- Cut toward minus infinity. -/
noncomputable def cutDown (q x : ℝ) : ℝ := ⌊x / q⌋ * q
/-- Cut toward zero. -/
noncomputable def cutZero (q x : ℝ) : ℝ := if 0 ≤ x then ⌊x / q⌋ * q else ⌈x / q⌉ * q

theorem cutDown_grid : GridRound cutDown where
  err {q} hq x := by
    have h1 := Int.floor_le (x / q)
    have h2 := Int.lt_floor_add_one (x / q)
    rw [le_div_iff₀ hq] at h1
    rw [div_lt_iff₀ hq] at h2
    unfold cutDown
    rw [abs_lt]; constructor <;> linarith
  mono {q} hq x y h := by
    unfold cutDown
    have : ⌊x / q⌋ ≤ ⌊y / q⌋ := Int.floor_le_floor (div_le_div_of_nonneg_right h hq.le)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hq.le
  fix {q} hq n := by simp [cutDown, hq.ne']

theorem cutZero_grid : GridRound cutZero where
  err {q} hq x := by
    unfold cutZero
    split_ifs
    · exact cutDown_grid.err hq x
    · have h1 := Int.le_ceil (x / q)
      have h2 := Int.ceil_lt_add_one (x / q)
      rw [div_le_iff₀ hq] at h1
      rw [← sub_lt_iff_lt_add, lt_div_iff₀ hq] at h2
      rw [abs_lt]; constructor <;> linarith
  mono {q} hq x y h := by
    have hd : x / q ≤ y / q := div_le_div_of_nonneg_right h hq.le
    unfold cutZero
    split_ifs with hx hy hy
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Int.floor_le_floor hd) hq.le
    · exact absurd (hx.trans h) hy
    · have a : ⌈x / q⌉ ≤ 0 := Int.ceil_le.mpr (by
        simpa using div_nonpos_of_nonpos_of_nonneg (not_le.mp hx).le hq.le)
      have b : 0 ≤ ⌊y / q⌋ := Int.floor_nonneg.mpr (div_nonneg hy hq.le)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast a.trans b) hq.le
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Int.ceil_le_ceil hd) hq.le
  fix {q} hq n := by unfold cutZero; split_ifs <;> simp [hq.ne']

/-- Nearest multiple of `q`; `tie` may break ties in any way. -/
structure Nearest (r : ℝ → ℝ → ℝ) : Prop extends GridRound r where
  half : ∀ {q : ℝ}, 0 < q → ∀ x, |r q x - x| ≤ q / 2

/-! ## Binades and rounding to `p` significant bits -/

/-- `2^E(v)` of the paper: the power of two just above `|v|`, and 0 for `v = 0`. -/
noncomputable def top (v : ℝ) : ℝ := if v = 0 then 0 else 2 ^ (Int.log 2 |v| + 1)

theorem top_nonneg (v : ℝ) : 0 ≤ top v := by unfold top; split_ifs <;> positivity

theorem abs_le_top (v : ℝ) : |v| ≤ top v := by
  unfold top; split_ifs with h
  · simp [h]
  · exact_mod_cast (Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |v|).le

theorem top_le (v : ℝ) : top v ≤ 2 * |v| := by
  unfold top; split_ifs with h
  · simp [h]
  · have := Int.zpow_log_le_self (b := 2) (by norm_num) (abs_pos.mpr h)
    rw [zpow_add₀ (by norm_num)]; push_cast at this; linarith

theorem top_mono {v w : ℝ} (h : |v| ≤ |w|) : top v ≤ top w := by
  by_cases hv : v = 0
  · simpa [top, hv] using top_nonneg w
  · have pv := abs_pos.mpr hv
    have hw : w ≠ 0 := abs_pos.mp (pv.trans_le h)
    simp only [top, hv, hw, ite_false]
    exact zpow_le_zpow_right₀ (by norm_num) (by have := Int.log_mono_right (b := 2) pv h; omega)

/-- Step of a `p`-bit format at `x`, never below the smallest step `2^e0`. -/
noncomputable def step (p e0 : ℤ) (x : ℝ) : ℝ := 2 ^ max (Int.log 2 |x| + 1 - p) e0

theorem step_pos (p e0 : ℤ) (x : ℝ) : 0 < step p e0 x := by unfold step; positivity

/-- Round to `p` significant bits, on the fixed grid `2^e0` near zero. -/
noncomputable def flt (r : ℝ → ℝ → ℝ) (p e0 : ℤ) (x : ℝ) : ℝ := r (step p e0 x) x

/-- Rounding to `p` bits never moves a value below the power of two under it. -/
theorem log_le_flt {r : ℝ → ℝ → ℝ} (hr : GridRound r) {p e0 : ℤ} (hp : 1 ≤ p) {x : ℝ}
    (hx : x ≠ 0) (he : e0 ≤ Int.log 2 |x| + 1 - p) :
    (2:ℝ) ^ Int.log 2 |x| ≤ |flt r p e0 x| := by
  set L := Int.log 2 |x|
  have hs : step p e0 x = 2 ^ (L + 1 - p) := by unfold step; rw [max_eq_left he]
  have hq : (0:ℝ) < 2 ^ (L + 1 - p) := by positivity
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ p - 1 by omega)
  have hg : (2:ℝ) ^ L = ((2 ^ n : ℤ) : ℝ) * 2 ^ (L + 1 - p) := by
    push_cast; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
  have hl : (2:ℝ) ^ L ≤ |x| := by
    exact_mod_cast Int.zpow_log_le_self (b := 2) (by norm_num) (abs_pos.mpr hx)
  unfold flt; rw [hs]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hl
    have := hr.mono hq hl
    rw [hg, hr.fix hq, ← hg] at this
    exact this.trans (le_abs_self _)
  · rw [abs_of_nonpos h] at hl
    have := hr.mono hq (show x ≤ -(2:ℝ) ^ L by linarith)
    have hf := hr.fix hq (-(2 ^ n))
    rw [Int.cast_neg, neg_mul, ← hg] at hf
    rw [hf] at this
    exact (le_neg.mp this).trans (neg_le_abs _)

/-- The step at `x`, seen from the rounded value: `2^(E(o)-p)`, or the smallest step. -/
theorem step_le {r : ℝ → ℝ → ℝ} (hr : GridRound r) {p e0 : ℤ} (hp : 1 ≤ p) {x : ℝ} (hx : x ≠ 0) :
    step p e0 x ≤ top (flt r p e0 x) * 2 ^ (-p) + 2 ^ e0 := by
  have h0 : 0 ≤ top (flt r p e0 x) * (2:ℝ) ^ (-p) := mul_nonneg (top_nonneg _) (by positivity)
  rcases le_total e0 (Int.log 2 |x| + 1 - p) with he | he
  · have h := log_le_flt hr hp hx he
    have pL : (0:ℝ) < 2 ^ Int.log 2 |x| := by positivity
    have ho : flt r p e0 x ≠ 0 := abs_pos.mp (pL.trans_le h)
    have hlog : Int.log 2 |x| ≤ Int.log 2 |flt r p e0 x| :=
      (Int.zpow_le_iff_le_log (b := 2) (by norm_num) (abs_pos.mpr ho)).mp (by exact_mod_cast h)
    have e0p : (0:ℝ) < 2 ^ e0 := by positivity
    have : step p e0 x ≤ top (flt r p e0 x) * 2 ^ (-p) := by
      unfold step top
      rw [max_eq_left he, ite_eq_right ho, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  · unfold step; rw [max_eq_right he]; linarith

/-! ## The block -/

/-- What distinguishes one matrix unit from another. -/
structure BlockUnit where
  /-- window: how many bits are kept below the scale -/
  w : ℤ
  /-- how products and the accumulator are cut -/
  cut : ℝ → ℝ → ℝ
  cut_ok : GridRound cut
  cutA : ℝ → ℝ → ℝ
  cutA_ok : GridRound cutA
  /-- scale of the products and of the accumulator, given the largest exponent `ep` among the
  products and the exponent `ea` of the accumulator -/
  prodScale : ℤ → ℤ → ℤ
  accScale : ℤ → ℤ → ℤ
  /-- everything after the cuts: any inner rounding and the rounding to fp32 -/
  fin : ℝ → ℝ
  /-- largest error of `fin`, as a multiple of `2^E(output)`, plus a constant near zero -/
  c : ℝ
  c0 : ℝ
  fin_ok : ∀ x, |fin x - x| ≤ c * top (fin x) + c0

namespace BlockUnit
variable {ι : Type*} [Fintype ι]

/-- One block: `ep`, `ea` are the exponents the hardware reads off its inputs. A zero
accumulator stays zero. -/
noncomputable def block (U : BlockUnit) (ep ea : ℤ) (t : ι → ℝ) (a : ℝ) : ℝ :=
  U.fin (∑ i, U.cut (2 ^ (U.prodScale ep ea - U.w)) (t i) + U.cutA (2 ^ (U.accScale ep ea - U.w)) a)

/-- **Error of one block**, for every unit: one step per product, one for the accumulator
if it is not zero, and the final rounding measured at the output. -/
theorem block_error (U : BlockUnit) (ep ea : ℤ) (t : ι → ℝ) (a : ℝ) :
    |U.block ep ea t a - (∑ i, t i + a)| ≤
      Fintype.card ι * 2 ^ (U.prodScale ep ea - U.w)
        + (if a = 0 then 0 else 2 ^ (U.accScale ep ea - U.w))
        + (U.c * top (U.block ep ea t a) + U.c0) := by
  set qp : ℝ := 2 ^ (U.prodScale ep ea - U.w) with hqp
  set qa : ℝ := 2 ^ (U.accScale ep ea - U.w) with hqa
  have pp : 0 < qp := by positivity
  have pa : 0 < qa := by positivity
  have h1 : |∑ i, U.cut qp (t i) - ∑ i, t i| ≤ Fintype.card ι * qp := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (U.cut_ok.err pp (t i)).le).trans ?_
    simp [Finset.card_univ]
  have h2 : |U.cutA qa a - a| ≤ if a = 0 then 0 else qa := by
    split_ifs with h
    · have := U.cutA_ok.fix pa 0
      simp only [Int.cast_zero, zero_mul] at this
      simp [h, this]
    · exact (U.cutA_ok.err pa a).le
  have h3 := U.fin_ok (∑ i, U.cut qp (t i) + U.cutA qa a)
  have e : U.block ep ea t a = U.fin (∑ i, U.cut qp (t i) + U.cutA qa a) := rfl
  rw [← e] at h3
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end BlockUnit

end KC

#print axioms KC.BlockUnit.block_error
