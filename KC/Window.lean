import KC.Block

/-!
# How wide must the window be?

Terms are multiples of `2^lo` (the last place of the smallest product). A unit that aligns
three or more terms to the largest one and keeps `w` bits is right on every input exactly
when the window reaches down to `2^lo`: with less, `M + (-M) + 2^lo` loses its answer.
-/

namespace KC

/-- What the unit adds up: every term cut at `2^(k-w)`, with `k` the scale. -/
noncomputable def cutSum (cut : ℝ → ℝ → ℝ) (w k : ℤ) (t : Fin 3 → ℝ) : ℝ := ∑ i, cut (2 ^ (k - w)) (t i)

/-- Enough: if the grid is no coarser than `2^lo`, nothing is lost, so any final rounding gives
the rounded exact sum. Holds for any number of terms. -/
theorem window_enough {ι : Type*} [Fintype ι] {cut : ℝ → ℝ → ℝ} (hc : GridRound cut) {w k lo : ℤ}
    (h : k - w ≤ lo) (R : ℝ → ℝ) (n : ι → ℤ) :
    R (∑ i, cut (2 ^ (k - w)) (n i * 2 ^ lo)) = R (∑ i, (n i : ℝ) * 2 ^ lo) := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ lo - (k - w) by omega)
  have e : (2:ℝ) ^ lo = ((2 ^ m : ℤ) : ℝ) * 2 ^ (k - w) := by
    push_cast; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hc.fix (q := 2 ^ (k - w)) (by positivity) (n i * 2 ^ m)
  rw [e, ← mul_assoc, ← Int.cast_mul]; exact this

/-- `cut` drops positive values smaller than one step. True for cutting toward zero and down. -/
def Drops (cut : ℝ → ℝ → ℝ) : Prop := ∀ q x : ℝ, 0 < q → 0 < x → x < q → cut q x = 0

theorem cutDown_drops : Drops cutDown := fun q x hq hx h => by
  have : ⌊x / q⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by positivity, (div_lt_one hq).mpr h⟩
  simp [cutDown, this]

theorem cutZero_drops : Drops cutZero := fun q x hq hx h => by
  have := cutDown_drops q x hq hx h
  unfold cutZero; rw [ite_eq_left hx.le]; exact this

/-- The input that a narrow window gets wrong. -/
noncomputable def witness (k lo : ℤ) : Fin 3 → ℝ := ![2 ^ (k - 1), -2 ^ (k - 1), 2 ^ lo]

theorem witness_sum (k lo : ℤ) : ∑ i, witness k lo i = 2 ^ lo := by
  simp [witness, Fin.sum_univ_three]

/-- Needed: one bit short and the unit returns 0 where the exact sum is `2^lo`. -/
theorem window_short {cut : ℝ → ℝ → ℝ} (hc : GridRound cut) (hd : Drops cut) {w k lo : ℤ}
    (hw : 1 ≤ w) (h : lo < k - w) : cutSum cut w k (witness k lo) = 0 := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k - 1 - (k - w) by omega)
  have e : (2:ℝ) ^ (k - 1) = ((2 ^ m : ℤ) : ℝ) * 2 ^ (k - w) := by
    push_cast; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
  have q : (0:ℝ) < 2 ^ (k - w) := by positivity
  have h1 : cut (2 ^ (k - w)) (2 ^ (k - 1)) = 2 ^ (k - 1) := by rw [e]; exact hc.fix q _
  have h2 : cut (2 ^ (k - w)) (-2 ^ (k - 1)) = -2 ^ (k - 1) := by
    have := hc.fix q (-(2 ^ m)); rw [Int.cast_neg, neg_mul, ← e] at this; exact this
  have h3 : cut (2 ^ (k - w)) (2 ^ lo) = 0 :=
    hd _ _ q (by positivity) (zpow_lt_zpow_right₀ (by norm_num) h)
  simp [cutSum, witness, Fin.sum_univ_three, h1, h2, h3]

/-- **Exact window for a correctly rounded block.** `R` is the output rounding; it must keep 0
and `2^lo` apart. The unit is right on all sums of three multiples of `2^lo` with scale `k`
if and only if its window reaches `2^lo`. -/
theorem window_iff {cut : ℝ → ℝ → ℝ} (hc : GridRound cut) (hd : Drops cut) {w k lo : ℤ} (hw : 1 ≤ w)
    (hk : lo ≤ k - 1) (R : ℝ → ℝ) (hR : R 0 ≠ R (2 ^ lo)) :
    (∀ n : Fin 3 → ℤ, (∀ i, |(n i : ℝ) * 2 ^ lo| < 2 ^ k) →
        R (cutSum cut w k fun i => n i * 2 ^ lo) = R (∑ i, (n i : ℝ) * 2 ^ lo)) ↔ k - w ≤ lo := by
  constructor
  · intro H
    by_contra h
    push_neg at h
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k - 1 - lo by omega)
    have e : (2:ℝ) ^ (k - 1) = ((2 ^ m : ℤ) : ℝ) * 2 ^ lo := by
      push_cast; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
    have hf : (fun i => ((![2 ^ m, -2 ^ m, 1] : Fin 3 → ℤ) i : ℝ) * 2 ^ lo) = witness k lo := by
      funext i; fin_cases i <;> simp [witness, e]
    have b1 : (2:ℝ) ^ (k - 1) < 2 ^ k := zpow_lt_zpow_right₀ (by norm_num) (by omega)
    have b2 : (2:ℝ) ^ lo < 2 ^ k := zpow_lt_zpow_right₀ (by norm_num) (by omega)
    have p1 : (0:ℝ) < 2 ^ (k - 1) := by positivity
    have p2 : (0:ℝ) < 2 ^ lo := by positivity
    have := H ![2 ^ m, -2 ^ m, 1] (fun i => by
      rw [show ((![2 ^ m, -2 ^ m, 1] : Fin 3 → ℤ) i : ℝ) * 2 ^ lo = witness k lo i from congrFun hf i]
      fin_cases i
      · simpa [witness, abs_of_pos p1] using b1
      · simpa [witness, abs_of_pos p1] using b1
      · simpa [witness, abs_of_pos p2] using b2)
    rw [hf, window_short hc hd hw h] at this
    have s : Finset.univ.sum (witness k lo) = 2 ^ lo := witness_sum k lo
    rw [s] at this
    exact hR this
  · intro h n _
    exact window_enough hc h R n

/-- **Two chips.** If one window reaches `2^lo` and the other does not, there is an input on
which the two units return different numbers. -/
theorem two_windows_disagree {cut₁ cut₂ : ℝ → ℝ → ℝ} (h₁ : GridRound cut₁) (d₁ : Drops cut₁)
    (h₂ : GridRound cut₂) {w₁ w₂ k lo : ℤ} (hw : 1 ≤ w₁) (hk : lo ≤ k - 1) (s₁ : lo < k - w₁) (s₂ : k - w₂ ≤ lo)
    (R : ℝ → ℝ) (hR : R 0 ≠ R (2 ^ lo)) :
    R (cutSum cut₁ w₁ k (witness k lo)) ≠ R (cutSum cut₂ w₂ k (witness k lo)) := by
  rw [window_short h₁ d₁ hw s₁]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k - 1 - lo by omega)
  have e : (2:ℝ) ^ (k - 1) = ((2 ^ m : ℤ) : ℝ) * 2 ^ lo := by
    push_cast; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
  have hf : witness k lo = fun i => ((![2 ^ m, -2 ^ m, 1] : Fin 3 → ℤ) i : ℝ) * 2 ^ lo := by
    funext i; fin_cases i <;> simp [witness, e]
  have : R (cutSum cut₂ w₂ k (witness k lo)) = R (2 ^ lo) := by
    rw [← witness_sum k lo, hf]; exact window_enough h₂ s₂ R _
  rwa [this]

end KC

#print axioms KC.window_iff
#print axioms KC.two_windows_disagree
