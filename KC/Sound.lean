import KC.Width

/-!
# "Right, or not sure" is never wrong

A unit aligns, cuts toward zero and adds. It reports two flags: something was lost from a
positive term, something was lost from a negative term. Software knows the scale. From this it
forms an interval that contains the exact sum, and answers only if the interval rounds to one number.
The theorems hold for every input, every length and every window; `R` is any monotone rounding.
The arithmetic that software uses to form the interval is taken to be exact here.
-/

namespace KC
variable {ι : Type*} [Fintype ι]

/-- Cutting a positive value loses at least 0 and less than one step; mirrored for negative ones. -/
theorem loss_bounds {q : ℝ} (hq : 0 < q) (x : ℝ) :
    (if x < 0 ∧ cutZero q x ≠ x then -q else 0) ≤ x - cutZero q x ∧
      x - cutZero q x ≤ (if 0 < x ∧ cutZero q x ≠ x then q else 0) := by
  have e := abs_lt.mp (cutZero_grid.err hq x)
  by_cases hc : cutZero q x = x
  · simp [hc]
  rcases lt_trichotomy x 0 with h | h | h
  · have h1 : ¬ 0 ≤ x := not_le.mpr h
    have h2 : x ≤ cutZero q x := by
      have := Int.le_ceil (x / q); rw [div_le_iff₀ hq] at this
      simpa [cutZero, h1] using this
    have h3 : ¬ 0 < x := not_lt.mpr h.le
    simp only [h, hc, h3, ne_eq, not_false_eq_true, and_self, false_and, ite_true, ite_false]
    constructor <;> linarith [e.1, e.2]
  · exact absurd (by simp [h, cutZero]) hc
  · have h2 : cutZero q x ≤ x := by
      have := Int.floor_le (x / q); rw [le_div_iff₀ hq] at this
      simpa [cutZero, h.le] using this
    have h3 : ¬ x < 0 := not_lt.mpr h.le
    simp only [h, hc, h3, ne_eq, not_false_eq_true, and_self, false_and, ite_true, ite_false]
    constructor <;> linarith [e.1, e.2]

/-- The exact sum lies between the cut sum minus (flag −)·n·q and plus (flag +)·n·q. -/
theorem flags_interval {q : ℝ} (hq : 0 < q) (t : ι → ℝ) (P N : Prop) [Decidable P] [Decidable N]
    (hP : (∃ i, 0 < t i ∧ cutZero q (t i) ≠ t i) → P) (hN : (∃ i, t i < 0 ∧ cutZero q (t i) ≠ t i) → N) :
    (∑ i, cutZero q (t i)) - (if N then Fintype.card ι * q else 0) ≤ ∑ i, t i ∧
      ∑ i, t i ≤ (∑ i, cutZero q (t i)) + (if P then Fintype.card ι * q else 0) := by
  classical
  have s : ∑ i, t i = (∑ i, cutZero q (t i)) + ∑ i, (t i - cutZero q (t i)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have up : ∑ i, (t i - cutZero q (t i)) ≤ if P then Fintype.card ι * q else 0 := by
    calc ∑ i, (t i - cutZero q (t i)) ≤ ∑ _i : ι, (if P then q else 0) := by
          refine Finset.sum_le_sum fun i _ => (loss_bounds hq (t i)).2.trans ?_
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exact absurd (hP ⟨i, h1⟩) h2
          · exact hq.le
          · exact le_rfl
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; split_ifs <;> simp
  have dn : -(if N then Fintype.card ι * q else 0) ≤ ∑ i, (t i - cutZero q (t i)) := by
    calc -(if N then Fintype.card ι * q else 0) = ∑ _i : ι, (if N then -q else 0) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; split_ifs <;> simp
      _ ≤ _ := by
          refine Finset.sum_le_sum fun i _ => le_trans ?_ (loss_bounds hq (t i)).1
          split_ifs with h1 h2 h2
          · exact le_rfl
          · linarith
          · exact absurd (hN ⟨i, h2⟩) h1
          · exact le_rfl
  rw [s]; constructor <;> linarith

/-- **Never wrong, one block.** For every input: if the rule answers, it answers the rounded exact
sum. A unit with a single flag is the case `P = N`; a unit with no report is `P = N = True`. -/
theorem flags_never_wrong {R : ℝ → ℝ} (hR : Monotone R) {q : ℝ} (hq : 0 < q) (t : ι → ℝ) (P N : Prop)
    [Decidable P] [Decidable N] (hP : (∃ i, 0 < t i ∧ cutZero q (t i) ≠ t i) → P)
    (hN : (∃ i, t i < 0 ∧ cutZero q (t i) ≠ t i) → N) {y : ℝ}
    (h : certify R (∑ i, cutZero q (t i)) (if N then Fintype.card ι * q else 0)
      (if P then Fintype.card ι * q else 0) = some y) : y = R (∑ i, t i) :=
  certify_sound hR (flags_interval hq t P N hP hN).1 (flags_interval hq t P N hP hN).2 h

/-- **Never wrong, many blocks.** Each block `j` has its own grid and its own interval; block values
are added exactly. If every block interval is valid, so is the total. -/
theorem blocks_never_wrong {κ : Type*} [Fintype κ] {R : ℝ → ℝ} (hR : Monotone R) (S l u s : κ → ℝ)
    (h : ∀ j, S j - l j ≤ s j ∧ s j ≤ S j + u j) {y : ℝ}
    (hy : certify R (∑ j, S j) (∑ j, l j) (∑ j, u j) = some y) : y = R (∑ j, s j) := by
  refine certify_sound hR ?_ ?_ hy
  · rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun j _ => (h j).1
  · rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j _ => (h j).2

end KC

#print axioms KC.flags_never_wrong
#print axioms KC.blocks_never_wrong
