import KC.Sound

/-!
# A running bound on what was cut off, one per direction

The unit adds block after block into an accumulator that is itself cut. Next to it run two
registers: `P` bounds how much the result may be too small, `N` how much it may be too large.
Each may be rounded UP at every step, so a few bits are enough. Whatever the blocks, grids and
number of steps, the exact sum stays between `a - N` and `a + P`, so an answer that is given is
never wrong. Earlier circuits that carry an error bound: A. A. Jorgensen, US 9,817,662.
-/

namespace KC
variable {ι : Type*} [Fintype ι]

open Classical in
/-- Upper limit of what a cut at step `q` takes away from a positive `x`. -/
noncomputable def lossUp (q x : ℝ) : ℝ := if 0 < x ∧ cutZero q x ≠ x then q else 0

open Classical in
/-- The same for a negative `x`. -/
noncomputable def lossDown (q x : ℝ) : ℝ := if x < 0 ∧ cutZero q x ≠ x then q else 0

theorem loss_between {q : ℝ} (hq : 0 < q) (x : ℝ) :
    cutZero q x - lossDown q x ≤ x ∧ x ≤ cutZero q x + lossUp q x := by
  have h := loss_bounds hq x
  unfold lossUp lossDown
  constructor
  · by_cases c : x < 0 ∧ cutZero q x ≠ x
    · have := h.1; rw [if_pos c] at this ⊢; linarith
    · have := h.1; rw [if_neg c] at this ⊢; linarith
  · by_cases c : 0 < x ∧ cutZero q x ≠ x
    · have := h.2; rw [if_pos c] at this ⊢; linarith
    · have := h.2; rw [if_neg c] at this ⊢; linarith

/-- `Run ι S a P N`: after some steps the exact sum is `S`, the accumulator `a`, the bounds `P`, `N`.
In each step the terms and the old accumulator are cut at `q`, added exactly, and the sum is cut at `q'`. -/
inductive Run (ι : Type*) [Fintype ι] : ℝ → ℝ → ℝ → ℝ → Prop
  | start : Run ι 0 0 0 0
  | step {S a P N q q' P' N' : ℝ} (t : ι → ℝ) (h : Run ι S a P N) (hq : 0 < q) (hq' : 0 < q')
      (hP : P + ∑ i, lossUp q (t i) + lossUp q a + lossUp q' (∑ i, cutZero q (t i) + cutZero q a) ≤ P')
      (hN : N + ∑ i, lossDown q (t i) + lossDown q a + lossDown q' (∑ i, cutZero q (t i) + cutZero q a) ≤ N') :
      Run ι (S + ∑ i, t i) (cutZero q' (∑ i, cutZero q (t i) + cutZero q a)) P' N'

/-- The exact sum never leaves the interval. -/
theorem Run.inside {S a P N : ℝ} (h : Run ι S a P N) : a - N ≤ S ∧ S ≤ a + P := by
  induction h with
  | start => simp
  | @step S a P N q q' P' N' t _ hq hq' hP hN ih =>
    have ha := loss_between hq a
    have hs := loss_between hq' (∑ i, cutZero q (t i) + cutZero q a)
    have h1 : ∑ i, cutZero q (t i) - ∑ i, lossDown q (t i) ≤ ∑ i, t i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun i _ => (loss_between hq (t i)).1
    have h2 : ∑ i, t i ≤ ∑ i, cutZero q (t i) + ∑ i, lossUp q (t i) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ => (loss_between hq (t i)).2
    constructor <;> linarith [ih.1, ih.2, ha.1, ha.2, hs.1, hs.2]

/-- **Never wrong, running bounds.** An answer given from `a`, `P` and `N` is the rounded exact sum. -/
theorem run_never_wrong {R : ℝ → ℝ} (hR : Monotone R) {S a P N y : ℝ} (h : Run ι S a P N)
    (hy : certify R a N P = some y) : y = R S :=
  certify_sound hR h.inside.1 h.inside.2 hy

end KC

#print axioms KC.run_never_wrong
