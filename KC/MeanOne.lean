import KC.TreeSum

/-!
# The mean from an uncertain sum

The mean of `n` numbers is defined as: the exact sum `S`, rounded to fp64 (`r`), divided by `n` in fp64 (`r` again), rounded to fp32 (`q`).
The kernel knows only an interval `[lo, hi]` that holds `S`. Its ends are fp64 numbers, so `r lo = lo` and `r hi = hi`.
If both ends give the same fp32 number, the definition gives that number too.
-/

namespace KC.MeanOne

variable {β : Type*} [PartialOrder β]

/-- **The decision for the mean**, with all three roundings of its definition. -/
theorem mean_decided {r : ℝ → ℝ} {q : ℝ → β} (mr : Monotone r) (mq : Monotone q) {S lo hi n : ℝ} (hn : 0 < n)
    (flo : r lo = lo) (fhi : r hi = hi) (h1 : lo ≤ S) (h2 : S ≤ hi)
    (same : q (r (lo / n)) = q (r (hi / n))) : q (r (r S / n)) = q (r (lo / n)) := by
  have a : lo ≤ r S := flo ▸ mr h1
  have b : r S ≤ hi := fhi ▸ mr h2
  have a' := mq (mr (div_le_div_of_nonneg_right a hn.le))
  have b' := mq (mr (div_le_div_of_nonneg_right b hn.le))
  exact le_antisymm (same ▸ b') a'

/-- **From the tree to the answer.** `s` is the sum of the numbers in any tree of depth at most `d`, `a` the sum of their absolute values in the same tree,
both with every addition rounded; `e` is any number with the stated room. Rounding a rounded number changes nothing (`idem`). -/
theorem mean_right {r : ℝ → ℝ} {q : ℝ → β} {u : ℝ} (hu : 0 ≤ u) (h : ∀ x, |r x - x| ≤ u * |x|)
    (mr : Monotone r) (idem : ∀ x, r (r x) = r x) (mq : Monotone q) (t : TreeSum.T) (d : ℕ) (hd : t.depth ≤ d)
    (small : (d : ℝ) * u ≤ 1 / 1000) {e n : ℝ} (hn : 0 < n) (e0 : 0 ≤ e)
    (room : 1.003 * (d * u) * t.flabs r + u * (|t.fl r| + e) ≤ e)
    (same : q (r (r (t.fl r - e) / n)) = q (r (r (t.fl r + e) / n))) :
    q (r (r t.sum / n)) = q (r (r (t.fl r - e) / n)) := by
  obtain ⟨h1, h2⟩ := TreeSum.ends_hold hu h (TreeSum.error_by_computed hu h t d hd small) room e0
  exact mean_decided mr mq hn (idem _) (idem _) h1 h2 same

end KC.MeanOne

#print axioms KC.MeanOne.mean_decided
#print axioms KC.MeanOne.mean_right
