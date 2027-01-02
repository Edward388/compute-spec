import Mathlib

/-!
# Rounding a quotient from its floor and one more bit

For a whole number `a` and `n > 0` let `z = 2 (a / n) + [a % n ≠ 0]` (the floor with one sticky bit, one place finer).
Rounding to nearest on any grid of even multiples ... (the grid points are multiples of 2g with g ≥ 1 in the finer units)
gives the same point for `z` as for the exact value 2a/n: the two lie in the same open interval between neighbouring
points of the finer grid that the midpoints of the coarse grid never cut.
-/

namespace One.G

/-- `z` and the exact `2a/n` lie on the same side of every number `2m + 1` ... of every odd number: for every whole `c`,
`c < z ↔ c < 2a/n` when `c` is even, and z and 2a/n are equal or both strictly between two neighbouring even numbers. -/
theorem sticky_same_side (a n c : ℕ) (hn : 0 < n) :
    ((2 * c : ℝ) < 2 * (a / n : ℕ) + (if a % n = 0 then 0 else 1) ↔ (2 * c : ℝ) < 2 * (a : ℝ) / n) ∧
    ((2 * c : ℝ) = 2 * (a / n : ℕ) + (if a % n = 0 then 0 else 1) ↔ (2 * c : ℝ) = 2 * (a : ℝ) / n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdm : (a : ℝ) = n * (a / n : ℕ) + (a % n : ℕ) := by exact_mod_cast (Nat.div_add_mod a n).symm
  have hlt : (a % n : ℕ) < n := Nat.mod_lt _ hn
  have hltR : ((a % n : ℕ) : ℝ) < n := by exact_mod_cast hlt
  have hq : 2 * (a : ℝ) / n = 2 * (a / n : ℕ) + 2 * ((a % n : ℕ) : ℝ) / n := by rw [hdm]; field_simp
  rw [hq]
  have h0 : (0 : ℝ) ≤ 2 * ((a % n : ℕ) : ℝ) / n := by positivity
  have h2 : 2 * ((a % n : ℕ) : ℝ) / n < 2 := by rw [div_lt_iff₀ hnR]; linarith
  split_ifs with hz
  · have : ((a % n : ℕ) : ℝ) = 0 := by exact_mod_cast hz
    rw [this]; simp
  · have hpos : (0 : ℝ) < 2 * ((a % n : ℕ) : ℝ) / n := by
      have : (0 : ℝ) < ((a % n : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
      positivity
    set t := 2 * ((a % n : ℕ) : ℝ) / n
    set Q := a / n
    -- both sides say c ≤ Q; neither side can be an equality
    have L : ∀ s : ℝ, 0 < s → s ≤ 2 → ((2 * c : ℝ) < 2 * (Q : ℝ) + s ↔ c ≤ Q) := by
      intro s hs hs2; constructor <;> intro h
      · by_contra hc; push_neg at hc
        have : (Q : ℝ) + 1 ≤ c := by exact_mod_cast hc
        linarith
      · have : (c : ℝ) ≤ Q := by exact_mod_cast h
        linarith
    have E : ∀ s : ℝ, 0 < s → s < 2 → (2 * c : ℝ) ≠ 2 * (Q : ℝ) + s := by
      intro s hs hs2 h
      rcases le_or_gt c Q with hc | hc
      · have : (c : ℝ) ≤ Q := by exact_mod_cast hc
        linarith
      · have : (Q : ℝ) + 1 ≤ c := by exact_mod_cast hc
        linarith
    refine ⟨?_, ?_⟩
    · rw [L 1 one_pos (by norm_num), L t hpos h2.le]
    · constructor <;> intro h
      · exact absurd h (E 1 one_pos (by norm_num))
      · exact absurd h (E t hpos h2)

end One.G
