import Mathlib

/-!
# Nearest on a grid of whole numbers, from the nearest whole number

If `n` is a whole number nearest to `u`, and `u ≥ 2^P`, then `n 2^d` is at least as near to `u 2^d` as every
number `g` that is a multiple of `2^d` or smaller than `2^P 2^d` in size. The numbers of a floating-point format,
counted in units of its smallest number, are such numbers (`dvd_of_large` for each format).
-/

namespace One.G

theorem nearest_grid (P d : ℕ) (u : ℝ) (n : ℤ) (hu : 2 ^ P ≤ u) (hn : ∀ j : ℤ, |(n : ℝ) - u| ≤ |(j : ℝ) - u|)
    (g : ℤ) (hg : (2 ^ d : ℤ) ∣ g ∨ |g| < 2 ^ P * 2 ^ d) : |(n : ℝ) * 2 ^ d - u * 2 ^ d| ≤ |(g : ℝ) - u * 2 ^ d| := by
  have hD : (0 : ℝ) < 2 ^ d := by positivity
  rw [show (n : ℝ) * 2 ^ d - u * 2 ^ d = ((n : ℝ) - u) * 2 ^ d by ring, abs_mul, abs_of_pos hD]
  rcases hg with ⟨j, hj⟩ | hsm
  · have : (g : ℝ) - u * 2 ^ d = ((j : ℝ) - u) * 2 ^ d := by rw [hj]; push_cast; ring
    rw [this, abs_mul, abs_of_pos hD]; exact mul_le_mul_of_nonneg_right (hn j) hD.le
  · have hP := hn (2 ^ P)
    have a1 : |(((2 : ℤ) ^ P : ℤ) : ℝ) - u| = u - 2 ^ P := by push_cast; rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [a1] at hP
    have hs : (g : ℝ) < 2 ^ P * 2 ^ d := by
      have : ((|g| : ℤ) : ℝ) < ((2 ^ P * 2 ^ d : ℤ) : ℝ) := by exact_mod_cast hsm
      push_cast at this; exact lt_of_le_of_lt (le_abs_self _) this
    have a3 : |(g : ℝ) - u * 2 ^ d| ≥ u * 2 ^ d - g := by rw [abs_sub_comm]; exact le_abs_self _
    calc |(n : ℝ) - u| * 2 ^ d ≤ (u - 2 ^ P) * 2 ^ d := mul_le_mul_of_nonneg_right hP hD.le
      _ ≤ u * 2 ^ d - g := by nlinarith
      _ ≤ _ := a3

/-- a whole number nearest to u, from ⌊u⌋ and the side of ⌊u⌋ + 1/2; on the half, either neighbour -/
theorem nearest_of_floor {u : ℝ} {q : ℤ} (h0 : (q : ℝ) ≤ u) (h1 : u < q + 1) (up : ℤ)
    (hup : (up = 1 ∧ (q : ℝ) + 1 / 2 ≤ u) ∨ (up = 0 ∧ u ≤ (q : ℝ) + 1 / 2)) :
    ∀ j : ℤ, |((q + up : ℤ) : ℝ) - u| ≤ |(j : ℝ) - u| := by
  intro j
  rcases le_or_gt j q with hj | hj
  · have : (j : ℝ) ≤ q := by exact_mod_cast hj
    rw [abs_sub_comm (j : ℝ), abs_of_nonneg (by linarith : (0:ℝ) ≤ u - j)]
    rcases hup with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
  · have : (q : ℝ) + 1 ≤ j := by exact_mod_cast hj
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ j - u)]
    rcases hup with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

end One.G
