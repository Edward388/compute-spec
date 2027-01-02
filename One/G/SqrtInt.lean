import Mathlib

/-!
# 1/sqrt from whole numbers

For a whole number `A = N / m` the integer square root `q = ⌊√(N / m)⌋` and one comparison of whole numbers tell
whether √(N/m) lies below or above q + 1/2; it never lies on it. This is all the program for rsqrt needs of analysis.
-/

namespace One.G

open Real

/-- the floor of the square root of a fraction is the integer square root of its floor -/
theorem sqrt_div_floor (N m : ℕ) (hm : 0 < m) :
    (Nat.sqrt (N / m) : ℝ) ≤ √((N : ℝ) / m) ∧ √((N : ℝ) / m) < Nat.sqrt (N / m) + 1 := by
  set q := Nat.sqrt (N / m)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : q * q ≤ N / m := Nat.sqrt_le (N / m)
  have h2 : N / m < (q + 1) * (q + 1) := Nat.lt_succ_sqrt (N / m)
  have f1 : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / m := by
    rw [le_div_iff₀ hmR]; exact_mod_cast Nat.div_mul_le_self N m
  have f2 : (N : ℝ) / m < ((N / m : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hmR]
    have := Nat.lt_div_mul_add (a := N) hm
    have e : ((N / m : ℕ) : ℝ) * m + m = (((N / m * m + m) : ℕ) : ℝ) := by push_cast; ring
    calc (N : ℝ) < ((N / m * m + m : ℕ) : ℝ) := by exact_mod_cast this
      _ = _ := by rw [← e]; ring
  constructor
  · rw [show (q : ℝ) = √((q : ℝ) * q) by rw [Real.sqrt_mul_self (by positivity)]]
    apply Real.sqrt_le_sqrt
    calc (q : ℝ) * q = ((q * q : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((N / m : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ _ := f1
  · rw [show ((q : ℝ) + 1) = √(((q : ℝ) + 1) * (q + 1)) by rw [Real.sqrt_mul_self (by positivity)]]
    apply Real.sqrt_lt_sqrt (by positivity)
    have h3 : ((N / m : ℕ) : ℝ) + 1 ≤ ((q : ℝ) + 1) * (q + 1) := by
      have : N / m + 1 ≤ (q + 1) * (q + 1) := h2
      exact_mod_cast this
    linarith

/-- above or below q + 1/2, by one comparison of whole numbers -/
theorem half_test (N m q : ℕ) (hm : 0 < m) :
    ((q : ℝ) + 1 / 2 < √((N : ℝ) / m) ↔ (2 * q + 1) * (2 * q + 1) * m < 4 * N) ∧
    (√((N : ℝ) / m) < (q : ℝ) + 1 / 2 ↔ 4 * N < (2 * q + 1) * (2 * q + 1) * m) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hp : (0 : ℝ) ≤ (q : ℝ) + 1 / 2 := by positivity
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a < √b ↔ a * a < b) := fun a b ha hb => by
    rw [Real.lt_sqrt ha, sq]
  have e : ((q : ℝ) + 1 / 2) * ((q : ℝ) + 1 / 2) = ((2 * q + 1) * (2 * q + 1) : ℕ) / 4 := by push_cast; ring
  constructor
  · rw [key _ _ hp (by positivity), e, div_lt_div_iff₀ (by norm_num) hmR]
    constructor <;> intro h
    · have : (((2 * q + 1) * (2 * q + 1) : ℕ) : ℝ) * m < (N : ℝ) * 4 := h
      exact_mod_cast (by push_cast at this ⊢; linarith : (((2 * q + 1) * (2 * q + 1) * m : ℕ) : ℝ) < ((4 * N : ℕ) : ℝ))
    · have : (((2 * q + 1) * (2 * q + 1) * m : ℕ) : ℝ) < ((4 * N : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this ⊢; linarith
  · rw [Real.sqrt_lt' (by positivity : (0:ℝ) < (q : ℝ) + 1 / 2), sq, e, div_lt_div_iff₀ hmR (by norm_num)]
    constructor <;> intro h
    · have : (N : ℝ) * 4 < (((2 * q + 1) * (2 * q + 1) : ℕ) : ℝ) * m := h
      exact_mod_cast (by push_cast at this ⊢; linarith : (((4 * N : ℕ)) : ℝ) < (((2 * q + 1) * (2 * q + 1) * m : ℕ) : ℝ))
    · have : (((4 * N : ℕ)) : ℝ) < (((2 * q + 1) * (2 * q + 1) * m : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this ⊢; linarith

/-- never exactly halfway: an odd square times m is not 4 * 2^T, unless m is a power of two and the square is 1 -/
theorem not_half (T m q : ℕ) (hq : 1 ≤ q) : (2 * q + 1) * (2 * q + 1) * m ≠ 4 * 2 ^ T := by
  intro h
  have hodd : ¬ 2 ∣ (2 * q + 1) * (2 * q + 1) := by
    rw [Nat.Prime.dvd_mul Nat.prime_two]; omega
  have hdvd : (2 * q + 1) * (2 * q + 1) ∣ 2 ^ (T + 2) := ⟨m, by rw [pow_add]; linarith⟩
  rcases (Nat.dvd_prime_pow Nat.prime_two).1 hdvd with ⟨k, -, hk⟩
  rcases k with _ | k
  · simp at hk; nlinarith
  · exact hodd ⟨2 ^ k, by rw [hk, pow_succ]; ring⟩

end One.G
