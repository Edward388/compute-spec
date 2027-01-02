import One.G.Round64Q
import One.G.Transfer

/-!
# fp64 division, rounded once, from whole numbers

`QuotR u n b`: b is the fp64 number nearest to u / n (u in units of 2^-1074), ties to even, too large gives infinity.
`quot_from_sticky`: rounding (in units of 2^-1135) the floor of |u| 2^60 / n with one sticky bit, with the sign of u,
gives such a b. The program for mean divides this way.
-/

set_option linter.all false
set_option maxRecDepth 100000
set_option exponentiation.threshold 3000

namespace One.F64

open One.G

/-- **The definition of one fp64 division rounded once.** -/
structure QuotR (u : ℤ) (n : ℕ) (b : BitVec 64) : Prop where
  sign : neg b = decide (u < 0)
  large : 2 ^ 2098 - 2 ^ 2044 ≤ |(u : ℝ) / n| → isInf b
  finite : |(u : ℝ) / n| < 2 ^ 2098 - 2 ^ 2044 → Finite b
  nearest : |(u : ℝ) / n| < 2 ^ 2098 - 2 ^ 2044 → ∀ s, Finite s → |(units b : ℝ) - u / n| ≤ |(units s : ℝ) - u / n|
  tie : |(u : ℝ) / n| < 2 ^ 2098 - 2 ^ 2044 → ∀ s, Finite s → units s ≠ units b →
    |(units b : ℝ) - u / n| = |(units s : ℝ) - u / n| → b.toNat % 2 = 0

/-- the floor with one sticky bit, signed, in units of 2^-1135 -/
def stickyN (u : ℤ) (n : ℕ) : ℕ := 2 * (u.natAbs * 2 ^ 60 / n) + if u.natAbs * 2 ^ 60 % n = 0 then 0 else 1
def stickyZ (u : ℤ) (n : ℕ) : ℤ := (if u < 0 then -1 else 1) * (stickyN u n : ℤ)

theorem same_side_ge (a b M : ℝ) (h1 : a ≤ M ↔ b ≤ M) (h2 : a = M ↔ b = M) : (M ≤ a ↔ M ≤ b) := by
  constructor
  · intro h; by_contra hc; push_neg at hc
    have ha : a ≤ M := h1.2 hc.le
    have := h2.1 (le_antisymm ha h); linarith
  · intro h; by_contra hc; push_neg at hc
    have hb : b ≤ M := h1.1 hc.le
    have := h2.2 (le_antisymm hb h); linarith

theorem stickyN_pos (u : ℤ) (n : ℕ) (hn : 0 < n) (hu : u ≠ 0) : 0 < stickyN u n := by
  unfold stickyN
  have hA : 0 < u.natAbs * 2 ^ 60 := Nat.mul_pos (Int.natAbs_pos.2 hu) (by positivity)
  split_ifs with h
  · have : 0 < u.natAbs * 2 ^ 60 / n := Nat.div_pos (Nat.le_of_dvd hA (Nat.dvd_of_mod_eq_zero h)) hn
    omega
  · omega

theorem quot_from_sticky (u : ℤ) (n : ℕ) (hn : 0 < n) (b : BitVec 64) (h : Q61.Rounded (stickyZ u n) b) : QuotR u n b := by
  set A := u.natAbs * 2 ^ 60 with hA
  set σ : ℝ := if u < 0 then -1 else 1 with hσd
  have hσ : σ = 1 ∨ σ = -1 := by rw [hσd]; split <;> simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- z and v as reals
  have hz : ((stickyZ u n : ℤ) : ℝ) = σ * (2 * (A / n : ℕ) + (if A % n = 0 then 0 else 1)) := by
    unfold stickyZ stickyN; rw [Int.cast_mul, Int.cast_natCast, hσd, ← hA]
    congr 1
    · split <;> simp
    · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; split <;> simp
  have hN : ((u.natAbs : ℕ) : ℝ) = |(u : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hv : σ * (2 * (A : ℝ) / n) = (u : ℝ) * 2 ^ 61 / n := by
    rw [hσd, hA, Nat.cast_mul, hN, Nat.cast_pow, Nat.cast_ofNat]
    split_ifs with hu
    · have : (u : ℝ) < 0 := by exact_mod_cast hu
      rw [abs_of_neg this]; ring
    · push_neg at hu
      have : (0 : ℝ) ≤ u := by exact_mod_cast hu
      rw [abs_of_nonneg this]; ring
  have hP : (0 : ℝ) < 2 ^ 61 := by positivity
  -- |x|/n scaled: |v| = |u/n| 2^61
  have habs : |(u : ℝ) * 2 ^ 61 / n| = |(u : ℝ) / n| * 2 ^ 61 := by
    rw [show (u : ℝ) * 2 ^ 61 / n = (u : ℝ) / n * 2 ^ 61 by ring, abs_mul, abs_of_pos hP]
  -- the threshold 2^2159 - 2^2105 = 2c
  have eT : (2 : ℝ) ^ 2159 - 2 ^ 2105 = (2 ^ 2098 - 2 ^ 2044) * 2 ^ 61 := by ring
  have hthr : ∀ w : ℝ, (2 ^ 2159 - 2 ^ 2105 ≤ |w| ↔ 2 ^ 2098 - 2 ^ 2044 ≤ |w| / 2 ^ 61) := fun w => by
    rw [le_div_iff₀ hP, eT]
  have hthr' : ∀ w : ℝ, (|w| < 2 ^ 2159 - 2 ^ 2105 ↔ |w| / 2 ^ 61 < 2 ^ 2098 - 2 ^ 2044) := fun w => by
    rw [div_lt_iff₀ hP, eT]
  -- |z| and |v| on the same side of the threshold
  have hsame : (2 ^ 2159 - 2 ^ 2105 ≤ |((stickyZ u n : ℤ) : ℝ)| ↔ 2 ^ 2159 - 2 ^ 2105 ≤ |(u : ℝ) * 2 ^ 61 / n|) := by
    obtain ⟨S1, S2⟩ := same_side_int A n hn (2 ^ 2158 - 2 ^ 2104)
    have e1 : |((stickyZ u n : ℤ) : ℝ)| = 2 * (A / n : ℕ) + (if A % n = 0 then 0 else 1) := by
      rw [hz, abs_mul]; rcases hσ with h | h <;> rw [h] <;> simp <;> (first | positivity | (split <;> positivity))
    have e2 : |(u : ℝ) * 2 ^ 61 / n| = 2 * (A : ℝ) / n := by
      rw [← hv, abs_mul]; rcases hσ with h | h <;> rw [h] <;> simp <;> (first | positivity | (split <;> positivity))
    rw [e1, e2]
    have e3 : (2 : ℝ) ^ 2159 - 2 ^ 2105 = 2 * (((2 ^ 2158 - 2 ^ 2104 : ℤ)) : ℝ) := by push_cast; ring
    rw [e3]; exact same_side_ge _ _ _ S1 S2
  have hsame' : (|((stickyZ u n : ℤ) : ℝ)| < 2 ^ 2159 - 2 ^ 2105 ↔ |(u : ℝ) * 2 ^ 61 / n| < 2 ^ 2159 - 2 ^ 2105) := by
    rw [← not_le, ← not_le]; exact not_congr hsame
  have hzR : ∀ k : ℤ, (|(k : ℝ)| < 2 ^ 2159 - 2 ^ 2105 ↔ |k| < 2 ^ 2159 - 2 ^ 2105) := fun k => by
    rw [← Int.cast_abs]; constructor <;> intro h
    · exact_mod_cast h
    · exact_mod_cast h
  have hzR' : ∀ k : ℤ, (2 ^ 2159 - 2 ^ 2105 ≤ |(k : ℝ)| ↔ 2 ^ 2159 - 2 ^ 2105 ≤ |k|) := fun k => by
    rw [← not_lt, ← not_lt, hzR]
  -- the grid points' sums are multiples of 4
  have h4 : ∀ a c : BitVec 64, (4 : ℤ) ∣ units a * 2 ^ 61 + units c * 2 ^ 61 :=
    fun a c => ⟨(units a + units c) * 2 ^ 59, by ring⟩
  obtain ⟨hzσ, hvσ⟩ : ((stickyZ u n : ℤ) : ℝ) = σ * (2 * (A / n : ℕ) + (if A % n = 0 then 0 else 1)) ∧
      σ * (2 * (A : ℝ) / n) = (u : ℝ) * 2 ^ 61 / n := ⟨hz, hv⟩
  have small : |(u : ℝ) / n| < 2 ^ 2098 - 2 ^ 2044 → |stickyZ u n| < 2 ^ 2159 - 2 ^ 2105 := fun hs => by
    rw [← hzR, hsame', hthr', habs, mul_div_assoc, div_self hP.ne', mul_one]; exact hs
  have scale : ∀ g : ℤ, |((g * 2 ^ 61 : ℤ) : ℝ) - (u : ℝ) * 2 ^ 61 / n| = |(g : ℝ) - u / n| * 2 ^ 61 := fun g => by
    rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, show (g : ℝ) * 2 ^ 61 - (u : ℝ) * 2 ^ 61 / n = ((g : ℝ) - u / n) * 2 ^ 61 by ring, abs_mul, abs_of_pos hP]
  have zint : ∀ g1 g2 : ℤ, |g1 - stickyZ u n| ≤ |g2 - stickyZ u n| ↔
      |(g1 : ℝ) - ((stickyZ u n : ℤ) : ℝ)| ≤ |(g2 : ℝ) - ((stickyZ u n : ℤ) : ℝ)| := fun g1 g2 => by
    rw [← Int.cast_sub, ← Int.cast_sub, ← Int.cast_abs, ← Int.cast_abs, Int.cast_le]
  have zeq : ∀ g1 g2 : ℤ, |g1 - stickyZ u n| = |g2 - stickyZ u n| ↔
      |(g1 : ℝ) - ((stickyZ u n : ℤ) : ℝ)| = |(g2 : ℝ) - ((stickyZ u n : ℤ) : ℝ)| := fun g1 g2 => by
    rw [← Int.cast_sub, ← Int.cast_sub, ← Int.cast_abs, ← Int.cast_abs, Int.cast_inj]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h.sign]; congr 1; apply propext
    unfold stickyZ
    by_cases hu : u < 0
    · rw [if_pos hu]; have := stickyN_pos u n hn (by omega); constructor <;> intro _ <;> [exact hu; omega]
    · rw [if_neg hu]; constructor <;> intro hh <;> [omega; exact absurd hh hu]
  · intro hl; apply h.large; rw [← hzR', hsame, hthr, habs, mul_div_assoc, div_self hP.ne', mul_one]; exact hl
  · intro hs; exact h.finite (small hs)
  · intro hs s hsf
    have k := (zint _ _).1 (h.nearest (small hs) s hsf)
    have tr := (transfer A n hn σ hσ (units b * 2 ^ 61) (units s * 2 ^ 61) (h4 b s)).1
    rw [← hzσ, hvσ] at tr
    have k2 := tr.1 (by exact_mod_cast k)
    rw [scale, scale] at k2
    exact le_of_mul_le_mul_right k2 hP
  · intro hs s hsf hne he
    apply h.tie (small hs) s hsf hne
    have tr := (transfer A n hn σ hσ (units b * 2 ^ 61) (units s * 2 ^ 61) (h4 b s)).2
    rw [← hzσ, hvσ] at tr
    rw [zeq]
    have : |((units b * 2 ^ 61 : ℤ) : ℝ) - (u : ℝ) * 2 ^ 61 / n| = |((units s * 2 ^ 61 : ℤ) : ℝ) - (u : ℝ) * 2 ^ 61 / n| := by
      rw [scale, scale, he]
    exact_mod_cast tr.2 this

end One.F64
