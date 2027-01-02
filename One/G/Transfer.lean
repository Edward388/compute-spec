import One.G.Quot

/-!
# Nearest and ties move from the sticky floor to the exact quotient

Which of two grid points `g1 < g2` is nearer to `z` is decided by comparing `2z` with `g1 + g2`. When every such sum is an
even whole number `2c` (grid points are multiples of 2), the floor with one sticky bit and the exact quotient compare the
same way with it (`sticky_same_side`), so they have the same nearest points and the same ties.
-/

namespace One.G

theorem near_iff (g1 g2 z : ℝ) (h : g1 < g2) :
    (|g1 - z| ≤ |g2 - z| ↔ 2 * z ≤ g1 + g2) ∧ (|g1 - z| = |g2 - z| ↔ g1 = g2 ∨ 2 * z = g1 + g2) := by
  constructor
  · rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
    have e : (g2 - z) ^ 2 - (g1 - z) ^ 2 = (g2 - g1) * (g1 + g2 - 2 * z) := by ring
    have hp : 0 < g2 - g1 := by linarith
    constructor <;> intro h'
    · by_contra hc; push_neg at hc; nlinarith
    · nlinarith
  · constructor
    · intro h'
      have := congrArg (· ^ 2) h'; simp only [sq_abs] at this
      have : (g2 - g1) * (g1 + g2 - 2 * z) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h1 | h1
      · left; linarith
      · right; linarith
    · rintro (h' | h')
      · rw [h']
      · rw [show g2 - z = -(g1 - z) by linarith, abs_neg]

/-- With A = a whole number, n > 0, z = 2 ⌊A/n⌋ + [n ∤ A] and v = 2A/n: for every whole number c (of either sign),
z and v lie on the same side of 2c, and equal 2c together. -/
theorem same_side_int (A n : ℕ) (hn : 0 < n) (c : ℤ) :
    let z : ℝ := 2 * (A / n : ℕ) + (if A % n = 0 then 0 else 1)
    let v : ℝ := 2 * (A : ℝ) / n
    ((z ≤ 2 * c ↔ v ≤ 2 * c) ∧ (z = 2 * c ↔ v = 2 * c)) := by
  intro z v
  have hz0 : (0 : ℝ) ≤ z := by positivity
  have hv0 : (0 : ℝ) ≤ v := by positivity
  rcases lt_or_ge c 0 with hc | hc
  · have h1 : (c : ℝ) < 0 := by exact_mod_cast hc
    have h2 : (2 * c : ℝ) < 0 := by linarith
    refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
  · obtain ⟨c', rfl⟩ := Int.eq_ofNat_of_zero_le hc
    obtain ⟨h1, h2⟩ := sticky_same_side A n c' hn
    have e : ((c' : ℤ) : ℝ) = (c' : ℝ) := by push_cast; rfl
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [← not_lt, ← not_lt]; exact not_congr h1
    · constructor <;> intro h
      · exact (h2.1 h.symm).symm
      · exact (h2.2 h.symm).symm

/-- **Transfer.** For grid points g1, g2 whose sum is a multiple of 4, the sticky floor z and the exact v = 2A/n, both
taken with the same sign σ, agree on which point is nearer and on ties. -/
theorem transfer (A n : ℕ) (hn : 0 < n) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (g1 g2 : ℤ) (h4 : (4 : ℤ) ∣ g1 + g2) :
    let z : ℝ := σ * (2 * (A / n : ℕ) + (if A % n = 0 then 0 else 1))
    let v : ℝ := σ * (2 * (A : ℝ) / n)
    (|(g1 : ℝ) - z| ≤ |(g2 : ℝ) - z| ↔ |(g1 : ℝ) - v| ≤ |(g2 : ℝ) - v|) ∧
    (|(g1 : ℝ) - z| = |(g2 : ℝ) - z| ↔ |(g1 : ℝ) - v| = |(g2 : ℝ) - v|) := by
  intro z v
  -- reduce σ = -1 to σ = 1 by negating the points
  have red : ∀ (h1 h2 : ℤ), (4 : ℤ) ∣ h1 + h2 →
      let z0 : ℝ := 2 * (A / n : ℕ) + (if A % n = 0 then 0 else 1)
      let v0 : ℝ := 2 * (A : ℝ) / n
      (|(h1 : ℝ) - z0| ≤ |(h2 : ℝ) - z0| ↔ |(h1 : ℝ) - v0| ≤ |(h2 : ℝ) - v0|) ∧
      (|(h1 : ℝ) - z0| = |(h2 : ℝ) - z0| ↔ |(h1 : ℝ) - v0| = |(h2 : ℝ) - v0|) := by
    intro h1 h2 hd z0 v0
    obtain ⟨c, hc⟩ := hd
    set M : ℝ := 2 * (c : ℝ) with hM
    have hs : ((h1 : ℝ) + h2) = 2 * M := by
      have : ((h1 + h2 : ℤ) : ℝ) = ((4 * c : ℤ) : ℝ) := by rw [hc]
      push_cast at this; rw [hM]; linarith
    obtain ⟨S1, S2⟩ := same_side_int A n hn c
    rw [← hM] at S1 S2
    rcases lt_trichotomy (h1 : ℝ) h2 with hl | hl | hl
    · obtain ⟨a1, a2⟩ := near_iff _ _ z0 hl
      obtain ⟨b1, b2⟩ := near_iff _ _ v0 hl
      rw [a1, b1, a2, b2, hs]
      constructor
      · constructor <;> intro h
        · have : z0 ≤ M := by linarith
          have := S1.1 this; linarith
        · have : v0 ≤ M := by linarith
          have := S1.2 this; linarith
      · constructor <;> rintro (h | h) <;> [exact Or.inl h; skip; exact Or.inl h; skip]
        · right; have : z0 = M := by linarith
          have := S2.1 this; linarith
        · right; have : v0 = M := by linarith
          have := S2.2 this; linarith
    · rw [hl]; simp
    · obtain ⟨a1, a2⟩ := near_iff _ _ z0 hl
      obtain ⟨b1, b2⟩ := near_iff _ _ v0 hl
      have hs' : ((h2 : ℝ) + h1) = 2 * M := by linarith
      constructor
      · -- |h1 - x| ≤ |h2 - x| ↔ not (|h2 - x| < |h1 - x|) ; |h2-x| ≤ |h1-x| ↔ 2x ≤ h2+h1
        have k1 : |(h1 : ℝ) - z0| ≤ |(h2 : ℝ) - z0| ↔ (2 * z0 ≥ h2 + h1) := by
          constructor
          · intro h; by_contra hc2; push_neg at hc2
            have := a1.2 hc2.le
            have : |(h2 : ℝ) - z0| = |(h1 : ℝ) - z0| := le_antisymm this h
            rcases a2.1 this with e | e <;> linarith
          · intro h; rcases eq_or_lt_of_le h with e | e
            · exact le_of_eq ((a2.2 (Or.inr e.symm)).symm)
            · by_contra hc2; push_neg at hc2; have := a1.1 hc2.le; linarith
        have k2 : |(h1 : ℝ) - v0| ≤ |(h2 : ℝ) - v0| ↔ (2 * v0 ≥ h2 + h1) := by
          constructor
          · intro h; by_contra hc2; push_neg at hc2
            have := b1.2 hc2.le
            have : |(h2 : ℝ) - v0| = |(h1 : ℝ) - v0| := le_antisymm this h
            rcases b2.1 this with e | e <;> linarith
          · intro h; rcases eq_or_lt_of_le h with e | e
            · exact le_of_eq ((b2.2 (Or.inr e.symm)).symm)
            · by_contra hc2; push_neg at hc2; have := b1.1 hc2.le; linarith
        rw [k1, k2, hs']
        constructor <;> intro h
        · by_contra hc2; push_neg at hc2
          have hv : v0 < M := by linarith
          have hz : z0 ≤ M := S1.2 hv.le
          have : z0 = M := by linarith
          have := S2.1 this; linarith
        · by_contra hc2; push_neg at hc2
          have hz : z0 < M := by linarith
          rcases eq_or_lt_of_le h with e | e
          · have : v0 = M := by linarith
            have := S2.2 this; linarith
          · have : v0 ≤ M := S1.1 hz.le
            linarith
      · rw [eq_comm (a := |(h1 : ℝ) - z0|), eq_comm (a := |(h1 : ℝ) - v0|), a2, b2, hs']
        constructor <;> rintro (h | h) <;> [exact Or.inl h; skip; exact Or.inl h; skip]
        · right; have : z0 = M := by linarith
          have := S2.1 this; linarith
        · right; have : v0 = M := by linarith
          have := S2.2 this; linarith
  rcases hσ with rfl | rfl
  · simpa [z, v] using red g1 g2 h4
  · have hd : (4 : ℤ) ∣ -g1 + -g2 := by rw [← neg_add]; exact (Int.dvd_neg).2 h4
    obtain ⟨r1, r2⟩ := red (-g1) (-g2) hd
    have e1 : ∀ (g : ℤ) (w : ℝ), |(g : ℝ) - (-1) * w| = |((-g : ℤ) : ℝ) - w| := fun g w => by
      push_cast; rw [← abs_neg]; ring_nf
    simp only [z, v, e1]; exact ⟨r1, r2⟩

end One.G
