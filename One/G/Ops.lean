import One.G.Round32
import One.G.RoundB

/-!
# The definition: the sum of K products of fp32 numbers, rounded once

One page. The inputs are the 32 stored bits of fp32 numbers (a bf16 number is widened exactly by 16 zero bits at the end).
The answer is the exact sum of the products, rounded once, half to even, to fp32 or to bf16.
An exact zero is -0 when there is at least one product and every product is a zero of negative sign (as IEEE does:
K = 1 is IEEE multiplication, x·1 + y·1 is IEEE addition, x·1 is the conversion); otherwise +0.
A NaN answer is the one quiet NaN 0x7fc00000 (bf16: 0x7fc0).
-/

set_option linter.all false

namespace One.Ops

/-- every product is a zero of negative sign, and there is at least one -/
def negZeros {K : ℕ} (x y : Fin K → BitVec 32) : Prop :=
  0 < K ∧ ∀ k, ¬ F32.special (x k) (y k) ∧ (F32.size (x k) = 0 ∨ F32.size (y k) = 0) ∧ F32.neg (x k) ≠ F32.neg (y k)

/-- An output format: its rounding of a whole number of units 2^-298, and its special answers. -/
structure Out (n : ℕ) where
  Rounded : ℤ → BitVec n → Prop
  negZero : BitVec n
  nan : BitVec n
  inf : BitVec n
  minf : BitVec n

def f32 : Out 32 := ⟨F32.Rounded, 0x80000000#32, 0x7fc00000#32, 0x7f800000#32, 0xff800000#32⟩
def b16 : Out 16 := ⟨B16.Rounded, 0x8000#16, 0x7fc0#16, 0x7f80#16, 0xff80#16⟩

/-- **The definition.** `r` is the answer in format `o` for the rows `x` and `y`. -/
structure Answer {n K : ℕ} (o : Out n) (x y : Fin K → BitVec 32) (r : BitVec n) : Prop where
  /-- all operands finite: the exact sum, rounded once -/
  number : (∀ k, ¬ F32.special (x k) (y k)) → ¬ negZeros x y → o.Rounded (F32.total x y) r
  /-- every product a zero of negative sign: -0 -/
  zero : negZeros x y → r = o.negZero
  /-- a NaN, infinity times zero, or infinities of both signs: NaN -/
  nan : ((∃ k, F32.prodNaN (x k) (y k)) ∨
      ((∃ k, F32.special (x k) (y k) ∧ F32.neg (x k) = F32.neg (y k)) ∧ ∃ k, F32.special (x k) (y k) ∧ F32.neg (x k) ≠ F32.neg (y k))) → r = o.nan
  /-- otherwise the infinity that occurs -/
  plus : (∀ k, ¬ F32.prodNaN (x k) (y k)) → (∃ k, F32.special (x k) (y k)) → (∀ k, F32.special (x k) (y k) → F32.neg (x k) = F32.neg (y k)) → r = o.inf
  minus : (∀ k, ¬ F32.prodNaN (x k) (y k)) → (∃ k, F32.special (x k) (y k)) → (∀ k, F32.special (x k) (y k) → F32.neg (x k) ≠ F32.neg (y k)) → r = o.minf

/-! ## There is exactly one answer -/

theorem answer_exists_unique {n K : ℕ} (o : Out n) (hR : ∀ z, ∃! r, o.Rounded z r) (x y : Fin K → BitVec 32) : ∃! r, Answer o x y r := by
  classical
  by_cases h1 : ∀ k, ¬ F32.special (x k) (y k)
  · have nn : ¬ ∃ k, F32.prodNaN (x k) (y k) := by
      rintro ⟨k, hk⟩
      have := h1 k; simp only [F32.special, F32.Finite, not_or, not_not] at this
      rcases hk with h | h | ⟨h, _⟩ | ⟨h, _⟩ <;> have := h.1 <;> omega
    have ns : ¬ ∃ k, F32.special (x k) (y k) := by push_neg; exact h1
    have nb : ¬ ((∃ k, F32.prodNaN (x k) (y k)) ∨ ((∃ k, F32.special (x k) (y k) ∧ F32.neg (x k) = F32.neg (y k)) ∧ ∃ k, F32.special (x k) (y k) ∧ F32.neg (x k) ≠ F32.neg (y k))) := by
      rintro (h | ⟨⟨k, hk, _⟩, _⟩)
      · exact nn h
      · exact h1 k hk
    by_cases hz : negZeros x y
    · exact ⟨o.negZero, ⟨fun _ h => absurd hz h, fun _ => rfl, fun h => absurd h nb, fun _ h => absurd h ns, fun _ h => absurd h ns⟩, fun r' h' => h'.zero hz⟩
    · obtain ⟨r, hr, hu⟩ := hR (F32.total x y)
      exact ⟨r, ⟨fun _ _ => hr, fun h => absurd h hz, fun h => absurd h nb, fun _ h => absurd h ns, fun _ h => absurd h ns⟩, fun r' h' => hu r' (h'.number h1 hz)⟩
  · have hs : ∃ k, F32.special (x k) (y k) := by push_neg at h1; exact h1
    have hz : ¬ negZeros x y := fun h => by obtain ⟨k, hk⟩ := hs; exact (h.2 k).1 hk
    by_cases h2 : (∃ k, F32.prodNaN (x k) (y k)) ∨ ((∃ k, F32.special (x k) (y k) ∧ F32.neg (x k) = F32.neg (y k)) ∧ ∃ k, F32.special (x k) (y k) ∧ F32.neg (x k) ≠ F32.neg (y k))
    · refine ⟨o.nan, ⟨fun h => absurd h h1, fun h => absurd h hz, fun _ => rfl, fun n _ a => ?_, fun n _ a => ?_⟩, fun r' h' => h'.nan h2⟩ <;> exfalso <;>
        rcases h2 with ⟨k, hk⟩ | ⟨⟨k, hk, e⟩, ⟨l, hl, f⟩⟩
      · exact n k hk
      · exact f (a l hl)
      · exact n k hk
      · exact a k hk e
    · have hnn : ∀ k, ¬ F32.prodNaN (x k) (y k) := fun k hk => h2 (Or.inl ⟨k, hk⟩)
      by_cases h3 : ∃ k, F32.special (x k) (y k) ∧ F32.neg (x k) = F32.neg (y k)
      · have h4 : ∀ k, F32.special (x k) (y k) → F32.neg (x k) = F32.neg (y k) := fun k hk => by_contra fun hc => h2 (Or.inr ⟨h3, k, hk, hc⟩)
        refine ⟨o.inf, ⟨fun h => absurd h h1, fun h => absurd h hz, fun h => absurd h h2, fun _ _ _ => rfl, fun _ _ a => ?_⟩, fun r' h' => h'.plus hnn hs h4⟩
        obtain ⟨k, hk, e⟩ := h3; exact absurd e (a k hk)
      · have h4 : ∀ k, F32.special (x k) (y k) → F32.neg (x k) ≠ F32.neg (y k) := fun k hk e => h3 ⟨k, hk, e⟩
        refine ⟨o.minf, ⟨fun h => absurd h h1, fun h => absurd h hz, fun h => absurd h h2, fun _ _ a => ?_, fun _ _ _ => rfl⟩, fun r' h' => h'.minus hnn hs h4⟩
        obtain ⟨k, hk⟩ := hs; exact absurd (a k hk) (h4 k hk)

/-- **Rounded to fp32: every pair of rows has exactly one answer.** -/
theorem f32_exists_unique {K : ℕ} (x y : Fin K → BitVec 32) : ∃! r, Ops.Answer f32 x y r := answer_exists_unique f32 F32.rounded_exists_unique x y
/-- **Rounded to bf16: every pair of rows has exactly one answer.** -/
theorem b16_exists_unique {K : ℕ} (x y : Fin K → BitVec 32) : ∃! r, Ops.Answer b16 x y r := answer_exists_unique b16 B16.rounded_exists_unique x y

end One.Ops
