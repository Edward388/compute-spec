import One.CText
import One.WholeRight

/-!
# From the letters to the right answer

The file that is written holds `pre ++ letters theC`. Whoever reads these letters by the grammar of `CText` gets a function, and that function has a
meaning for all inputs up to 2^20 products and returns the right answer: the exact sum of the products, rounded once.
-/

set_option linter.all false

namespace One.C

/-- the plan "whole sum" in C, with words of 64 bits -/
def theC : CFun := ofProg 64 (wholeSum onC)

theorem theC_fits : (wholeSum onC).fits 64 = true := by decide +kernel

/-- **The letters mean the right answer.** -/
theorem letters_right (x y : ℕ → BitVec 16) (K : ℕ) (hK : K ≤ 2 ^ 20) :
    ∃ f r, readBack (letters theC) = some f ∧ f.answer 64 x y K = some r ∧ Answer (fun k : Fin K => x k) (fun k : Fin K => y k) r := by
  refine ⟨theC, _, readBack_letters theC, ofProg_right (wholeSum onC) theC_fits x y K (by omega), ?_⟩
  exact wholeSum_onC x y K hK

end One.C
