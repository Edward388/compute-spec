import One.CText
import One.G.RsqrtRight

/-!
# From the letters of `rsqrt32.c` to the right answer

The file holds `pre ++ lettersT .u32 .u32 (theCR)`. Whoever reads the letters by the grammar of `CText` gets a function;
called with one input (n = 1) it returns `Rsqrt (x 0)`: 1/√x rounded once to fp32, with the special values of the definition.
-/

set_option linter.all false

namespace One.C

/-- the rsqrt plan in C, with words of 64 bits -/
def theCR : CFun := ofProg 64 One.G.RS.prog

/-- **The letters of `rsqrt32.c` mean the right answer.** -/
theorem letters_right_rsqrt (x y : ℕ → BitVec 32) :
    ∃ f r, readBackT .u32 .u32 (lettersT .u32 .u32 theCR) = some f ∧ f.answerW 64 32 32 x y 1 = some r ∧
      F32.Rsqrt (x 0) r :=
  ⟨theCR, _, readBack_lettersT _ _ _, ofProg_rightW _ One.G.RS.prog_fits 32 32 x y 1 (by norm_num), One.G.RS.rsqrt_prog_right x y⟩

end One.C

#print axioms One.G.RS.rsqrt_prog_right
#print axioms One.C.letters_right_rsqrt
#print axioms One.F32.rsqrt_norm
