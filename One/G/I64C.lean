import One.CText
import One.G.I64

/-!
# From the letters to the definition, for int64 to fp32

`i64to32.c` holds `pre ++ lettersT .u32 .u32 (ofProg 64 One.G.IT.prog)`. Read back by the grammar of `CText`, it is a function
whose answer, called with x = the low 32 bits and y = the high 32 bits of one int64 and n = 1, meets `I64Def`.
-/

set_option linter.all false

namespace One.C
open One.G.IT

/-- **The letters of `i64to32.c` mean `I64Def`.** -/
theorem letters_i64 (x y : ℕ → BitVec 32) :
    ∃ f r, readBackT .u32 .u32 (lettersT .u32 .u32 (ofProg 64 One.G.IT.prog)) = some f ∧ f.answerW 64 32 32 x y 1 = some r ∧
      I64Def (x 0) (y 0) r :=
  ⟨_, _, readBack_lettersT _ _ _, ofProg_rightW _ One.G.IT.prog_fits 32 32 x y 1 (by norm_num), i64_right x y⟩

end One.C
