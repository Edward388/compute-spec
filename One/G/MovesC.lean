import One.CText
import One.G.Moves

/-!
# From the letters to the definitions, for the moves

`neg16.c` holds `pre ++ lettersT .u16 .u16 (ofProg 64 negP)`, `b16to32.c` `pre ++ lettersT .u16 .u32 (ofProg 64 widenP)`,
`argmax32.c` `pre ++ lettersT .u32 .u32 (ofProg 64 argmaxP)`. Read back by the grammar of `CText`, each is a function whose answer
meets `NegDef` (called with n = 1), `WidenDef` (n = 1) and `ArgmaxDef` (1 ≤ n < 2^32; y may be any array of n numbers).
-/

set_option linter.all false

namespace One.C
open One.G.Moves

theorem negP_fits : negP.fits 64 = true := by decide +kernel
theorem widenP_fits : widenP.fits 64 = true := by decide +kernel
theorem argmaxP_fits : argmaxP.fits 64 = true := by decide +kernel

/-- **The letters of `neg16.c` mean `NegDef`.** -/
theorem letters_neg (x y : ℕ → BitVec 16) :
    ∃ f r, readBackT .u16 .u16 (lettersT .u16 .u16 (ofProg 64 negP)) = some f ∧ f.answerW 64 16 16 x y 1 = some r ∧ NegDef (x 0) r :=
  ⟨_, _, readBack_lettersT _ _ _, ofProg_rightW _ negP_fits 16 16 x y 1 (by norm_num), neg_right x y⟩

/-- **The letters of `b16to32.c` mean `WidenDef`.** -/
theorem letters_widen (x y : ℕ → BitVec 16) :
    ∃ f r, readBackT .u16 .u32 (lettersT .u16 .u32 (ofProg 64 widenP)) = some f ∧ f.answerW 64 16 32 x y 1 = some r ∧ WidenDef (x 0) r :=
  ⟨_, _, readBack_lettersT _ _ _, ofProg_rightW _ widenP_fits 16 32 x y 1 (by norm_num), widen_right x y⟩

/-- **The letters of `argmax32.c` mean `ArgmaxDef`.** -/
theorem letters_argmax (x y : ℕ → BitVec 32) (K : ℕ) (h0 : 0 < K) (hK : K < 2 ^ 32) :
    ∃ f r, readBackT .u32 .u32 (lettersT .u32 .u32 (ofProg 64 argmaxP)) = some f ∧ f.answerW 64 32 32 x y K = some r ∧
      ArgmaxDef x K r.toNat :=
  ⟨_, _, readBack_lettersT _ _ _, ofProg_rightW _ argmaxP_fits 32 32 x y K (by omega), argmax_right x y K h0 hK⟩

end One.C
