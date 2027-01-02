import One.CText
import One.G.TrigProg
import One.G.TrigRight

/-!
# sin and cos: from the letters of sin32.c and cos32.c to the program, and from `alg` to the definitions

Proved here: the letters of `generate_g/sin32.c` (`cos32.c`) read back to the C tree of `One.G.TRP.prog 0` (`prog 1`), and
that tree computes what the program computes (`letters_sin`, `letters_cos`). Proved in TrigRight.lean: every answer of
`One.G.TR.alg` other than 0x7fc00001 is `SinDef` (`CosDef`).
NOT proved: that the program computes `alg` (`ProgIsAlgSin`, `ProgIsAlgCos`). `letters_sin_right` and `letters_cos_right`
take it as a hypothesis, so that the one missing step stands in the statement. It was tested: the printed C against a hand
C copy of `alg` (checked against `alg` run in Lean), and against CORE-MATH on all 2^32 inputs.
-/

set_option linter.all false

namespace One.C

def theSin : CFun := ofProg 64 (One.G.TRP.prog 0)
def theCos : CFun := ofProg 64 (One.G.TRP.prog 1)

/-- **The letters of sin32.c mean the program.** -/
theorem letters_sin (x y : ℕ → BitVec 32) :
    ∃ f, readBackT .u32 .u32 (lettersT .u32 .u32 theSin) = some f ∧
      f.answerW 64 32 32 x y 1 = some ((One.G.TRP.prog 0).answerW 64 32 x y 1) :=
  ⟨theSin, readBack_lettersT _ _ _, ofProg_rightW _ One.G.TRP.prog_fits0 32 32 x y 1 (by norm_num)⟩

/-- **The letters of cos32.c mean the program.** -/
theorem letters_cos (x y : ℕ → BitVec 32) :
    ∃ f, readBackT .u32 .u32 (lettersT .u32 .u32 theCos) = some f ∧
      f.answerW 64 32 32 x y 1 = some ((One.G.TRP.prog 1).answerW 64 32 x y 1) :=
  ⟨theCos, readBack_lettersT _ _ _, ofProg_rightW _ One.G.TRP.prog_fits1 32 32 x y 1 (by norm_num)⟩

/-- the steps that are tested, not proved -/
def ProgIsAlgSin : Prop := ∀ x y : ℕ → BitVec 32, (One.G.TRP.prog 0).answerW 64 32 x y 1 = BitVec.ofNat 32 (One.G.TR.alg 0 (x 0))
def ProgIsAlgCos : Prop := ∀ x y : ℕ → BitVec 32, (One.G.TRP.prog 1).answerW 64 32 x y 1 = BitVec.ofNat 32 (One.G.TR.alg 1 (x 0))

/-- **If the program computes `alg`, the letters of sin32.c give sin rounded once to fp32 whenever they do not give 0x7fc00001.** -/
theorem letters_sin_right (hP : ProgIsAlgSin) (x y : ℕ → BitVec 32) :
    ∃ f r, readBackT .u32 .u32 (lettersT .u32 .u32 theSin) = some f ∧ f.answerW 64 32 32 x y 1 = some r ∧
      (r ≠ 0x7fc00001#32 → One.G.TR.SinDef (x 0) r) := by
  obtain ⟨f, h1, h2⟩ := letters_sin x y
  refine ⟨f, _, h1, h2, fun hr => ?_⟩
  rw [hP x y] at hr ⊢
  apply One.G.TR.alg_right_sin
  intro h; apply hr; rw [h]; rfl

/-- **If the program computes `alg`, the letters of cos32.c give cos rounded once to fp32 whenever they do not give 0x7fc00001.** -/
theorem letters_cos_right (hP : ProgIsAlgCos) (x y : ℕ → BitVec 32) :
    ∃ f r, readBackT .u32 .u32 (lettersT .u32 .u32 theCos) = some f ∧ f.answerW 64 32 32 x y 1 = some r ∧
      (r ≠ 0x7fc00001#32 → One.G.TR.CosDef (x 0) r) := by
  obtain ⟨f, h1, h2⟩ := letters_cos x y
  refine ⟨f, _, h1, h2, fun hr => ?_⟩
  rw [hP x y] at hr ⊢
  apply One.G.TR.alg_right_cos
  intro h; apply hr; rw [h]; rfl

end One.C
