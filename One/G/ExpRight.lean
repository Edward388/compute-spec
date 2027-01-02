import One.CText
import One.G.ExpProg
import One.G.Exp

/-!
# exp: from the letters of exp32.c to the program, and from `alg` to the definition

Proved here: the letters of `generate_g/exp32.c` read back to the C tree of `One.G.EX.prog`, and that tree computes what the
program computes (`letters_exp`). Proved in Exp.lean: every answer of `One.F32.alg` other than 0x7fc00001 is `ExpDef`.
NOT proved: that the program computes `alg` (`ProgIsAlg`). `letters_exp_right` takes it as a hypothesis, so that the one
missing step stands in the statement. It was tested: the printed C against `alg` run in Lean, and against CORE-MATH.
-/

set_option linter.all false

namespace One.C

def theExp : CFun := ofProg 64 One.G.EX.prog

/-- **The letters of exp32.c mean the program.** -/
theorem letters_exp (x y : ℕ → BitVec 32) :
    ∃ f, readBackT .u32 .u32 (lettersT .u32 .u32 theExp) = some f ∧ f.answerW 64 32 32 x y 1 = some (One.G.EX.prog.answerW 64 32 x y 1) :=
  ⟨theExp, readBack_lettersT _ _ _, ofProg_rightW _ One.G.EX.prog_fits 32 32 x y 1 (by norm_num)⟩

/-- the step that is tested, not proved -/
def ProgIsAlg : Prop := ∀ x y : ℕ → BitVec 32, One.G.EX.prog.answerW 64 32 x y 1 = BitVec.ofNat 32 (One.F32.alg (x 0))

theorem alg_lt (x : BitVec 32) : One.F32.alg x < 2 ^ 32 := by
  have := One.F32.rz_le
  have h := this (One.F32.zOf (One.F32.fin x).1)
  unfold One.F32.alg One.F32.Rf; split_ifs <;> norm_num <;> omega

/-- **If the program computes `alg`, the letters of exp32.c give exp rounded once to fp32 whenever they do not give 0x7fc00001.** -/
theorem letters_exp_right (hP : ProgIsAlg) (x y : ℕ → BitVec 32) :
    ∃ f r, readBackT .u32 .u32 (lettersT .u32 .u32 theExp) = some f ∧ f.answerW 64 32 32 x y 1 = some r ∧
      (r ≠ 0x7fc00001#32 → One.F32.ExpDef (x 0) r) := by
  obtain ⟨f, h1, h2⟩ := letters_exp x y
  refine ⟨f, _, h1, h2, fun hr => ?_⟩
  rw [hP x y] at hr ⊢
  apply One.F32.alg_right
  intro h; apply hr; rw [h]; rfl

end One.C
