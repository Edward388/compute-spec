import One.G.SiluPK
import One.G.SiluEnd
import One.CText

/-!
# The silu program meets the definition (`silu_right`), and so do the letters of `silu16.c` (`letters_silu`)

`SiluEnd.lean`: the plan `progNat` meets `SiluDef` for every input (enclosures proved, the 65,536 checks by the kernel).
`SiluPK.lean`: the program's answer is the plan's for every input (65,536 checks by the kernel). Here: the answer does not
depend on y (the program sets v1 to 0 first), so the two meet for every x and y.
-/

set_option linter.all false

namespace One.G.SLP
open One One.G

theorem setV_setV (s : State 64) (i : ℕ) (a b : BitVec 64) : (s.setV i a).setV i b = s.setV i b := by
  cases s; simp [State.setV, Function.update_idem]

theorem pre_y (N : ℕ) (s : State 64) (a b : BitVec 64) : pre.run N (s.setV 1 a) = pre.run N (s.setV 1 b) := by
  obtain ⟨R, hR⟩ : ∃ R, pre = .seq (.set 1 (l 0)) R := ⟨_, rfl⟩
  rw [hR]; simp only [Stm.run, l, Exp.run, setV_setV]

theorem answer_y (x y : ℕ → BitVec 16) :
    prog.answerW 64 16 x y 1 = prog.answerW 64 16 (fun _ => x 0) (fun _ => x 0) 1 := by
  obtain ⟨Q, hQ⟩ : ∃ Q, prog.body = .seq pre Q := ⟨_, rfl⟩
  simp only [Prog.answerW, Prog.stepsW, times_succ, times_zero, Prog.stepW, hQ, Stm.run]
  rw [pre_y _ _ ((y 0).setWidth 64) ((x 0).setWidth 64)]

/-- **The program's answer meets the definition of silu, for every x (and any y).** -/
theorem silu_right (x y : ℕ → BitVec 16) : SL.SiluDef (x 0) (prog.answerW 64 16 x y 1) := by
  rw [answer_y]
  have h := prog_plan (x 0).toNat (x 0).isLt
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  have hl : SL.progNat (x 0).toNat < 2 ^ 16 := h ▸ BitVec.isLt _
  have e : prog.answerW 64 16 (fun _ => x 0) (fun _ => x 0) 1 = BitVec.ofNat 16 (SL.progNat (x 0).toNat) := by
    apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  rw [e]; exact SL.progNat_right (x 0)

end One.G.SLP

namespace One.C
open One.G

/-- **The letters of `silu16.c` mean `SiluDef`.** -/
theorem letters_silu (x y : ℕ → BitVec 16) :
    ∃ f r, readBackT .u16 .u16 (lettersT .u16 .u16 (ofProg 64 SLP.prog)) = some f ∧ f.answerW 64 16 16 x y 1 = some r ∧
      SL.SiluDef (x 0) r :=
  ⟨_, _, readBack_lettersT _ _ _, ofProg_rightW _ SLP.prog_fits 16 16 x y 1 (by norm_num), SLP.silu_right x y⟩

end One.C
