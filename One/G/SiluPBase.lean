import One.G.SiluProg
import One.G.SiluNat

/-! # The check that the program computes the plan on a run of inputs -/

set_option linter.all false

namespace One.G.SLP
open One One.G

/-- the program's answer for x equals the plan's, for x = lo .. lo + n - 1 (y = x) -/
def chkP (lo n : ℕ) : Bool := (List.range n).all fun i =>
  (prog.answerW 64 16 (fun _ => BitVec.ofNat 16 (lo + i)) (fun _ => BitVec.ofNat 16 (lo + i)) 1).toNat == SL.progNat (lo + i)

theorem chkP_spec {lo n : ℕ} (h : chkP lo n = true) : ∀ i < n,
    (prog.answerW 64 16 (fun _ => BitVec.ofNat 16 (lo + i)) (fun _ => BitVec.ofNat 16 (lo + i)) 1).toNat = SL.progNat (lo + i) := by
  intro i hi; unfold chkP at h; rw [List.all_eq_true] at h; simpa using h i (List.mem_range.2 hi)

end One.G.SLP
