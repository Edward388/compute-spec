import One.G.SoftDefG
import One.G.Exp

/-! `SoftDef`: softmax_row with exp rounded once to fp32 (`One.F32.ExpDef`). -/

namespace One.G.SM

/-- **softmax_row, the definition** -/
def SoftDef (s : ℕ → BitVec 32) (n : ℕ) (w : ℕ → BitVec 16) : Prop := SoftDefG One.F32.ExpDef s n w

end One.G.SM
