import One.G.SoftProg
import One.G.Ops
import One.G.Moves

/-!
# softmax_row, the definition, for any meaning of exp

`SoftDefG Ex s n w`: w (bf16) is the softmax of the row s (fp32, n entries) as `softmax_row` in sameops.h gives it, with
`Ex d e` the meaning of "e is exp d rounded to fp32". `One.G.SM.SoftDef` (SoftDefExp.lean) is `SoftDefG One.F32.ExpDef`.
* a NaN anywhere: every weight is NaN (0x7fc0);
* m = s j, j the first place of the largest (argmax order, `Moves.rank`); m = +inf: every weight NaN; m = -inf: every weight 0;
* otherwise d_i = s_i*1 + m*(-1) rounded once to fp32, e_i with `Ex d_i e_i`, t = the exact sum of the e_i rounded once to
  fp64, w_i = e_i / t rounded once to fp64, then once to bf16.

(Exp.lean and Step32.lean both hold a theorem `One.F32.size_eq`, so no file imports both; the pieces of (a) and (b) import
Step32. So the theorems are stated for every `Ex`, and `SoftDef` is written where Exp.lean is imported.)
-/

set_option linter.all false

namespace One.G.SM
open One One.F32 Finset

/-- two inputs as a row -/
def pairS (a b : BitVec 32) : ℕ → BitVec 32 := fun k => if k = 0 then a else b

/-- 1.0 and -1.0 -/
def PM : ℕ → BitVec 32 := pairS 0x3f800000#32 0xbf800000#32

open Classical in
/-- **softmax_row, the definition, for the exp meaning `Ex`** -/
def SoftDefG (Ex : BitVec 32 → BitVec 32 → Prop) (s : ℕ → BitVec 32) (n : ℕ) (w : ℕ → BitVec 16) : Prop :=
  if ∃ i < n, F32.isNaN (s i) then ∀ i < n, w i = 0x7fc0#16
  else ∃ j, Moves.ArgmaxDef s n j ∧
    if F32.isInf (s j) then (∀ i < n, w i = if F32.neg (s j) then 0#16 else 0x7fc0#16)
    else ∃ d e : ℕ → BitVec 32, ∃ t : BitVec 64,
      (∀ i < n, Ops.Answer Ops.f32 (fun k : Fin 2 => pairS (s i) (s j) k) (fun k : Fin 2 => PM k) (d i)) ∧
      (∀ i < n, Ex (d i) (e i)) ∧
      F64.Rounded ((∑ k ∈ range n, F32.units (e k)) * 2 ^ 925) t ∧
      (∀ i < n, DivW (e i) t (w i))

end One.G.SM
