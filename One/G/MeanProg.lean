import One.G.Whole32
import One.G.QuotRound
import One.G.Round32D

/-!
# The mean of n fp32 numbers: the definition and the program

**Definition** (`One.F32.MeanDef`), as `mean_row` of the record library (compute-spec/pytorch/sameops.h):
* no numbers (n = 0), a NaN among them, or both +infinity and -infinity among them: the one NaN 0x7fc00000
  (`mean_row` gives 0/0 or a NaN there, and `cm_nan` makes every NaN this one);
* else +infinity among them: +infinity; -infinity among them: -infinity;
* else: the exact sum S of the numbers, rounded once to fp64 (a); a divided by n, rounded once to fp64 (b);
  b rounded once to fp32 (r). An exact sum of 0 gives +0 (so does `mean_row`); a negative mean too small for fp32 gives -0.

**Program** (`One.G.MN.prog`), words of 64 bits: the body of the fp32 whole sum with the second operand set to 1.0 and a
count of the numbers; at the end the three highest digits of the exact sum (not two as in the whole sum), a window of 64
bits with a sticky bit, the fp64 bits of a; a divided by n in two steps of whole-number division (10 and 32 more bits),
a window of 64 bits of the quotient with a sticky bit, the fp64 bits of b; b cut to fp32, subnormal numbers included.
-/

set_option linter.all false

namespace One.F32

open Classical in
/-- **The definition of the mean.** `x 0, .., x (K-1)` are the numbers; `r` the answer. -/
def MeanDef (x : ℕ → BitVec 32) (K : ℕ) (r : BitVec 32) : Prop :=
  if K = 0 ∨ (∃ k < K, isNaN (x k)) ∨ ((∃ k < K, isInf (x k) ∧ neg (x k) = false) ∧ (∃ k < K, isInf (x k) ∧ neg (x k) = true)) then
    r = 0x7fc00000
  else if ∃ k < K, isInf (x k) ∧ neg (x k) = false then r = 0x7f800000
  else if ∃ k < K, isInf (x k) ∧ neg (x k) = true then r = 0xff800000
  else ∃ a b, F64.Rounded ((∑ k ∈ Finset.range K, units (x k)) * 2 ^ 925) a ∧ F64.QuotR (F64.units a) K b ∧ D.Rounded (F64.units b) r

end One.F32

namespace One.G.MN
open One

def v (i : ℕ) : Exp := .var i
def l (n : ℕ) : Exp := .lit n
def B (o : Op) (a b : Exp) : Exp := .bin o a b
def sq : List Stm → Stm
  | [] => .skip
  | [a] => a
  | a :: r => .seq a (sq r)

/-- 19 boxes of 32 bits, as the fp32 whole sum -/
abbrev z : Sizes := W32.onC

/-- one number: y := 1.0, the step of the whole sum, the count -/
def body : Stm := sq [.set 1 (l 0x3f800000), W32.body z, .set 36 (B .add (v 36) (l 1))]

/-- keep the three highest digits: hi 18, lo 19, lo2 33; st 20 anything below them; at 21; pr 22, pr2 34 the two previous digits; bl 23 anything below pr2 -/
def keep3 : Stm := sq [
  .set 18 (.sel (v 17) (v 17) (v 18)),
  .set 19 (.sel (v 17) (v 22) (v 19)),
  .set 33 (.sel (v 17) (v 34) (v 33)),
  .set 20 (.sel (v 17) (v 23) (v 20)),
  .set 21 (.sel (v 17) (v 13) (v 21)),
  .set 23 (B .or (v 23) (v 34)),
  .set 34 (v 22),
  .set 22 (v 17)]

/-- the sign of the sum (first walk), its digits and the three highest (second walk) -/
def walk : Stm := sq [.set 14 (l 0), .set 15 (l 0), .loop 13 z.N (Whole.digit z), .set 15 (v 14), .set 14 (l 0),
  .loop 13 z.N (.seq (Whole.digit z) keep3)]

/-- up by one: bit p-1 of V, and bit p or anything below or the sticky word s -/
def up (V : Exp) (p : Exp) (s : Exp) : Exp :=
  B .and (B .and (B .shr V (B .sub p (l 1))) (l 1))
    (B .or (B .or (B .and (B .shr V p) (l 1)) (B .lt (l 0) (B .and V (B .sub (B .shl (l 1) (B .sub p (l 1))) (l 1))))) (B .lt (l 0) s))

/-- a: the exact sum rounded to fp64 (its bits without the sign, in 37) -/
def stageA : Stm := sq [
  .set 24 (v 18), .set 25 (l 0), Whole.highest 5,
  .set 35 (B .or (B .or (B .shl (v 18) (B .sub (l 63) (v 25))) (B .shl (v 19) (B .sub (l 31) (v 25)))) (B .shr (v 33) (B .add (v 25) (l 1)))),
  .set 20 (B .or (v 20) (B .and (v 33) (B .sub (B .shl (l 1) (B .add (v 25) (l 1))) (l 1)))),
  .set 37 (B .add (B .add (B .shl (B .add (B .add (v 25) (B .mul (v 21) (l 32))) (l 724)) (l 52)) (B .shr (v 35) (l 11))) (up (v 35) (l 11) (v 20)))]

/-- b: a divided by n, rounded to fp64 (its bits without the sign, in 46) -/
def stageB : Stm := sq [
  .set 38 (B .or (B .and (v 37) (l (2 ^ 52 - 1))) (l (2 ^ 52))),
  .set 39 (B .sub (B .shr (v 37) (l 52)) (l 1)),
  .set 40 (B .div (B .shl (v 38) (l 10)) (v 36)),
  .set 41 (B .mod (B .shl (v 38) (l 10)) (v 36)),
  .set 42 (B .div (B .shl (v 41) (l 32)) (v 36)),
  .set 43 (B .mod (B .shl (v 41) (l 32)) (v 36)),
  .set 24 (v 40), .set 25 (l 0), Whole.highest 6,
  .set 44 (B .or (B .shl (v 40) (B .sub (l 63) (v 25))) (B .shr (v 42) (B .sub (v 25) (l 31)))),
  .set 45 (B .or (B .and (v 42) (B .sub (B .shl (l 1) (B .sub (v 25) (l 31))) (l 1))) (v 43)),
  .set 46 (B .add (B .add (B .shl (B .sub (B .add (B .sub (v 25) (l 31)) (v 39)) (l 31)) (l 52)) (B .shr (v 44) (l 11))) (up (v 44) (l 11) (v 45)))]

/-- r: b rounded to fp32 (its bits without the sign, in 50) -/
def stageC : Stm := sq [
  .set 47 (B .or (B .and (v 46) (l (2 ^ 52 - 1))) (l (2 ^ 52))),
  .set 48 (B .sub (B .shr (v 46) (l 52)) (l 1)),
  .set 49 (.sel (B .lt (v 48) (l 896)) (B .sub (l 925) (v 48)) (l 29)),
  .set 50 (B .add (B .add (B .shl (B .sub (B .add (v 49) (v 48)) (l 925)) (l 23)) (B .shr (v 47) (v 49))) (up (v 47) (v 49) (l 0))),
  .set 50 (.sel (B .lt (v 50) (l 2139095040)) (v 50) (l 2139095040))]

/-- the answer: the special cases, +0 for a sum of 0, else r with the sign of the sum -/
def last : Stm :=
  .set 30 (.sel (B .eq (v 36) (l 0)) (l 0x7fc00000)
    (.sel (B .or (v 10) (B .and (v 11) (v 12))) (l 0x7fc00000)
    (.sel (v 11) (l 0x7f800000) (.sel (v 12) (l 0xff800000)
    (.sel (v 18) (B .or (v 50) (B .and (v 15) (l (2 ^ 31)))) (l 0))))))

def fin : Stm := sq [walk, stageA, stageB, stageC, last]

/-- **the program** -/
def prog : Prog := ⟨z.N, body, fin, v 30⟩

end One.G.MN
