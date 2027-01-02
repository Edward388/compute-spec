import One.C

/-!
# exp as a program of the small language (words of 64 bits, one fp32 input, one 32-bit answer)

The steps of `One.F32.alg` (One/G/Exp.lean), in words of 64 bits:
fields of x; y = ±M 2^-t; seventeen Horner steps for a lower and an upper whole number at 2^62 (the product M P / 2^t from
two pieces of P, 31 bits each); m 2^(e - 2^17) for both, brought into [2^60, 2^62); eight rounds, of which the first s
square both numbers (m² / 2^61 from two pieces of m); then each is rounded at its place (`rz`). The answer is the common
rounding, or the reserved NaN 0x7fc00001 (flag 1) when the two differ or an exponent could be cut.
-/

set_option linter.all false

namespace One.G.EX
open One

def v (i : ℕ) : Exp := .var i
def l (n : ℕ) : Exp := .lit n
def B (o : Op) (a b : Exp) : Exp := .bin o a b
def sq : List Stm → Stm
  | [] => .skip
  | [a] => a
  | a :: r => .seq a (sq r)

/-- a - b, or 0 when b > a -/
def tsub (a b : Exp) : Exp := .sel (B .lt a b) (l 0) (B .sub a b)
/-- ⌊M P / 2^t⌋ for M < 2^24, P < 2^63, t ≥ 25: P = a 2^31 + b -/
def mulq (M P t : Exp) : Exp :=
  B .shr (B .add (B .shl (B .mul M (B .shr P (l 31))) (l 6)) (B .shr (B .mul M (B .and P (l (2 ^ 31 - 1)))) (l 25))) (B .sub t (l 25))
/-- ⌊m² / 2^61⌋ for m < 2^62 + 2: m = hi 2^31 + lo -/
def sqfl (hi lo : Exp) : Exp :=
  B .add (B .mul (l 2) (B .mul hi hi)) (B .shr (B .add (B .mul (l 2) (B .mul hi lo)) (B .shr (B .mul lo lo) (l 31))) (l 30))

def F : ℕ := 2 ^ 62
def Bs : ℕ := 2 ^ 17

def pre : Stm := sq [
  .set 2 (B .and (B .shr (v 0) (l 23)) (l 255)),
  .set 3 (B .and (v 0) (l 8388607)),
  .set 4 (B .shr (v 0) (l 31)),
  .set 5 (.sel (v 2) (B .add (v 3) (l 8388608)) (v 3)),
  .set 6 (.sel (v 2) (v 2) (l 1)),
  .set 7 (tsub (v 6) (l 125)),
  .set 8 (B .sub (B .add (l 150) (v 7)) (v 6)),
  .set 9 (l F),
  .set 10 (l F)]

/-- one Horner step, i = 17 - k -/
def horner : Stm := sq [
  .set 12 (B .sub (l 17) (v 11)),
  .set 13 (B .div (mulq (v 5) (v 9) (v 8)) (v 12)),
  .set 14 (B .div (mulq (v 5) (v 10) (v 8)) (v 12)),
  .set 15 (.sel (v 4) (tsub (l F) (B .add (v 14) (l 1))) (B .add (l F) (v 13))),
  .set 10 (.sel (v 4) (tsub (l F) (v 13)) (B .add (B .add (l F) (v 14)) (l 1))),
  .set 9 (v 15)]

/-- bring m 2^(e - 2^17) into [2^60, 2^62) when `act` ≠ 0: down twice (upwards on the upper side), then up to 62 times -/
def down (m e act : ℕ) (upper : Bool) : Stm := sq [
  .set 44 (B .and (v act) (B .lt (l (2 ^ 62 - 1)) (v m))),
  .set e (.sel (v 44) (B .add (v e) (l 1)) (v e)),
  .set m (.sel (v 44) (B .shr (if upper then B .add (v m) (l 1) else v m) (l 1)) (v m))]

def norm (m e act j : ℕ) (upper : Bool) : Stm := sq [
  down m e act upper, down m e act upper,
  .loop j 62 (sq [
    .set 44 (B .and (v act) (B .and (B .lt (v m) (l (2 ^ 60))) (B .lt (l 0) (v e)))),
    .set m (.sel (v 44) (B .shl (v m) (l 1)) (v m)),
    .set e (.sel (v 44) (B .sub (v e) (l 1)) (v e))])]

/-- one squaring of m 2^(e - 2^17), when `act` ≠ 0 -/
def square (m e act j : ℕ) (upper : Bool) : Stm := sq [
  .set 24 (B .shr (v m) (l 31)),
  .set 25 (B .and (v m) (l (2 ^ 31 - 1))),
  .set m (.sel (v act) (if upper then B .add (sqfl (v 24) (v 25)) (l 1) else sqfl (v 24) (v 25)) (v m)),
  .set e (.sel (v act) (tsub (B .add (B .mul (l 2) (v e)) (l 61)) (l Bs)) (v e)),
  norm m e act j upper]

def squares : Stm := sq [
  .set 23 (B .lt (v 20) (v 7)),
  .set 22 (B .or (v 22) (B .and (v 23) (B .or (B .lt (B .add (B .mul (l 2) (v 17)) (l 61)) (l Bs))
    (B .lt (B .add (B .mul (l 2) (v 19)) (l 61)) (l Bs))))),
  square 16 17 23 21 false,
  square 18 19 23 21 true]

/-- m 2^(e - 2^17) with 2^60 ≤ m < 2^62 rounded (`rz` of m 2^c, c = e + 298 - 2^17); into `res` -/
def round (m e c p k q r up res : ℕ) : Stm := sq [
  .set c (B .sub (B .add (v e) (l 298)) (l Bs)),
  .set 46 (B .add (.sel (B .lt (v m) (l (2 ^ 61))) (l 60) (l 61)) (v c)),
  .set p (.sel (B .lt (v 46) (l 172)) (l 149) (B .sub (v 46) (l 23))),
  .set k (B .sub (v p) (v c)),
  .set q (B .shr (v m) (v k)),
  .set r (B .and (v m) (B .sub (B .shl (l 1) (v k)) (l 1))),
  .set 47 (B .shl (l 1) (B .sub (v k) (l 1))),
  .set up (.sel (B .lt (v k) (l 65)) (B .or (B .lt (v 47) (v r)) (B .and (B .eq (v r) (v 47)) (B .and (v q) (l 1)))) (l 0)),
  .set 48 (B .add (B .add (B .mul (B .sub (v p) (l 149)) (l 8388608)) (v q)) (v up)),
  .set res (.sel (B .lt (v 48) (l 2139095041)) (v 48) (l 2139095040))]

def post : Stm := sq [
  .set 16 (tsub (v 9) (l 1)),
  .set 17 (l (Bs - 62)),
  .set 18 (B .add (v 10) (l 1)),
  .set 19 (l (Bs - 62)),
  .set 23 (l 1),
  norm 16 17 23 21 false,
  norm 18 19 23 21 true,
  .set 22 (l 0)]

def finish : Stm := sq [
  .set 43 (B .or (v 22) (B .or (B .lt (B .add (v 17) (l 298)) (l Bs)) (B .lt (B .add (v 19) (l 298)) (l Bs)))),
  .set 43 (B .or (v 43) (B .or (B .or (B .lt (v 16) (l (2 ^ 60))) (B .lt (l (2 ^ 62 - 1)) (v 16)))
    (B .or (B .lt (v 18) (l (2 ^ 60))) (B .lt (l (2 ^ 62 - 1)) (v 18))))),
  round 16 17 26 29 30 31 32 33 34,
  round 18 19 35 37 38 39 40 41 42]

def res : Exp :=
  .sel (B .eq (v 2) (l 255)) (.sel (v 3) (l 2143289344) (.sel (v 4) (l 0) (l 2139095040)))
    (.sel (B .lt (v 2) (l 134))
      (.sel (v 43) (l 2143289345) (.sel (B .eq (v 34) (v 42)) (v 34) (l 2143289345)))
      (.sel (v 4) (l 0) (l 2139095040)))

def prog : Prog := ⟨1, sq [pre, .loop 11 17 horner, post, .loop 20 8 squares, finish], .skip, res⟩

theorem prog_fits : prog.fits 64 = true := by decide +kernel

end One.G.EX
