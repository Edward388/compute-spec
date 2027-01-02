import One.C

/-!
# silu (bf16) as a program of the small language (words of 64 bits, one bf16 input, one bf16 answer)

The steps of `One.G.SL.progNat` (SiluNat.lean), in words of 64 bits: fields of x; seventeen Horner steps for a lower and an
upper whole number of 2^54 e^-y; eight rounds of which the first s square both (m 2^-f); 1 + e^-|x| at 2^31; the two
quotients, each brought into [2^31, 2^32) and rounded to bf16; the answer is the common rounding, or the reserved NaN
0x7fc1 (the flag) when the two differ or a test fails. |x| < 2^-10 and |x| ≥ 128 are done directly. v1 is set to 0 first,
so the answer depends on x alone.
-/

set_option linter.all false

namespace One.G.SLP
open One

def v (i : ℕ) : Exp := .var i
def l (n : ℕ) : Exp := .lit n
def B (o : Op) (a b : Exp) : Exp := .bin o a b
def sq : List Stm → Stm
  | [] => .skip
  | [a] => a
  | a :: r => .seq a (sq r)

def pre : Stm := sq [
  .set 1 (l 0),
  .set 2 (B .and (v 0) (l 32767)),
  .set 3 (B .shr (v 0) (l 15)),
  .set 4 (B .shr (v 2) (l 7)),
  .set 5 (B .and (v 2) (l 127)),
  .set 6 (B .add (v 5) (l 128)),
  .set 7 (.sel (B .lt (v 4) (l 125)) (l 0) (B .sub (v 4) (l 125))),
  .set 8 (B .sub (B .add (l 134) (v 7)) (v 4)),
  .set 9 (l (2 ^ 54)),
  .set 10 (l (2 ^ 54))]

/-- one Horner step, i = 17 - k: (L, U) = (2^54 - (M U / 2^t / i + 1), 2^54 - M L / 2^t / i) -/
def horner : Stm := sq [
  .set 12 (B .sub (l 17) (v 11)),
  .set 13 (B .sub (l (2 ^ 54)) (B .add (B .div (B .shr (B .mul (v 6) (v 10)) (v 8)) (v 12)) (l 1))),
  .set 14 (B .sub (l (2 ^ 54)) (B .div (B .shr (B .mul (v 6) (v 9)) (v 8)) (v 12))),
  .set 9 (v 13),
  .set 10 (v 14)]

def mid : Stm := sq [
  .set 15 (B .and (B .lt (l (2 ^ 53)) (v 9)) (B .lt (B .add (v 10) (l 1)) (l (2 ^ 54 - 2 ^ 22)))),
  .set 16 (B .shr (B .sub (v 9) (l 1)) (l 22)),
  .set 17 (l 32),
  .set 18 (B .add (B .shr (B .add (v 10) (l 1)) (l 22)) (l 1)),
  .set 19 (l 32)]

/-- one round: when round < s, square both m 2^-f (down on the lower side, up on the upper side) -/
def square : Stm := sq [
  .set 21 (B .lt (v 20) (v 7)),
  .set 22 (B .mul (v 16) (v 16)),
  .set 23 (.sel (B .lt (v 22) (l (2 ^ 63))) (l 31) (l 32)),
  .set 16 (.sel (v 21) (B .shr (v 22) (v 23)) (v 16)),
  .set 17 (.sel (v 21) (B .sub (B .mul (l 2) (v 17)) (v 23)) (v 17)),
  .set 24 (B .mul (v 18) (v 18)),
  .set 25 (.sel (B .lt (v 24) (l (2 ^ 63))) (l 31) (l 32)),
  .set 18 (.sel (v 21) (B .add (B .shr (v 24) (v 25)) (l 1)) (v 18)),
  .set 19 (.sel (v 21) (B .sub (B .mul (l 2) (v 19)) (v 25)) (v 19))]

/-- one step to the left when m < 2^31 -/
def nm (m e : ℕ) : Stm := sq [
  .set 34 (B .lt (v m) (l (2 ^ 31))),
  .set m (.sel (v 34) (B .shl (v m) (l 1)) (v m)),
  .set e (.sel (v 34) (B .sub (v e) (l 1)) (v e))]

def quot : Stm := sq [
  .set 26 (B .add (l (2 ^ 31)) (B .shr (v 16) (B .sub (v 17) (l 31)))),
  .set 27 (B .add (B .add (l (2 ^ 31)) (B .shr (v 18) (B .sub (v 19) (l 31)))) (l 1)),
  .set 28 (.sel (v 3) (B .shl (B .mul (v 6) (v 16)) (l 23)) (B .shl (v 6) (l 55))),
  .set 29 (.sel (v 3) (B .shl (B .mul (v 6) (v 18)) (l 23)) (B .shl (v 6) (l 55))),
  .set 30 (B .div (v 28) (v 27)),
  .set 31 (B .add (B .div (v 29) (v 26)) (l 1)),
  .set 32 (.sel (v 3) (B .sub (B .add (v 4) (l 898)) (v 17)) (B .add (v 4) (l 866))),
  .set 33 (.sel (v 3) (B .sub (B .add (v 4) (l 898)) (v 19)) (B .add (v 4) (l 866))),
  nm 30 32, nm 30 32, nm 31 33, nm 31 33,
  .set 35 (B .and (B .and (B .and (B .lt (l (2 ^ 31 - 1)) (v 30)) (B .lt (v 30) (l (2 ^ 32))))
      (B .and (B .lt (l (2 ^ 31 - 1)) (v 31)) (B .lt (v 31) (l (2 ^ 32)))))
    (B .and (B .lt (l 725) (v 32)) (B .lt (l 725) (v 33))))]

/-- m 2^(eo - 1024), 2^31 ≤ m < 2^32, rounded to bf16, into `r` -/
def rnd (m eo d up r : ℕ) : Stm := sq [
  .set d (.sel (B .lt (v eo) (l 867)) (B .sub (l 891) (v eo)) (l 24)),
  .set 42 (B .and (v m) (B .sub (B .shl (l 1) (v d)) (l 1))),
  .set 43 (B .shl (l 1) (B .sub (v d) (l 1))),
  .set up (.sel (B .lt (v d) (l 33)) (B .or (B .lt (v 43) (v 42)) (B .and (B .eq (v 42) (v 43)) (B .and (B .shr (v m) (v d)) (l 1)))) (l 0)),
  .set r (B .add (B .add (B .mul (B .sub (B .add (v eo) (v d)) (l 891)) (l 128)) (B .shr (v m) (v d))) (v up)),
  .set r (.sel (B .lt (v r) (l 32641)) (v r) (l 32640))]

def tiny : Exp :=
  .sel (B .lt (l 1) (v 4)) (B .sub (v 2) (l 128)) (B .shr (B .sub (B .add (.sel (v 4) (B .add (v 5) (l 128)) (v 5)) (l 1)) (v 3)) (l 1))

def res : Exp :=
  .sel (B .eq (v 4) (l 255)) (.sel (v 5) (l 0x7fc0) (.sel (v 3) (l 0x8000) (l 0x7f80)))
    (.sel (B .lt (v 4) (l 117)) (B .add (B .shl (v 3) (l 15)) tiny)
      (.sel (B .lt (l 133) (v 4)) (.sel (v 3) (l 0x8000) (v 0))
        (.sel (B .and (v 15) (B .and (v 35) (B .eq (v 38) (v 41)))) (B .add (B .shl (v 3) (l 15)) (v 38)) (l 0x7fc1))))

def prog : Prog :=
  ⟨1, sq [pre, .loop 11 17 horner, mid, .loop 20 8 square, quot, rnd 30 32 36 37 38, rnd 31 33 39 40 41], .skip, res⟩

theorem prog_fits : prog.fits 64 = true := by decide +kernel

end One.G.SLP
