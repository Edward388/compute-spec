import One.C
import One.G.RsqrtMath

/-!
# rsqrt as a program of the small language (words of 64 bits, one fp32 input, one fp32 answer)

v0 = x; e, f, s; m, k; S = m 2^(k mod 2), j = k div 2, t = 0; twelve rounds: while S < 2^23, S := 4 S, t := t + 1;
N = 2^71 / S and R = 2^71 % S from 2^39 / S; q = isqrt N by twenty-five rounds (bits 24 .. 0); up by one comparison
below 2^64 (`up_by_rest`); n = q + up; the bits (d + 1) 2^23 + (n - 2^23) with d = 188 + t - j (`enc_ok`).
-/

set_option linter.all false

namespace One.G.RS
open One

def v (i : ℕ) : Exp := .var i
def l (n : ℕ) : Exp := .lit n
def B (o : Op) (a b : Exp) : Exp := .bin o a b
def sq : List Stm → Stm
  | [] => .skip
  | [a] => a
  | a :: r => .seq a (sq r)

def pre1 : Stm := sq [
  .set 2 (B .and (B .shr (v 0) (l 23)) (l 255)),
  .set 3 (B .and (v 0) (l 8388607)),
  .set 4 (B .shr (v 0) (l 31)),
  .set 5 (.sel (v 2) (B .add (v 3) (l 8388608)) (v 3)),
  .set 6 (.sel (v 2) (B .sub (v 2) (l 1)) (l 0)),
  .set 7 (B .shl (v 5) (B .and (v 6) (l 1))),
  .set 8 (B .shr (v 6) (l 1)),
  .set 9 (l 0)]

def body1 : Stm := sq [
  .set 10 (B .lt (v 7) (l 8388608)),
  .set 7 (.sel (v 10) (B .shl (v 7) (l 2)) (v 7)),
  .set 9 (.sel (v 10) (B .add (v 9) (l 1)) (v 9))]

def mid : Stm := sq [
  .set 11 (B .div (l (2 ^ 39)) (v 7)),
  .set 12 (B .mod (l (2 ^ 39)) (v 7)),
  .set 13 (B .add (B .shl (v 11) (l 32)) (B .div (B .shl (v 12) (l 32)) (v 7))),
  .set 14 (B .mod (B .shl (v 12) (l 32)) (v 7)),
  .set 16 (l 0)]

def body2 : Stm := sq [
  .set 15 (B .add (v 16) (B .shl (l 1) (B .sub (l 24) (v 21)))),
  .set 16 (.sel (B .lt (B .mul (v 15) (v 15)) (B .add (v 13) (l 1))) (v 15) (v 16))]

def post : Stm := sq [
  .set 17 (B .add (B .mul (v 16) (v 16)) (v 16)),
  .set 18 (.sel (B .lt (v 17) (v 13)) (l 1)
    (B .lt (B .mul (B .add (B .mul (l 4) (B .sub (v 17) (v 13))) (l 1)) (v 7)) (B .mul (l 4) (v 14)))),
  .set 19 (B .add (v 16) (v 18)),
  .set 22 (B .sub (B .add (l 188) (v 9)) (v 8)),
  .set 23 (B .add (B .shl (B .add (v 22) (l 1)) (l 23)) (B .sub (v 19) (l 8388608)))]

def res : Exp :=
  .sel (B .eq (v 2) (l 255)) (.sel (B .eq (v 3) (l 0)) (.sel (v 4) (l 2143289344) (l 0)) (l 2143289344))
    (.sel (B .eq (v 5) (l 0)) (.sel (v 4) (l 4286578688) (l 2139095040)) (.sel (v 4) (l 2143289344) (v 23)))

def prog : Prog := ⟨1, sq [pre1, .loop 20 12 body1, mid, .loop 21 25 body2, post], .skip, res⟩

theorem prog_fits : prog.fits 64 = true := by decide +kernel

end One.G.RS
