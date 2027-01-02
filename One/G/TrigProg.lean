import One.C

/-!
# sin and cos as programs of the small language (words of 64 bits, one fp32 input, one 32-bit answer)

The steps of `One.G.TR.alg fn` (One/G/Trig.lean), in words of 64 bits; `prog 0` is sin, `prog 1` is cos:
fields of x; the product M Cl in nine limbs of 32 bits and the window of 128 bits at s = 280 - e1 (hi, lo); the quadrant,
A = |f| at 2^126 in two words, doubled up to 41 times; R from below and above with the exact high word of 128-bit products;
z from R²; eleven Horner steps on g = 1 - h; the two ends; each rounded at its place (`rz`). The answer is the common
rounding with the sign, or the reserved NaN 0x7fc00001 (flag 1) when they differ or the reduction cannot be used.
-/

set_option linter.all false

namespace One.G.TRP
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
def M32 : ℕ := 2 ^ 32 - 1

/-- the 32-bit limbs of Cl = ⌊2^256 · 2/π⌋, lowest first -/
def cl : List ℕ := [0xdebbc561, 0xfe5163ab, 0x3c439041, 0xdb629599, 0xf534ddc0, 0xfc2757d1, 0x4e441529, 0xa2f9836e]
def Pl : ℕ := 0xc90fdaa22168c234
def Pu : ℕ := Pl + 1

/-- the 128-bit product of the words `a` and `b`: high word into `h`, low word into `lo` (temporaries 40 to 48) -/
def mul128 (a b : Exp) (h lo : ℕ) : Stm := sq [
  .set 40 (B .shr a (l 32)), .set 41 (B .and a (l M32)), .set 42 (B .shr b (l 32)), .set 43 (B .and b (l M32)),
  .set 44 (B .mul (v 41) (v 43)), .set 45 (B .mul (v 41) (v 42)), .set 46 (B .mul (v 40) (v 43)), .set 47 (B .mul (v 40) (v 42)),
  .set 48 (B .add (B .add (B .shr (v 44) (l 32)) (B .and (v 45) (l M32))) (B .and (v 46) (l M32))),
  .set lo (B .or (B .and (v 44) (l M32)) (B .shl (B .and (v 48) (l M32)) (l 32))),
  .set h (B .add (B .add (B .add (v 47) (B .shr (v 45) (l 32))) (B .shr (v 46) (l 32))) (B .shr (v 48) (l 32)))]

def pre : Stm := sq [
  .set 2 (B .and (B .shr (v 0) (l 23)) (l 255)),
  .set 3 (B .and (v 0) (l 8388607)),
  .set 4 (B .shr (v 0) (l 31)),
  .set 5 (.sel (v 2) (B .add (v 3) (l 8388608)) (v 3)),
  .set 6 (.sel (v 2) (v 2) (l 1)),
  .set 7 (B .lt (v 6) (l 126)),
  .set 8 (B .sub (l 280) (v 6)),
  .set 9 (B .shr (v 8) (l 5)),
  .set 10 (B .and (v 8) (l 31))]

/-- limb i of M Cl into v (11 + i), the carry in v 20 -/
def limb (i c : ℕ) : Stm := sq [
  .set 19 (B .add (B .mul (v 5) (l c)) (v 20)),
  .set (11 + i) (B .and (v 19) (l M32)),
  .set 20 (B .shr (v 19) (l 32))]

def prod : Stm := sq ([.set 20 (l 0)] ++ (cl.zipIdx.map fun (c, i) => limb i c) ++ [.set 19 (v 20)])

/-- limb a + i of the product (0 past the ninth) -/
def pick (i : ℕ) : Exp :=
  (List.range 9).foldr (fun a e => .sel (B .eq (v 9) (l a)) (if i + a ≤ 8 then v (11 + i + a) else l 0) e) (l 0)

/-- the window: hi (v 26), lo (v 27) -/
def window : Stm := sq ([.set 21 (pick 0), .set 22 (pick 1), .set 23 (pick 2), .set 24 (pick 3), .set 25 (pick 4)] ++
  ((List.range 4).map fun i => .set (30 + i)
    (B .and (B .or (B .shr (v (21 + i)) (v 10)) (B .shl (v (22 + i)) (B .sub (l 32) (v 10)))) (l M32))) ++
  [.set 26 (B .or (B .shl (v 33) (l 32)) (v 32)), .set 27 (B .or (B .shl (v 31) (l 32)) (v 30))])

/-- quadrant, A in two words (v 32, v 33), the first two reasons to flag -/
def quad : Stm := sq [
  .set 28 (B .shr (v 26) (l 62)),
  .set 29 (B .and (B .shr (v 26) (l 61)) (l 1)),
  .set 30 (B .and (v 26) (l (2 ^ 62 - 1))),
  .set 31 (B .and (v 29) (B .and (B .eq (v 30) (l (2 ^ 62 - 1))) (B .eq (v 27) (l (2 ^ 64 - 1))))),
  .set 38 (B .sub (l (2 ^ 62 - 1)) (v 30)),
  .set 39 (B .sub (l (2 ^ 64 - 1)) (v 27)),
  .set 32 (.sel (v 29) (.sel (B .lt (v 39) (l 1)) (B .sub (v 38) (l 1)) (v 38)) (v 30)),
  .set 33 (.sel (v 29) (B .sub (v 39) (l 1)) (v 27)),
  .set 34 (B .and (B .eq (v 32) (l 0)) (B .eq (v 33) (l 0))),
  .set 35 (l 0),
  .loop 36 41 (sq [
    .set 49 (B .lt (v 32) (l (2 ^ 63))),
    .set 32 (.sel (v 49) (B .or (B .shl (v 32) (l 1)) (B .shr (v 33) (l 63))) (v 32)),
    .set 33 (.sel (v 49) (B .shl (v 33) (l 1)) (v 33)),
    .set 35 (.sel (v 49) (B .add (v 35) (l 1)) (v 35))]),
  .set 37 (v 32)]

/-- R from below and above, the exponent, the last reason to flag -/
def rvals : Stm := sq [
  mul128 (v 37) (l Pl) 50 51,
  .set 52 (B .lt (v 50) (l (2 ^ 63 - 2 ^ 32))),
  .set 53 (.sel (v 52) (B .or (B .shl (v 50) (l 1)) (B .shr (v 51) (l 63))) (v 50)),
  mul128 (v 37) (l Pu) 54 55,
  .set 56 (B .add (v 55) (l (2 * Pu - 2 ^ 64))),
  .set 57 (B .add (B .add (v 54) (l 1)) (B .lt (v 56) (v 55))),
  .set 58 (B .add (.sel (v 52) (B .or (B .shl (v 57) (l 1)) (B .shr (v 56) (l 63))) (v 57)) (l 1)),
  .set 59 (.sel (v 52) (B .or (B .lt (l (2 ^ 63 - 1)) (v 57)) (B .and (B .eq (v 57) (l (2 ^ 63 - 1))) (B .lt (l (2 ^ 63 - 1)) (v 56))))
    (B .eq (v 57) (l (2 ^ 64 - 1)))),
  .set 60 (.sel (v 7) (B .shl (v 5) (l 40)) (v 53)),
  .set 61 (.sel (v 7) (B .shl (v 5) (l 40)) (v 58)),
  .set 62 (.sel (v 7) (B .sub (l 190) (v 6)) (B .add (B .add (l 61) (v 52)) (v 35))),
  .set 63 (.sel (v 7) (l 0) (.sel (v 29) (B .and (B .add (v 28) (l 1)) (l 3)) (v 28))),
  .set 64 (.sel (v 7) (l 0) (v 29)),
  .set 65 (.sel (v 7) (l 0) (B .or (B .or (v 31) (v 34)) (v 59))),
  .set 66 (B .lt (B .mul (l 2) (v 62)) (l 128)),
  .set 67 (B .sub (B .mul (l 2) (v 62)) (l 128))]

/-- z from below and above, which function of r, g by eleven Horner steps -/
def horner (fn : ℕ) : Stm := sq [
  mul128 (v 60) (v 60) 68 79, .set 68 (B .shr (v 68) (v 67)),
  mul128 (v 61) (v 61) 69 79, .set 69 (B .add (B .shr (v 69) (v 67)) (l 1)),
  .set 70 (B .and (B .add (v 63) (l fn)) (l 1)),
  .set 71 (l 0), .set 72 (l 0),
  .loop 73 11 (sq [
    .set 75 (B .sub (B .mul (l 2) (B .sub (l 11) (v 73))) (v 70)),
    .set 76 (B .mul (v 75) (B .add (v 75) (l 1))),
    mul128 (v 68) (v 72) 77 79,
    .set 77 (B .div (tsub (v 68) (B .add (v 77) (l 1))) (v 76)),
    mul128 (v 69) (v 71) 78 79,
    .set 78 (B .add (B .div (tsub (v 69) (v 78)) (v 76)) (l 1)),
    .set 71 (v 77), .set 72 (v 78)]),
  .set 71 (tsub (v 71) (l 1)),
  .set 72 (B .add (v 72) (l 1))]

/-- the two ends m 2^c: m from below (v 80), from above (v 81), c (v 82) -/
def ends : Stm := sq [
  mul128 (v 60) (v 72) 83 79,
  mul128 (v 61) (v 71) 84 79,
  .set 80 (.sel (v 70) (B .sub (l (2 ^ 63)) (B .shr (B .add (v 72) (l 1)) (l 1))) (tsub (v 60) (B .add (v 83) (l 1)))),
  .set 81 (.sel (v 70) (B .sub (l (2 ^ 63)) (B .shr (v 71) (l 1))) (tsub (v 61) (v 84))),
  .set 82 (.sel (v 70) (l 235) (B .sub (l 298) (v 62)))]

/-- `rz` of m 2^c (m in v `m`, c in v 82) into v `res`; temporaries from `t` on -/
def round (m t res : ℕ) : Stm := sq [
  .set t (l 0), .set (t + 1) (v m),
  sq ((([32, 16, 8, 4, 2, 1] : List ℕ)).map fun k => sq [
    .set (t + 2) (B .lt (l (2 ^ k - 1)) (v (t + 1))),
    .set (t + 1) (.sel (v (t + 2)) (B .shr (v (t + 1)) (l k)) (v (t + 1))),
    .set t (.sel (v (t + 2)) (B .add (v t) (l k)) (v t))]),
  .set (t + 3) (B .sub (B .add (v t) (v 82)) (l 23)),
  .set (t + 3) (.sel (B .lt (v (t + 3)) (l 149)) (l 149) (v (t + 3))),
  .set (t + 4) (B .sub (v (t + 3)) (v 82)),
  .set (t + 5) (.sel (B .lt (v (t + 3)) (v 82)) (B .shl (v m) (B .sub (v 82) (v (t + 3)))) (B .shr (v m) (v (t + 4)))),
  .set (t + 6) (.sel (B .lt (v (t + 3)) (v 82)) (l 0) (B .and (v m) (B .sub (B .shl (l 1) (v (t + 4))) (l 1)))),
  .set (t + 7) (B .shl (l 1) (B .sub (v (t + 4)) (l 1))),
  .set (t + 8) (B .and (B .and (B .lt (v (t + 3)) (B .add (v 82) (l 65))) (B .lt (v 82) (v (t + 3))))
    (B .or (B .lt (v (t + 7)) (v (t + 6))) (B .and (B .eq (v (t + 6)) (v (t + 7))) (B .and (v (t + 5)) (l 1))))),
  .set (t + 9) (B .add (B .add (B .mul (B .sub (v (t + 3)) (l 149)) (l 8388608)) (v (t + 5))) (v (t + 8))),
  .set res (.sel (B .eq (v m) (l 0)) (l 0) (.sel (B .lt (v (t + 9)) (l 2139095041)) (v (t + 9)) (l 2139095040)))]

def sign (fn : ℕ) : Exp :=
  B .xor (if fn = 0 then B .xor (v 4) (B .lt (l 1) (v 63)) else B .or (B .eq (v 63) (l 1)) (B .eq (v 63) (l 2)))
    (B .and (v 64) (B .eq (v 70) (l 0)))

def res (fn : ℕ) : Exp :=
  .sel (B .eq (v 2) (l 255)) (l 2143289344)
    (.sel (B .or (v 65) (v 66)) (l 2143289345)
      (.sel (B .eq (v 95) (v 115)) (B .or (B .shl (sign fn) (l 31)) (v 95)) (l 2143289345)))

def prog (fn : ℕ) : Prog :=
  ⟨1, sq [pre, prod, window, quad, rvals, horner fn, ends, round 80 85 95, round 81 105 115], .skip, res fn⟩

theorem prog_fits0 : (prog 0).fits 64 = true := by decide +kernel
theorem prog_fits1 : (prog 1).fits 64 = true := by decide +kernel

end One.G.TRP
