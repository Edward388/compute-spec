import One.G.RoundB
import One.G.Exp

/-!
# silu of bf16: the plan in whole numbers

`progNat x` is what the program of `SiluProg.lean` computes, step by step, in whole numbers (no step leaves 64 bits;
`SiluRight.lean` proves that the program computes it). For x = ±(128 + fr) 2^(ex - 134) with 117 ≤ ex ≤ 133 (2^-10 ≤ |x| < 128):
a = |x| = 2^s y, y = M / 2^t ≤ 1/2; seventeen Horner steps for a lower and an upper whole number of 2^54 e^-y (`chn`); both into
m 2^-f with m of 32 bits, s squarings (`sqD`, `sqU`), so that mL 2^-fL ≤ e^-a ≤ mU 2^-fU; then 1 + e^-a at 2^31 (`FL`, `FU`)
and a lower and an upper quotient for |silu x| = a / (1 + e^-a) (x > 0) or a e^-a / (1 + e^-a) (x < 0), each as Q 2^(eo - 1024);
both are rounded to bf16 (`rnd`); if they agree, that is the answer, otherwise the reserved NaN 0x7fc1 (the flag).
|x| < 2^-10: |x| / 2, rounded up (x > 0) or down (x < 0) when that is a half; |x| ≥ 128: x (x > 0) or -0 (x < 0).
`zl x`, `zu x`: the whole numbers (units of 2^-298) around |silu x| that `Silu.lean` proves; `rb`: rounding one to bf16.
-/

set_option linter.all false

namespace One.G.SL

/-! ## Rounding a whole number of units 2^-298 to bf16 (as `One.B16.rounded_steps`, with `Nat.log2`) -/

def pl (n : ℕ) : ℕ := max 165 (Nat.log2 n - 7)
def upOf (z p : ℕ) : ℕ := if 2 ^ p < 2 * (z % 2 ^ p) ∨ 2 * (z % 2 ^ p) = 2 ^ p ∧ z / 2 ^ p % 2 = 1 then 1 else 0
def rb (z : ℕ) : ℕ := min ((pl z - 165) * 128 + z / 2 ^ pl z + upOf z (pl z)) 32640

/-! ## Fields of x -/

def magN (x : ℕ) : ℕ := x % 2 ^ 15
def sgN (x : ℕ) : ℕ := x / 2 ^ 15
def exN (x : ℕ) : ℕ := magN x / 128
def frN (x : ℕ) : ℕ := magN x % 128
def sN (x : ℕ) : ℕ := if exN x < 125 then 0 else exN x - 125
def tN (x : ℕ) : ℕ := 134 + sN x - exN x

/-! ## e^-y by Horner, at 2^54 -/

def cst (M t : ℕ) (p : ℕ × ℕ) (i : ℕ) : ℕ × ℕ := (2 ^ 54 - (M * p.2 / 2 ^ t / i + 1), 2 ^ 54 - M * p.1 / 2 ^ t / i)
def chn (M t : ℕ) : ℕ × ℕ := One.F32.idx.foldl (cst M t) (2 ^ 54, 2 ^ 54)

/-! ## m 2^-f, squared -/

def shOf (m : ℕ) : ℕ := if m * m < 2 ^ 63 then 31 else 32
def sqD (p : ℕ × ℕ) : ℕ × ℕ := (p.1 * p.1 / 2 ^ shOf p.1, 2 * p.2 - shOf p.1)
def sqU (p : ℕ × ℕ) : ℕ × ℕ := (p.1 * p.1 / 2 ^ shOf p.1 + 1, 2 * p.2 - shOf p.1)
def sqB (st : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) := (sqD st.1, sqU st.2)

def st0 (x : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((((chn (frN x + 128) (tN x)).1 - 1) / 2 ^ 22, 32), (((chn (frN x + 128) (tN x)).2 + 1) / 2 ^ 22 + 1, 32))
def stE (x : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) := sqB^[sN x] (st0 x)

def g1 (x : ℕ) : Bool := decide (2 ^ 53 < (chn (frN x + 128) (tN x)).1 ∧ (chn (frN x + 128) (tN x)).2 + 1 < 2 ^ 54 - 2 ^ 22)

/-! ## The quotients -/

def FL (x : ℕ) : ℕ := 2 ^ 31 + (stE x).1.1 / 2 ^ ((stE x).1.2 - 31)
def FU (x : ℕ) : ℕ := 2 ^ 31 + (stE x).2.1 / 2 ^ ((stE x).2.2 - 31) + 1
def nL (x : ℕ) : ℕ := if sgN x ≠ 0 then (frN x + 128) * (stE x).1.1 * 2 ^ 23 else (frN x + 128) * 2 ^ 55
def nU (x : ℕ) : ℕ := if sgN x ≠ 0 then (frN x + 128) * (stE x).2.1 * 2 ^ 23 else (frN x + 128) * 2 ^ 55
def QL (x : ℕ) : ℕ := nL x / FU x
def QU (x : ℕ) : ℕ := nU x / FL x + 1
def eoL (x : ℕ) : ℕ := if sgN x ≠ 0 then exN x + 898 - (stE x).1.2 else exN x + 866
def eoU (x : ℕ) : ℕ := if sgN x ≠ 0 then exN x + 898 - (stE x).2.2 else exN x + 866

/-- one step to the left if below 2^31 (the value m 2^(eo - 1024) stays) -/
def nm (p : ℕ × ℕ) : ℕ × ℕ := if p.1 < 2 ^ 31 then (p.1 * 2, p.2 - 1) else p
def pL (x : ℕ) : ℕ × ℕ := nm (nm (QL x, eoL x))
def pU (x : ℕ) : ℕ × ℕ := nm (nm (QU x, eoU x))

def g2 (x : ℕ) : Bool :=
  decide (2 ^ 31 ≤ (pL x).1 ∧ (pL x).1 < 2 ^ 32 ∧ 2 ^ 31 ≤ (pU x).1 ∧ (pU x).1 < 2 ^ 32 ∧ 726 ≤ (pL x).2 ∧ 726 ≤ (pU x).2)

/-! ## Rounding m 2^(eo - 1024), 2^31 ≤ m < 2^32, to bf16 -/

def dOf (eo : ℕ) : ℕ := if eo < 867 then 891 - eo else 24
def upR (m d : ℕ) : ℕ := if d < 33 ∧ (2 ^ (d - 1) < m % 2 ^ d ∨ m % 2 ^ d = 2 ^ (d - 1) ∧ m / 2 ^ d % 2 = 1) then 1 else 0
def rnd (p : ℕ × ℕ) : ℕ := min ((p.2 + dOf p.2 - 891) * 128 + p.1 / 2 ^ dOf p.2 + upR p.1 (dOf p.2)) 32640

/-! ## The answer -/

def tinyN (x : ℕ) : ℕ := if 1 < exN x then magN x - 128 else ((if exN x = 0 then frN x else frN x + 128) + 1 - sgN x) / 2

def progNat (x : ℕ) : ℕ :=
  if exN x = 255 then (if frN x ≠ 0 then 0x7fc0 else if sgN x ≠ 0 then 0x8000 else 0x7f80)
  else if exN x < 117 then sgN x * 2 ^ 15 + tinyN x
  else if 133 < exN x then (if sgN x ≠ 0 then 0x8000 else x)
  else if g1 x && g2 x && rnd (pL x) == rnd (pU x) then sgN x * 2 ^ 15 + rnd (pL x) else 0x7fc1

/-! ## The whole numbers around |silu x| (units of 2^-298) that `Silu.lean` proves -/

/-- size of x in units of 2^-133 -/
def szN (x : ℕ) : ℕ := if exN x = 0 then frN x else (frN x + 128) * 2 ^ (exN x - 1)

def zl (x : ℕ) : ℕ :=
  if exN x < 117 then (if sgN x = 0 then szN x * 2 ^ 164 + szN x ^ 2 * 2 ^ 29 else szN x * 2 ^ 164 - szN x ^ 2 * 2 ^ 30)
  else if 133 < exN x then (if sgN x = 0 then szN x * 2 ^ 154 * 2047 else 0)
  else QL x * 2 ^ (eoL x - 726)
def zu (x : ℕ) : ℕ :=
  if exN x < 117 then (if sgN x = 0 then szN x * 2 ^ 164 + szN x ^ 2 * 2 ^ 30 else szN x * 2 ^ 164 - szN x ^ 2 * 2 ^ 29)
  else if 133 < exN x then (if sgN x = 0 then szN x * 2 ^ 165 else 2 ^ 160)
  else QU x * 2 ^ (eoU x - 726)

/-- what is checked for every x: the program's answer is the sign with the rounding of `zl`, the rounding of `zu` is the same,
and on the middle way both tests passed -/
def good (x : ℕ) : Bool :=
  if exN x = 255 then true
  else progNat x == sgN x * 2 ^ 15 + rb (zl x) && rb (zl x) == rb (zu x) &&
    (exN x < 117 || 133 < exN x || (g1 x && g2 x && decide (726 ≤ eoL x ∧ 726 ≤ eoU x)))

def chk (lo n : ℕ) : Bool := (List.range n).all fun i => good (lo + i)

end One.G.SL
