import One.G.Exp
import One.G.TrigPi

/-!
# sin and cos of fp32: the definitions, and the plan in whole numbers

`SinDef x r`, `CosDef x r`: r is sin (val x) (cos (val x)) rounded once to fp32, half to even, the sign bit set when the value
is negative; sin (±0) = ±0; ±∞ and NaN give 0x7fc00000.

`algS x`, `algC x` (`alg fn x`, fn = 0 sin, fn = 1 cos): the plan in whole numbers.
* |x| < 1/2 (e1 ≤ 125): r = |x| = M 2^-t exactly, held as R = M 2^40 with the exponent er = 190 - e1.
* otherwise: u = |x| · 2/π, from the 256-bit Cl = ⌊2^256 · 2/π⌋: U = ⌊M Cl / 2^s⌋ mod 2^128 is u mod 4 at 2^126 (within 2);
  the quadrant q and r = f π/2 with |f| ≤ 1/2; |r| = A 2^-126 π/2, A brought into [2^127, 2^128) by doubling (d times),
  its top 64 bits m; R = m Pl / 2^(64 - j) (Pl = ⌊π/2 · 2^63⌋), so that |r| = R 2^-er with er = 61 + j + d.
* z = r² at 2^64: Zl ≤ z 2^64 ≤ Zu. g = 1 - sin r / r (or 1 - cos r) by Horner on 11 steps, g' = z (1 - g) / c, as a
  lower and an upper whole number at 2^64, one more each for the rest of the series.
* sin r 2^er between Wl = Rl - ⌈Rl Gu / 2^64⌉ and Wu = Ru - ⌊Ru Gl / 2^64⌋; cos r 2^63 between (2^64 - Gu) / 2 and
  ⌈(2^64 - Gl) / 2⌉. Both ends rounded by `rz`; if they agree, that is the answer with the sign of the quadrant,
  otherwise the reserved NaN 0x7fc00001 (the flag: compute again by another way).
-/

set_option linter.all false
set_option maxRecDepth 20000
set_option exponentiation.threshold 600

namespace One.G.TR

open Real One.F32

/-! ## The definitions -/

/-- the magnitude of an fp32 number: its bits without the sign -/
def magB (r : BitVec 32) : BitVec 32 := BitVec.ofNat 32 (r.toNat % 2 ^ 31)

/-- **The definition of sin for fp32.** -/
structure SinDef (x r : BitVec 32) : Prop where
  fin : Finite x → val x ≠ 0 → neg r = decide (sin (val x) < 0) ∧ RoundedR (|sin (val x)| * 2 ^ 298) (magB r)
  zero : Finite x → val x = 0 → r = x
  nan : ¬ Finite x → r = 0x7fc00000#32

/-- **The definition of cos for fp32.** -/
structure CosDef (x r : BitVec 32) : Prop where
  fin : Finite x → neg r = decide (cos (val x) < 0) ∧ RoundedR (|cos (val x)| * 2 ^ 298) (magB r)
  nan : ¬ Finite x → r = 0x7fc00000#32

/-! ## The plan in whole numbers -/

def T64 : ℕ := 2 ^ 64
def Pu : ℕ := Pl + 1

/-- |x| < 1/2: no reduction -/
def small (x : BitVec 32) : Bool := decide (e1 x ≤ 125)

/-- u mod 4 at 2^126: ⌊M Cl / 2^s⌋ mod 2^128, s = 280 - e1 -/
def Ub (x : BitVec 32) : ℕ := emant x * Cl / 2 ^ (280 - e1 x) % 2 ^ 128
def kq (x : BitVec 32) : ℕ := Ub x / 2 ^ 126
def rb (x : BitVec 32) : ℕ := Ub x / 2 ^ 125 % 2
def Fv (x : BitVec 32) : ℕ := Ub x % 2 ^ 126
/-- A: |f| at 2^126 from below (the upper end is A + 2) -/
def Al (x : BitVec 32) : ℕ := if rb x = 0 then Fv x else 2 ^ 126 - Fv x - 2

/-- one doubling while below 2^127 -/
def nstep (p : ℕ × ℕ) : ℕ × ℕ := if p.1 < 2 ^ 127 then (2 * p.1, p.2 + 1) else p
def normA (A : ℕ) : ℕ × ℕ := nstep^[41] (A, 0)

/-- the two parts of a normalised pair (kept as functions so that no proof has to look inside normA) -/
def dOf (p : ℕ × ℕ) : ℕ := p.2
def mOf (p : ℕ × ℕ) : ℕ := p.1 / 2 ^ 64
def dB (x : BitVec 32) : ℕ := dOf (normA (Al x))
def mB (x : BitVec 32) : ℕ := mOf (normA (Al x))
def jB (x : BitVec 32) : ℕ := if mB x * Pl / 2 ^ 64 < 2 ^ 63 - 2 ^ 32 then 1 else 0

/-- the quadrant, whether r is negative, R from below and above, and the exponent: |r| = R 2^-er -/
def qd (x : BitVec 32) : ℕ := if small x then 0 else if rb x = 0 then kq x else (kq x + 1) % 4
def ngr (x : BitVec 32) : Bool := !small x && decide (rb x ≠ 0)
def Rl (x : BitVec 32) : ℕ := if small x then emant x * 2 ^ 40 else mB x * Pl / 2 ^ (64 - jB x)
def Ru (x : BitVec 32) : ℕ := if small x then emant x * 2 ^ 40 else (mB x + 2) * Pu / 2 ^ (64 - jB x) + 1
def er (x : BitVec 32) : ℕ := if small x then 190 - e1 x else 61 + jB x + dB x

/-- the reduction could not be used -/
def badR (x : BitVec 32) : Bool :=
  !small x && (decide (rb x ≠ 0 ∧ 2 ^ 126 < Fv x + 2) || decide (Al x = 0) || decide (2 ^ 64 ≤ Ru x))

def sh (x : BitVec 32) : ℕ := 2 * er x - 128
def Zl (x : BitVec 32) : ℕ := Rl x * Rl x / 2 ^ 64 / 2 ^ sh x
def Zu (x : BitVec 32) : ℕ := Ru x * Ru x / 2 ^ 64 / 2 ^ sh x + 1

/-- one Horner step on g = 1 - h: g' = z (1 - g) / c, c = i (i + 1), i = 2k - cf -/
def gstep (zl zu cf : ℕ) (g : ℕ × ℕ) (k : ℕ) : ℕ × ℕ :=
  ((zl - (zl * g.2 / 2 ^ 64 + 1)) / ((2 * k - cf) * (2 * k - cf + 1)),
   (zu - zu * g.1 / 2 ^ 64) / ((2 * k - cf) * (2 * k - cf + 1)) + 1)

def ks : List ℕ := [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]

/-- g from below and above, one more each for the rest of the series -/
def gch (zl zu cf : ℕ) : ℕ × ℕ := let p := ks.foldl (gstep zl zu cf) (0, 0); (p.1 - 1, p.2 + 1)

/-- which of sin r and cos r is wanted -/
def uc (fn : ℕ) (x : BitVec 32) : ℕ := (qd x + fn) % 2
def G (fn : ℕ) (x : BitVec 32) : ℕ × ℕ := gch (Zl x) (Zu x) (uc fn x)

/-- the two ends, in units of 2^-298 -/
def zL (fn : ℕ) (x : BitVec 32) : ℕ :=
  if uc fn x = 1 then (2 ^ 64 - (G fn x).2) / 2 * 2 ^ 235 else (Rl x - (Rl x * (G fn x).2 / 2 ^ 64 + 1)) * 2 ^ (298 - er x)
def zU (fn : ℕ) (x : BitVec 32) : ℕ :=
  if uc fn x = 1 then (2 ^ 64 - (G fn x).1 + 1) / 2 * 2 ^ 235 else (Ru x - Ru x * (G fn x).1 / 2 ^ 64) * 2 ^ (298 - er x)

/-- the sign of the answer -/
def sgn (fn : ℕ) (x : BitVec 32) : Bool :=
  (if fn = 0 then neg x ^^ decide (2 ≤ qd x) else decide (qd x = 1 ∨ qd x = 2)) ^^ (ngr x && decide (uc fn x = 0))

def alg (fn : ℕ) (x : BitVec 32) : ℕ :=
  if expo x = 255 then 0x7fc00000
  else if badR x || decide (2 * er x < 128) then Rf
  else if rz (zL fn x) = rz (zU fn x) then (if sgn fn x then 2 ^ 31 else 0) + rz (zL fn x) else Rf

def algS : BitVec 32 → ℕ := alg 0
def algC : BitVec 32 → ℕ := alg 1

end One.G.TR
