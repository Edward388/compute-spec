import Mathlib

/-!
# The same for fp64 rows, rounded once to fp64

One page. Everything else in this folder is measured against it.
Inputs and output are the 16 stored bits of fp64 numbers: sign, 11 bits of exponent, 52 bits of fraction.
-/

namespace One.F64

def expo (a : BitVec 64) : ℕ := a.toNat / 2 ^ 52 % 2 ^ 11
def frac (a : BitVec 64) : ℕ := a.toNat % 2 ^ 52
def neg (a : BitVec 64) : Bool := decide (2 ^ 63 ≤ a.toNat)

/-- The size of a stored number, in units of 2^-1074 (the smallest fp64 number). -/
def size (a : BitVec 64) : ℕ := if expo a = 0 then frac a else (2 ^ 52 + frac a) * 2 ^ (expo a - 1)

/-- A stored number (neither infinite nor NaN) as a whole number of units 2^-1074. -/
def units (a : BitVec 64) : ℤ := if neg a then -(size a : ℤ) else size a

def Finite (a : BitVec 64) : Prop := expo a < 2047
def isInf (a : BitVec 64) : Prop := expo a = 2047 ∧ frac a = 0
def isNaN (a : BitVec 64) : Prop := expo a = 2047 ∧ frac a ≠ 0

/-- `r` is the whole number `z` of units 2^-1074, rounded once to fp64, half to even.
The sign bit is set exactly when `z` is negative: an exact zero gives +0, a negative number too small for fp64 gives -0. -/
structure Rounded (z : ℤ) (r : BitVec 64) : Prop where
  sign : neg r = decide (z < 0)
  large : 2 ^ 2098 - 2 ^ 2044 ≤ |z| → isInf r                      -- from 2^1024 - 2^970 on: infinity
  finite : |z| < 2 ^ 2098 - 2 ^ 2044 → Finite r
  nearest : |z| < 2 ^ 2098 - 2 ^ 2044 → ∀ s, Finite s → |units r * 2 ^ 0 - z| ≤ |units s * 2 ^ 0 - z|
  tie : |z| < 2 ^ 2098 - 2 ^ 2044 → ∀ s, Finite s → units s ≠ units r →
    |units r * 2 ^ 0 - z| = |units s * 2 ^ 0 - z| → r.toNat % 2 = 0

/-- The exact sum of the products, in units of 2^-1074. -/
def total {K : ℕ} (x y : Fin K → BitVec 64) : ℤ := ∑ k, units (x k) * units (y k)

/-- a product that is NaN: a NaN, or infinity times zero -/
def prodNaN (a b : BitVec 64) : Prop := isNaN a ∨ isNaN b ∨ (isInf a ∧ size b = 0) ∨ (isInf b ∧ size a = 0)
/-- an operand that is infinite or NaN -/
def special (a b : BitVec 64) : Prop := ¬ Finite a ∨ ¬ Finite b

/-- **The definition.** `r` is the answer for the rows `x` and `y`. -/
structure Answer {K : ℕ} (x y : Fin K → BitVec 64) (r : BitVec 64) : Prop where
  /-- all operands finite: the exact sum, rounded once -/
  number : (∀ k, ¬ special (x k) (y k)) → Rounded (total x y) r
  /-- a NaN, infinity times zero, or infinities of both signs: NaN -/
  nan : ((∃ k, prodNaN (x k) (y k)) ∨
      ((∃ k, special (x k) (y k) ∧ neg (x k) = neg (y k)) ∧ ∃ k, special (x k) (y k) ∧ neg (x k) ≠ neg (y k))) → r = 0x7ff8000000000000#64
  /-- otherwise the infinity that occurs -/
  plus : (∀ k, ¬ prodNaN (x k) (y k)) → (∃ k, special (x k) (y k)) → (∀ k, special (x k) (y k) → neg (x k) = neg (y k)) → r = 0x7ff0000000000000#64
  minus : (∀ k, ¬ prodNaN (x k) (y k)) → (∃ k, special (x k) (y k)) → (∀ k, special (x k) (y k) → neg (x k) ≠ neg (y k)) → r = 0xfff0000000000000#64

end One.F64
