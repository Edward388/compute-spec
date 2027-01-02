import Mathlib

/-!
# The same for fp32 rows, rounded once to fp32

One page. Everything else in this folder is measured against it.
Inputs and output are the 16 stored bits of fp32 numbers: sign, 8 bits of exponent, 23 bits of fraction.
-/

namespace One.F32

def expo (a : BitVec 32) : ℕ := a.toNat / 2 ^ 23 % 2 ^ 8
def frac (a : BitVec 32) : ℕ := a.toNat % 2 ^ 23
def neg (a : BitVec 32) : Bool := decide (2 ^ 31 ≤ a.toNat)

/-- The size of a stored number, in units of 2^-149 (the smallest fp32 number). -/
def size (a : BitVec 32) : ℕ := if expo a = 0 then frac a else (2 ^ 23 + frac a) * 2 ^ (expo a - 1)

/-- A stored number (neither infinite nor NaN) as a whole number of units 2^-149. -/
def units (a : BitVec 32) : ℤ := if neg a then -(size a : ℤ) else size a

def Finite (a : BitVec 32) : Prop := expo a < 255
def isInf (a : BitVec 32) : Prop := expo a = 255 ∧ frac a = 0
def isNaN (a : BitVec 32) : Prop := expo a = 255 ∧ frac a ≠ 0

/-- `r` is the whole number `z` of units 2^-298, rounded once to fp32, half to even.
The sign bit is set exactly when `z` is negative: an exact zero gives +0, a negative number too small for fp32 gives -0. -/
structure Rounded (z : ℤ) (r : BitVec 32) : Prop where
  sign : neg r = decide (z < 0)
  large : 2 ^ 426 - 2 ^ 401 ≤ |z| → isInf r                      -- from 2^128 - 2^103 on: infinity
  finite : |z| < 2 ^ 426 - 2 ^ 401 → Finite r
  nearest : |z| < 2 ^ 426 - 2 ^ 401 → ∀ s, Finite s → |units r * 2 ^ 149 - z| ≤ |units s * 2 ^ 149 - z|
  tie : |z| < 2 ^ 426 - 2 ^ 401 → ∀ s, Finite s → units s ≠ units r →
    |units r * 2 ^ 149 - z| = |units s * 2 ^ 149 - z| → r.toNat % 2 = 0

/-- The exact sum of the products, in units of 2^-298. -/
def total {K : ℕ} (x y : Fin K → BitVec 32) : ℤ := ∑ k, units (x k) * units (y k)

/-- a product that is NaN: a NaN, or infinity times zero -/
def prodNaN (a b : BitVec 32) : Prop := isNaN a ∨ isNaN b ∨ (isInf a ∧ size b = 0) ∨ (isInf b ∧ size a = 0)
/-- an operand that is infinite or NaN -/
def special (a b : BitVec 32) : Prop := ¬ Finite a ∨ ¬ Finite b

/-- **The definition.** `r` is the answer for the rows `x` and `y`. -/
structure Answer {K : ℕ} (x y : Fin K → BitVec 32) (r : BitVec 32) : Prop where
  /-- all operands finite: the exact sum, rounded once -/
  number : (∀ k, ¬ special (x k) (y k)) → Rounded (total x y) r
  /-- a NaN, infinity times zero, or infinities of both signs: NaN -/
  nan : ((∃ k, prodNaN (x k) (y k)) ∨
      ((∃ k, special (x k) (y k) ∧ neg (x k) = neg (y k)) ∧ ∃ k, special (x k) (y k) ∧ neg (x k) ≠ neg (y k))) → r = 0x7fc00000#32
  /-- otherwise the infinity that occurs -/
  plus : (∀ k, ¬ prodNaN (x k) (y k)) → (∃ k, special (x k) (y k)) → (∀ k, special (x k) (y k) → neg (x k) = neg (y k)) → r = 0x7f800000#32
  minus : (∀ k, ¬ prodNaN (x k) (y k)) → (∃ k, special (x k) (y k)) → (∀ k, special (x k) (y k) → neg (x k) ≠ neg (y k)) → r = 0xff800000#32

end One.F32
