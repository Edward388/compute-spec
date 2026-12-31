import Mathlib

/-!
# The definition: multiply, add, round once

One page. Everything else in this folder is measured against it.
Inputs and output are the 16 stored bits of bf16 numbers: sign, 8 bits of exponent, 7 bits of fraction.
-/

namespace One

def expo (a : BitVec 16) : ℕ := a.toNat / 2 ^ 7 % 2 ^ 8
def frac (a : BitVec 16) : ℕ := a.toNat % 2 ^ 7
def neg (a : BitVec 16) : Bool := decide (2 ^ 15 ≤ a.toNat)

/-- The size of a stored number, in units of 2^-133 (the smallest bf16 number). -/
def size (a : BitVec 16) : ℕ := if expo a = 0 then frac a else (2 ^ 7 + frac a) * 2 ^ (expo a - 1)

/-- A stored number (neither infinite nor NaN) as a whole number of units 2^-133. -/
def units (a : BitVec 16) : ℤ := if neg a then -(size a : ℤ) else size a

def Finite (a : BitVec 16) : Prop := expo a < 255
def isInf (a : BitVec 16) : Prop := expo a = 255 ∧ frac a = 0
def isNaN (a : BitVec 16) : Prop := expo a = 255 ∧ frac a ≠ 0

/-- `r` is the whole number `z` of units 2^-266, rounded once to bf16, half to even.
The sign bit is set exactly when `z` is negative: an exact zero gives +0, a negative number too small for bf16 gives -0. -/
structure Rounded (z : ℤ) (r : BitVec 16) : Prop where
  sign : neg r = decide (z < 0)
  large : 2 ^ 394 - 2 ^ 385 ≤ |z| → isInf r                      -- from 2^128 - 2^119 on: infinity
  finite : |z| < 2 ^ 394 - 2 ^ 385 → Finite r
  nearest : |z| < 2 ^ 394 - 2 ^ 385 → ∀ s, Finite s → |units r * 2 ^ 133 - z| ≤ |units s * 2 ^ 133 - z|
  tie : |z| < 2 ^ 394 - 2 ^ 385 → ∀ s, Finite s → units s ≠ units r →
    |units r * 2 ^ 133 - z| = |units s * 2 ^ 133 - z| → r.toNat % 2 = 0

/-- The exact sum of the products, in units of 2^-266. -/
def total {K : ℕ} (x y : Fin K → BitVec 16) : ℤ := ∑ k, units (x k) * units (y k)

/-- a product that is NaN: a NaN, or infinity times zero -/
def prodNaN (a b : BitVec 16) : Prop := isNaN a ∨ isNaN b ∨ (isInf a ∧ size b = 0) ∨ (isInf b ∧ size a = 0)
/-- an operand that is infinite or NaN -/
def special (a b : BitVec 16) : Prop := ¬ Finite a ∨ ¬ Finite b

/-- **The definition.** `r` is the answer for the rows `x` and `y`. -/
structure Answer {K : ℕ} (x y : Fin K → BitVec 16) (r : BitVec 16) : Prop where
  /-- all operands finite: the exact sum, rounded once -/
  number : (∀ k, ¬ special (x k) (y k)) → Rounded (total x y) r
  /-- a NaN, infinity times zero, or infinities of both signs: NaN -/
  nan : ((∃ k, prodNaN (x k) (y k)) ∨
      ((∃ k, special (x k) (y k) ∧ neg (x k) = neg (y k)) ∧ ∃ k, special (x k) (y k) ∧ neg (x k) ≠ neg (y k))) → r = 0x7fc0#16
  /-- otherwise the infinity that occurs -/
  plus : (∀ k, ¬ prodNaN (x k) (y k)) → (∃ k, special (x k) (y k)) → (∀ k, special (x k) (y k) → neg (x k) = neg (y k)) → r = 0x7f80#16
  minus : (∀ k, ¬ prodNaN (x k) (y k)) → (∃ k, special (x k) (y k)) → (∀ k, special (x k) (y k) → neg (x k) ≠ neg (y k)) → r = 0xff80#16

end One
