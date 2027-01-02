import One.G.MeanProg
import One.G.RoundBD

/-!
# The end of softmax: the definitions and the two programs

softmax_row of the record library (compute-spec/pytorch/sameops.h), fp32 in, bf16 out, ends with
t = the exact sum of the e_i rounded once to fp64, and w_i = e_i / t rounded once to fp64, then to bf16.

**(a) the sum** (`SumT`): the exact sum of n fp32 numbers rounded once to fp64; an infinity or a NaN among them gives the
flag word 0xffffffffffffffff. Two programs of words of 64 bits, `progHi` and `progLo`, the same but for the answer: the high
and the low 32 bits of t (the printed files have 32-bit answers). Their body and their first two parts are those of the mean
(`One.G.MN`): the fp32 whole sum with y = 1.0, the three highest digits, the window of 64 bits rounded to fp64.

**(b) the weight** (`DivDef`): from e, t and the largest score m. m a NaN or +infinity: the bf16 NaN 0x7fc0; m = -infinity
(every score masked): 0. Otherwise, when e ≤ 1.0 and 1 ≤ t < 2^41 (exponent field of t from 1023 to 1063):
`DivW`, e / t rounded once to fp64 (`One.F64.QuotR`) and that rounded once to bf16; outside that range the flag 0xffff, which
softmax_row never gives (the glue stops there). The program `progW` takes two steps: x = e, t_lo and y = t_hi, m.
-/

set_option linter.all false

namespace One.F32

open Classical in
/-- **(a)** the exact sum of `x 0 .. x (K-1)` rounded once to fp64; an infinity or NaN among them: the flag -/
def SumT (x : ℕ → BitVec 32) (K : ℕ) (t : BitVec 64) : Prop :=
  if ∃ k < K, expo (x k) = 255 then t = 0xffffffffffffffff#64
  else F64.Rounded ((∑ k ∈ Finset.range K, units (x k)) * 2 ^ 925) t

/-- e / t rounded once to fp64 (b), then b rounded once to bf16 -/
def DivW (e : BitVec 32) (t : BitVec 64) (w : BitVec 16) : Prop :=
  ∃ b, F64.QuotR (units e * 2 ^ 1999) (F64.units t).toNat b ∧ B16.D.Rounded (F64.units b) w

open Classical in
/-- **(b)** the weight from e, t and the largest score m -/
def DivDef (e : BitVec 32) (t : BitVec 64) (m : BitVec 32) (w : BitVec 16) : Prop :=
  if isNaN m ∨ (isInf m ∧ neg m = false) then w = 0x7fc0#16
  else if isInf m then w = 0#16
  else if e.toNat ≤ 0x3f800000 ∧ 1023 ≤ t.toNat / 2 ^ 52 ∧ t.toNat / 2 ^ 52 ≤ 1063 then DivW e t w
  else w = 0xffff#16

end One.F32

namespace One.G.SM
open One

open One.G.MN (v l B sq)

/-! ## (a) -/

/-- the flag if a NaN or an infinity was seen (v10, v11, v12), else the fp64 bits of the sum with its sign, 0 for a sum of 0 -/
def lastT : Stm :=
  .set 30 (.sel (B .or (v 10) (B .or (v 11) (v 12))) (l (2 ^ 64 - 1))
    (.sel (v 18) (B .or (v 37) (B .and (v 15) (l (2 ^ 63)))) (l 0)))

def finT : Stm := sq [MN.walk, MN.stageA, lastT]

/-- **(a), the high 32 bits of t** -/
def progHi : Prog := ⟨MN.z.N, MN.body, finT, B .shr (v 30) (l 32)⟩
/-- **(a), the low 32 bits of t** -/
def progLo : Prog := ⟨MN.z.N, MN.body, finT, v 30⟩

/-! ## (b) -/

/-- two steps: e (v40) and t_hi (v41) from the first, t_lo (v42) and m (v39) from the second -/
def bodyW : Stm := sq [
  .set 40 (.sel (v 43) (v 40) (v 0)),
  .set 41 (.sel (v 43) (v 41) (v 1)),
  .set 42 (.sel (v 43) (v 0) (v 42)),
  .set 39 (.sel (v 43) (v 1) (v 39)),
  .set 43 (l 1)]

/-- t (v44); its 53 bits T (v45) and its scale c (v46); e's exponent field (v47), its whole number A (v48) and scale sE (v49);
the highest bit of A (v25); A moved up to 53 bits (v50); A' / T and the rest (v51, v52) -/
def stageU : Stm := sq [
  .set 44 (B .or (B .shl (v 41) (l 32)) (v 42)),
  .set 45 (B .or (B .and (v 44) (l (2 ^ 52 - 1))) (l (2 ^ 52))),
  .set 46 (B .sub (B .shr (v 44) (l 52)) (l 1)),
  .set 47 (B .shr (v 40) (l 23)),
  .set 48 (.sel (v 47) (B .or (B .and (v 40) (l (2 ^ 23 - 1))) (l (2 ^ 23))) (B .and (v 40) (l (2 ^ 23 - 1)))),
  .set 49 (.sel (v 47) (B .sub (v 47) (l 1)) (l 0)),
  .set 24 (v 48), .set 25 (l 0), Whole.highest 5,
  .set 50 (B .shl (v 48) (B .sub (l 52) (v 25))),
  .set 51 (B .div (v 50) (v 45)),
  .set 52 (B .mod (v 50) (v 45))]

/-- ten more bits of the quotient -/
def rnd : Stm := .seq (.set 51 (B .add (B .shl (v 51) (l 10)) (B .div (B .shl (v 52) (l 10)) (v 45))))
  (.set 52 (B .mod (B .shl (v 52) (l 10)) (v 45)))

def rounds : ℕ → Stm
  | 0 => .skip
  | k + 1 => .seq rnd (rounds k)

/-- the quotient Q = A' 2^60 / T (v51), rest R (v52): rounded to fp64 (v55) -/
def stageQ : Stm := sq [
  .set 53 (B .shr (v 51) (l 60)),
  .set 55 (B .add (B .add (B .shl (B .sub (B .add (B .add (B .add (v 53) (v 49)) (v 25)) (l 1894)) (v 46)) (l 52))
    (B .shr (v 51) (B .add (l 7) (v 53)))) (MN.up (v 51) (B .add (l 7) (v 53)) (v 52)))]

/-- fp64 (v55) to bf16 (v59) -/
def stageC : Stm := sq [
  .set 56 (B .or (B .and (v 55) (l (2 ^ 52 - 1))) (l (2 ^ 52))),
  .set 57 (B .sub (B .shr (v 55) (l 52)) (l 1)),
  .set 58 (.sel (B .lt (v 57) (l 896)) (B .sub (l 941) (v 57)) (l 45)),
  .set 59 (B .add (B .add (B .shl (B .sub (B .add (v 58) (v 57)) (l 941)) (l 7)) (B .shr (v 56) (v 58))) (MN.up (v 56) (v 58) (l 0))),
  .set 59 (.sel (B .lt (v 59) (l 32640)) (v 59) (l 32640))]

/-- m a NaN or +inf: 0x7fc0; m = -inf: 0; e or t outside the range: the flag 0xffff; e = 0: 0; else the bf16 number -/
def lastW : Stm :=
  .set 60 (.sel (B .eq (B .and (B .shr (v 39) (l 23)) (l 255)) (l 255))
    (.sel (B .or (B .lt (l 0) (B .and (v 39) (l (2 ^ 23 - 1)))) (B .eq (B .shr (v 39) (l 31)) (l 0))) (l 0x7fc0) (l 0))
    (.sel (B .or (B .lt (l 0x3f800000) (v 40)) (B .or (B .lt (B .shr (v 44) (l 52)) (l 1023)) (B .lt (l 1063) (B .shr (v 44) (l 52)))))
      (l 0xffff) (.sel (v 48) (v 59) (l 0))))

def finW : Stm := sq [stageU, rounds 6, stageQ, stageC, lastW]

/-- **(b), the weight** -/
def progW : Prog := ⟨1, bodyW, finW, v 60⟩

end One.G.SM
