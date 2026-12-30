import KC.Circuit

/-!
# Circuits of the whole unit (definitions only)

* `step`: block after block into a register of sign, `w` significand bits, exponent and ONE flag.
* `fixedStep`: 8-bit formats on a fixed grid, two's complement.
* `dual`: both in one register of `1 + w + ew + 1` bits, chosen by a mode input.
* `lossStep`: for comparison only, two running error bounds instead of one flag.
Theorems: `Accum.lean` (`step`), `Fixed.lean` (`fixedStep`). `dual` and `lossStep` have no theorem yet.
-/

namespace KC.Hw

structure Acc (β : Type) where
  s : β
  m : β
  e : β
  flag : β

def Acc.num {β : Type} (a : Acc β) : Num β := ⟨a.s, a.m, a.e⟩

section
variable {β : Type} (o : Ops β)

def or1 (a b : β) : β := o.mux 1 a (o.lit 1 1) b

/-- Shift left by `2^j` if the top `2^j` bits are zero and the exponent allows it. -/
def stage (W ew j : ℕ) (r : β × β) : β × β :=
  let go := o.mux 1 (o.lt r.1 (o.lit W (2 ^ (W - 2 ^ j)))) (o.eq (o.lt r.2 (o.lit ew (2 ^ j))) (o.lit 1 0)) (o.lit 1 0)
  (o.mux W go (o.shl W r.1 (o.lit 32 (2 ^ j))) r.1, o.mux ew go (o.sub ew r.2 (o.lit ew (2 ^ j))) r.2)

def stages (W ew : ℕ) : ℕ → β × β → β × β
  | 0, r => stage o W ew 0 r
  | j + 1, r => stages W ew j (stage o W ew (j + 1) r)

/-- Bring the sum `mag * 2^e` back to `w` bits: result significand, exponent, and "bits were cut". -/
def renorm (w c ew J : ℕ) (mag e : β) : β × β × β :=
  let z := stages o (w + c) ew J (mag, o.add ew e (o.lit ew c))
  let m := o.shr w z.1 (o.lit 32 c)
  (m, z.2, o.eq (o.eq (o.shl (w + c) m (o.lit 32 c)) z.1) (o.lit 1 0))

/-- One step of the unit. Terms are given with their significand at the top of the window (`place`). -/
def step (w c ew J : ℕ) {n : ℕ} (a : Acc β) (t : Fin n → Num β) : Acc β :=
  let r := block o ⟨w, ew, w, c⟩ (Fin.cons a.num t : Fin (n + 1) → Num β)
  let z := renorm o w c ew J r.mag r.exp
  ⟨r.neg, z.1, z.2.1, or1 o a.flag (or1 o (or1 o r.lostPos r.lostNeg) z.2.2)⟩

/-- Move an `mw`-bit significand to the top of the window. -/
def place (w mw : ℕ) (x : Num β) : Num β := ⟨x.s, o.shl w x.m (o.lit 32 (w - mw)), x.e⟩
end

section
variable {β : Type} (o : Ops β) (W : ℕ)
/-- Two's complement of a term, moved to its place on the fixed grid. -/
def term (x : Num β) : β := o.mux W x.s (o.sub W (o.lit W 0) (o.shl W x.m x.e)) (o.shl W x.m x.e)
/-- Circuit of one step in 8-bit mode: accumulator plus `n` products. -/
def fixedStep {n : ℕ} (acc : β) (t : Fin n → Num β) : β := fold n (fun i => term o W (t i)) (o.add W) acc
end

/-- Product circuit for E4M3. -/
def mul8 {β : Type} (o : Ops β) (a b : Num β) : Num β := prod o 4 4 a b

section
variable {β : Type} (o : Ops β)

/-- One register for two modes, `W = 1 + w + ew + 1` bits. `mode = 0`: bf16, fields sign, significand, exponent, flag.
`mode ≠ 0`: E4M3, all `W` bits are one two's complement number in units of the smallest product; the 4-bit
significands sit in the UPPER half of the multiplier inputs, so `w ≥ 36` aligns every product without a cut.
In that mode the accumulator's place in the aligner holds a marker of exponent 28, which fixes the grid and adds 1. -/
def dual (w c ew J mw : ℕ) {n : ℕ} (mode reg : β) (t : Fin n → Num β) : β :=
  let W := 1 + w + ew + 1
  let a : Acc β := ⟨o.shr 1 reg (o.lit 32 (W - 1)), o.shr w reg (o.lit 32 (ew + 1)), o.shr ew reg (o.lit 32 1), o.shr 1 reg (o.lit 32 0)⟩
  let first : Num β := ⟨o.mux 1 mode (o.lit 1 0) a.s, o.mux w mode (o.lit w (2 ^ (w - 36))) a.m, o.mux ew mode (o.lit ew 28) a.e⟩
  let r := block o ⟨w, ew, w, c⟩ (Fin.cons first (fun i => place o w mw (t i)) : Fin (n + 1) → Num β)
  let z := renorm o w c ew J r.mag r.exp
  let fl := or1 o a.flag (or1 o (or1 o r.lostPos r.lostNeg) z.2.2)
  let packed := o.add W (o.shl W r.neg (o.lit 32 (W - 1))) (o.add W (o.shl W z.1 (o.lit 32 (ew + 1))) (o.add W (o.shl W z.2.1 (o.lit 32 1)) fl))
  let d := o.shr W r.mag (o.lit 32 (w - 36))
  let fixed := o.sub W (o.mux W r.neg (o.sub W reg d) (o.add W reg d)) (o.lit W 1)
  o.mux W mode fixed packed

/-- Shift right, rounding up. -/
def ceilShr (k : ℕ) (a d : β) : β :=
  let s := o.shr k a d
  o.add k s (o.eq (o.eq (o.shl k s d) a) (o.lit 1 0))

def halve (ew : ℕ) (r : β × β) : β × β :=
  let big := o.eq (o.lt r.1 (o.lit 10 256)) (o.lit 1 0)
  (o.mux 10 big (ceilShr o 10 r.1 (o.lit 32 1)) r.1, o.add ew r.2 big)

/-- `L + count * 2^top + q * 2^e2`, rounded up to 8 bits; the exponent of `L` is biased by 8. -/
def lossAdd (ew : ℕ) (L : β × β) (count top q e2 : β) : β × β :=
  let el := o.mux ew (o.eq L.1 (o.lit 8 0)) (o.lit ew 0) L.2
  let et := o.mux ew (o.eq count (o.lit 5 0)) (o.lit ew 0) (o.add ew top (o.lit ew 4))
  let eq' := o.mux ew q (o.add ew e2 (o.lit ew 1)) (o.lit ew 0)
  let E := o.max ew el (o.max ew et eq')
  let s := o.add 10 (ceilShr o 10 L.1 (o.sub ew E el)) (o.add 10 (ceilShr o 10 (o.shl 10 count (o.lit 32 4)) (o.sub ew E et))
    (ceilShr o 10 (o.shl 10 q (o.lit 32 7)) (o.sub ew E eq')))
  -- s is at most 255 + 31*16 + 128 = 879, so after three halvings at most 220: the cut to 8 bits drops zeros only
  let r := halve o ew (halve o ew (halve o ew (s, E)))
  (o.shr 8 r.1 (o.lit 32 0), r.2)

/-- For comparison: two loss registers (8 significand and `ew` exponent bits each), one per direction, no flag. -/
def lossStep (w c ew J : ℕ) {n : ℕ} (a : Num β) (P N : β × β) (t : Fin n → Num β) : Num β × (β × β) × (β × β) :=
  let g : Cfg := ⟨w, ew, w, c⟩
  let u : Fin (n + 1) → Num β := Fin.cons a t
  let r := block o g u
  let z := renorm o w c ew J r.mag r.exp
  let cnt := fun (v : Fin (n + 1) → β) => fold (n + 1) v (o.add 5) (o.lit 5 0)
  let cp := cnt fun i => o.mux 1 (u i).s (o.lit 1 0) (lost o g u i)
  let cn := cnt fun i => o.mux 1 (u i).s (lost o g u i) (o.lit 1 0)
  (⟨r.neg, z.1, z.2.1⟩, lossAdd o ew P cp r.exp (o.mux 1 r.neg (o.lit 1 0) z.2.2) z.2.1,
    lossAdd o ew N cn r.exp (o.mux 1 r.neg z.2.2 (o.lit 1 0)) z.2.1)
end

end KC.Hw
