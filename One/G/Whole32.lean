import One.Whole

/-!
# The plan "whole sum" for fp32 inputs

The same plan as `One.Whole`, for products of two fp32 numbers (24-bit mantissas, a product below 2^48), in words of 64 bits:
the product is kept as it is, and each of its three pieces of 32 bits is cut out with a shift to the right (the product moved up by
up to 31 places would not fit into 64 bits). The answer is rounded once, to fp32 (`f = 23`) or to bf16 (`f = 7`).
An exact zero is -0 when every product is a zero of negative sign (IEEE), else +0.
-/

namespace One.W32
open One One.Whole

-- two more variables: a product was seen; a product was seen that is not a zero of negative sign
abbrev any : Exp := .var 31
abbrev other : Exp := .var 32

/-- the operands taken apart: 8 bits of exponent, 23 of fraction -/
def fields : Stm :=
  .set 2 ((a >>' 23) &' 255) ;; .set 3 ((b >>' 23) &' 255) ;;
  .set 4 ((a &' 8388607) +' .sel ea 8388608 0) ;; .set 5 ((b &' 8388607) +' .sel eb 8388608 0) ;;
  .set 6 ((.sel ea ea 1 +' .sel eb eb 1) -' 2) ;;
  .set 7 ((a ^' b) >>' 31) ;;
  .set 8 ((ea =' 255) |' (eb =' 255))

/-- what was seen of infinities and NaN -/
def specials : Stm :=
  .set 10 (nan |' (sp &' (((ea =' 255) &' ((8388608 : Exp) <' ma)) |' ((eb =' 255) &' ((8388608 : Exp) <' mb)) |' (ma =' 0) |' (mb =' 0)))) ;;
  .set 11 (pinf |' (sp &' (s ^' 1))) ;;
  .set 12 (ninf |' (sp &' s))

/-- what was seen of zeros of negative sign -/
def zeros : Stm :=
  .set 31 1 ;;
  .set 32 (other |' sp |' (s ^' 1) |' (((0 : Exp) <' ma) &' ((0 : Exp) <' mb)))

def flags : Stm := specials ;; zeros

/-- bits `j·B .. j·B + B - 1` of the product moved up by `r = e mod B`; the product itself is in `m` -/
def part (z : Sizes) (j : ℕ) : Exp :=
  if j = 0 then (m <<' (e &' ((z.B - 1 : ℕ) : Exp))) &' ((2 ^ z.B - 1 : ℕ) : Exp)
  else (m >>' (((j * z.B : ℕ) : Exp) -' (e &' ((z.B - 1 : ℕ) : Exp)))) &' ((2 ^ z.B - 1 : ℕ) : Exp)

/-- piece `j` into its box -/
def piece (z : Sizes) (j : ℕ) : Stm :=
  let at_ : Exp := (e >>' (z.β : Exp)) +' (j : Exp)
  .put at_ (.sel s (.box at_ -' part z j) (.box at_ +' part z j))

def pieces (z : Sizes) : ℕ → Stm
  | 0 => .skip
  | j + 1 => pieces z j ;; piece z j

def body (z : Sizes) : Stm :=
  fields ;; flags ;; .set 9 (.sel sp 0 (ma *' mb)) ;; pieces z z.J

/-- many boxes: as `Whole.topMany`, with the smallest place `E + B` -/
def topMany (z : Sizes) (E : ℕ) : Stm :=
  .set 14 0 ;; .set 15 0 ;; .loop 13 z.N (digit z) ;;
  .set 15 c ;; .set 14 0 ;; .loop 13 z.N (digit z ;; keep) ;;
  .set 24 ((hi <<' (z.B : Exp)) |' lo) ;;
  .set 21 (at' *' (z.B : Exp)) ;;
  .set 26 (.sel (at' <' ((E + z.B : ℕ) : Exp)) (((E + z.B : ℕ) : Exp) -' at') 0)

/-- An output format: `f` bits of fraction, 8 of exponent, the sign at bit `f + 8`. -/
structure Fmt where
  f : ℕ
  E : ℕ       -- the smallest number of the format is 2^-E units of the sum (units 2^-298)

def Fmt.S (F : Fmt) : ℕ := F.f + 8
def Fmt.inf (F : Fmt) : ℕ := 255 * 2 ^ F.f
def Fmt.nan (F : Fmt) : ℕ := F.inf + 2 ^ (F.f - 1)
def Fmt.minf (F : Fmt) : ℕ := F.inf + 2 ^ F.S

def toF32 : Fmt := ⟨23, 149⟩
def toB16 : Fmt := ⟨7, 165⟩

/-- cut at place p, half to even; infinity; -0; the special answers -/
def round (F : Fmt) (P : ℕ) : Stm :=
  .set 27 (.sel ((lg +' 1) <' (g +' ((F.f + 1 : ℕ) : Exp))) g (lg -' (F.f : Exp))) ;;
  .set 28 (v >>' p) ;;
  .set 29 (((v >>' (p -' 1)) &' 1) &' ((q &' 1) |' ((0 : Exp) <' ((v &' (((1 : Exp) <<' (p -' 1)) -' 1)) |' st)))) ;;
  .set 30 (((((p +' at') -' (P : Exp)) <<' (F.f : Exp)) +' q) +' u) ;;
  .set 30 ((.sel (r <' (F.inf : Exp)) r (F.inf : Exp)) |' ((ng &' 1) <<' (F.S : Exp))) ;;
  .set 30 (.sel (any &' (other ^' 1)) (r |' ((2 ^ F.S : ℕ) : Exp)) r) ;;
  .set 30 (.sel (nan |' (pinf &' ninf)) (F.nan : Exp) (.sel pinf (F.inf : Exp) (.sel ninf (F.minf : Exp) r)))

def fin (z : Sizes) (F : Fmt) : Stm := topMany z F.E ;; highest 6 ;; round F (F.E + z.B)

/-- **the plan** -/
def wholeSum (z : Sizes) (F : Fmt) : Prog := ⟨z.N, body z, fin z F, r⟩

/-- 19 boxes of 32 bits in words of 64 bits; a product touches 3 boxes -/
def onC : Sizes := ⟨64, 5, 19, 3⟩

end One.W32
