import One.Core

/-!
# The plan "whole sum"

Every product is put at its place in a sum that is wide enough for all of them; one rounding at the end.
The sum is kept in `N` boxes of `2^β` bits each, in words of `W` bits (two's complement, carries left in the word).
One plan, three choices of sizes: 18 boxes of 32 bits in words of 64 (C, CUDA, HIP), 68 boxes of 8 bits in words of 32
(whole numbers for a TPU), one box in a word of 544 bits (circuit).
-/

namespace One

infixl:65 " +' " => Exp.bin Op.add
infixl:65 " -' " => Exp.bin Op.sub
infixl:70 " *' " => Exp.bin Op.mul
infixl:60 " <<' " => Exp.bin Op.shl
infixl:60 " >>' " => Exp.bin Op.shr
infixl:58 " &' " => Exp.bin Op.and
infixl:54 " |' " => Exp.bin Op.or
infixl:56 " ^' " => Exp.bin Op.xor
infix:62 " <' " => Exp.bin Op.lt
infix:62 " =' " => Exp.bin Op.eq
infixr:50 " ;; " => Stm.seq
instance (n : ℕ) : OfNat Exp n := ⟨Exp.lit n⟩
instance : Coe ℕ Exp := ⟨Exp.lit⟩

/-- `W` bits in a word, `2^β` bits in a box, `N` boxes, a product touches `J` boxes -/
structure Sizes where
  W : ℕ
  β : ℕ
  N : ℕ
  J : ℕ

def Sizes.B (z : Sizes) : ℕ := 2 ^ z.β

def onC : Sizes := ⟨64, 5, 18, 2⟩
def onTPU : Sizes := ⟨32, 3, 68, 3⟩
def onCircuit : Sizes := ⟨544, 10, 1, 1⟩

namespace Whole

-- names of the variables; 0 and 1 are the operands
abbrev a : Exp := .var 0
abbrev b : Exp := .var 1
abbrev ea : Exp := .var 2       -- stored exponents
abbrev eb : Exp := .var 3
abbrev ma : Exp := .var 4       -- fractions with the leading one
abbrev mb : Exp := .var 5
abbrev e : Exp := .var 6        -- place of the product
abbrev s : Exp := .var 7        -- its sign
abbrev sp : Exp := .var 8       -- an operand is infinite or NaN
abbrev m : Exp := .var 9        -- the product, moved inside its first box
abbrev nan : Exp := .var 10     -- seen so far: a NaN, +infinity, -infinity
abbrev pinf : Exp := .var 11
abbrev ninf : Exp := .var 12

/-- the operands taken apart -/
def fields : Stm :=
  .set 2 ((a >>' 7) &' 255) ;; .set 3 ((b >>' 7) &' 255) ;;
  .set 4 ((a &' 127) +' .sel ea 128 0) ;; .set 5 ((b &' 127) +' .sel eb 128 0) ;;
  .set 6 ((.sel ea ea 1 +' .sel eb eb 1) -' 2) ;;
  .set 7 ((a ^' b) >>' 15) ;;
  .set 8 ((ea =' 255) |' (eb =' 255))

/-- what was seen of infinities and NaN -/
def flags : Stm :=
  .set 10 (nan |' (sp &' (((ea =' 255) &' ((128 : Exp) <' ma)) |' ((eb =' 255) &' ((128 : Exp) <' mb)) |' (ma =' 0) |' (mb =' 0)))) ;;
  .set 11 (pinf |' (sp &' (s ^' 1))) ;;
  .set 12 (ninf |' (sp &' s))

/-- piece `j` of the product into its box -/
def piece (z : Sizes) (j : ℕ) : Stm :=
  let at_ : Exp := (e >>' (z.β : Exp)) +' (j : Exp)
  let p : Exp := (m >>' ((j * z.B : ℕ) : Exp)) &' ((2 ^ z.B - 1 : ℕ) : Exp)
  .put at_ (.sel s (.box at_ -' p) (.box at_ +' p))

def pieces (z : Sizes) : ℕ → Stm
  | 0 => .skip
  | j + 1 => pieces z j ;; piece z j

def body (z : Sizes) : Stm :=
  fields ;; flags ;; .set 9 ((.sel sp 0 (ma *' mb)) <<' (e &' ((z.B - 1 : ℕ) : Exp))) ;; pieces z z.J

-- after the last product
abbrev i : Exp := .var 13
abbrev c : Exp := .var 14       -- carry
abbrev ng : Exp := .var 15      -- all ones if the sum is negative
abbrev t : Exp := .var 16
abbrev d : Exp := .var 17       -- the digit in box i
abbrev hi : Exp := .var 18      -- highest digit that is not 0, the one below it, whether anything is below that, its place
abbrev lo : Exp := .var 19
abbrev st : Exp := .var 20
abbrev at' : Exp := .var 21
abbrev pr : Exp := .var 22      -- previous digit; anything below it
abbrev bl : Exp := .var 23
abbrev v : Exp := .var 24       -- the bits that are looked at, their place, the place of the smallest number's last bit
abbrev lg : Exp := .var 25
abbrev g : Exp := .var 26
abbrev p : Exp := .var 27
abbrev q : Exp := .var 28
abbrev u : Exp := .var 29
abbrev r : Exp := .var 30

/-- the digit of box i of ±sum, and the carry; the shift of a negative number is made from a shift of a number that is not -/
def digit (z : Sizes) : Stm :=
  .set 16 (((.box i ^' ng) -' ng) +' c) ;;
  .set 17 (t &' ((2 ^ z.B - 1 : ℕ) : Exp)) ;;
  .set 14 (((t +' ((2 ^ (z.W - 1) : ℕ) : Exp)) >>' (z.B : Exp)) -' ((2 ^ (z.W - 1 - z.B) : ℕ) : Exp))

/-- keep the two highest digits -/
def keep : Stm :=
  .set 18 (.sel d d hi) ;; .set 19 (.sel d pr lo) ;; .set 20 (.sel d bl st) ;; .set 21 (.sel d i at') ;;
  .set 23 (bl |' pr) ;; .set 22 d

/-- many boxes: the sign from a first walk, the digits of the size from a second -/
def topMany (z : Sizes) : Stm :=
  .set 14 0 ;; .set 15 0 ;; .loop 13 z.N (digit z) ;;
  .set 15 c ;; .set 14 0 ;; .loop 13 z.N (digit z ;; keep) ;;
  .set 24 ((hi <<' (z.B : Exp)) |' lo) ;;
  .set 21 (at' *' (z.B : Exp)) ;;
  .set 26 (.sel (at' <' ((133 + z.B : ℕ) : Exp)) (((133 + z.B : ℕ) : Exp) -' at') 0)

/-- one box -/
def topOne (z : Sizes) : Stm :=
  .set 15 ((0 : Exp) -' (.box 0 >>' ((z.W - 1 : ℕ) : Exp))) ;;
  .set 24 ((.box 0 ^' ng) -' ng) ;; .set 26 133

/-- place of the highest bit of v, by halving: j steps -/
def highest : ℕ → Stm
  | 0 => .skip
  | j + 1 => .set 25 (.sel (v >>' (lg +' ((2 ^ j : ℕ) : Exp))) (lg +' ((2 ^ j : ℕ) : Exp)) lg) ;; highest j

/-- cut at place p, half to even; infinity; the special answers -/
def round (P : ℕ) : Stm :=
  .set 27 (.sel ((lg +' 1) <' (g +' 8)) g (lg -' 7)) ;;
  .set 28 (v >>' p) ;;
  .set 29 (((v >>' (p -' 1)) &' 1) &' ((q &' 1) |' ((0 : Exp) <' ((v &' (((1 : Exp) <<' (p -' 1)) -' 1)) |' st)))) ;;
  .set 30 (((((p +' at') -' (P : Exp)) <<' 7) +' q) +' u) ;;
  .set 30 ((.sel (r <' 32640) r 32640) |' ((ng &' 1) <<' 15)) ;;
  .set 30 (.sel (nan |' (pinf &' ninf)) 32704 (.sel pinf 32640 (.sel ninf 65408 r)))

def fin (z : Sizes) : Stm :=
  if z.N = 1 then topOne z ;; highest 10 ;; round 133 else topMany z ;; highest 6 ;; round (133 + z.B)

end Whole

/-- **the plan** -/
def wholeSum (z : Sizes) : Prog := ⟨z.N, Whole.body z, Whole.fin z, Whole.r⟩

end One
