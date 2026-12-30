import KC.Up

/-!
# From the register to a bf16 number, "decided" or "not sure"

`lo = m - err` and `hi = m + err` in units of the last place of the register; both are rounded to `q` bits, half to even, at the
place given by the leading one of `hi`. Decided if both give the same number, `lo > 0` and `lo` has its leading one at the same place as `hi`.
The rule and what is left out: `notes/output_rule.md`. No theorem about this circuit yet.
-/
namespace KC.Hw
variable {β : Type} (o : Ops β)

/-- Move the leading one of a `W`-bit number to the top; also how far it was moved. Steps of `2^J`, ..., 2, 1. -/
def lead (W cb : ℕ) : ℕ → β × β → β × β
  | 0, r => let go := o.lt r.1 (o.lit W (2 ^ (W - 1)))
    (o.mux W go (o.shl W r.1 (o.lit 32 1)) r.1, o.mux cb go (o.add cb r.2 (o.lit cb 1)) r.2)
  | j + 1, r => let go := o.lt r.1 (o.lit W (2 ^ (W - 2 ^ (j + 1))))
    lead W cb j (o.mux W go (o.shl W r.1 (o.lit 32 (2 ^ (j + 1)))) r.1, o.mux cb go (o.add cb r.2 (o.lit cb (2 ^ (j + 1)))) r.2)

/-- Round the top `q` bits of a `W`-bit number, half to even: `q+1` bits, because the result can be `2^q`. -/
def roundTop (W q : ℕ) (x : β) : β :=
  let top := o.shr (q + 1) x (o.lit 32 (W - q))
  let half := o.shr 1 x (o.lit 32 (W - q - 1))
  let rest := o.eq (o.eq (o.shl W x (o.lit 32 (q + 1))) (o.lit W 0)) (o.lit 1 0)
  o.add (q + 1) top (o.mux 1 half (or1 o rest (o.shr 1 x (o.lit 32 (W - q)))) (o.lit 1 0))

/-- Sign, `x` exponent bits, `q-1` fraction bits, "not sure". `w` register bits, `ew` exponent bits, `off`: the exponent field of a number
whose last place has weight `2^e` and whose leading one is at bit `W-1` is `e + off - moved`. `err` has `W` bits, `big`: the error is too large for the circuit.
`cert = false`: ordinary, no error, no "not sure". -/
def finish (cert : Bool) (W cb J q x ew off : ℕ) (s m e err big : β) : List β :=
  let hi := if cert then o.add W m err else m
  let r := lead o W cb J (hi, o.lit cb 0)
  let a := roundTop o W q r.1
  let up := o.shr 1 a (o.lit 32 q)
  let E := o.add (ew + 2) (o.sub (ew + 2) (o.add (ew + 2) e (o.lit (ew + 2) off)) r.2) up      -- exponent field, two's complement
  let zero := o.eq hi (o.lit W 0)
  let neg := o.shr 1 E (o.lit 32 (ew + 1))
  let low := or1 o neg (o.eq E (o.lit (ew + 2) 0))
  let inf := o.mux 1 neg (o.lit 1 0) (o.lt (o.lit (ew + 2) (2 ^ x - 2)) E)
  let fr := o.mux (q - 1) up (o.lit (q - 1) 0) (o.shr (q - 1) a (o.lit 32 0))
  let none := or1 o zero low
  let ex := o.mux x none (o.lit x 0) (o.mux x inf (o.lit x (2 ^ x - 1)) (o.shr x E (o.lit 32 0)))
  let f := o.mux (q - 1) (or1 o none inf) (o.lit (q - 1) 0) fr
  if cert then
    let lo := o.sub W m err
    let l := o.shl W lo r.2
    let b := roundTop o W q l
    let below := o.eq (o.shr 1 l (o.lit 32 (W - 1))) (o.lit 1 0)                  -- lo is below the power of two under hi: its own grid is finer, so equal roundings here would prove nothing
    let bad := or1 o (or1 o big below) (o.eq (o.lt err m) (o.lit 1 0))           -- lo <= 0
    let same := o.eq a b
    let exact0 := o.mux 1 (o.eq m (o.lit W 0)) (o.eq err (o.lit W 0)) (o.lit 1 0)
    [s, ex, f, o.mux 1 (o.mux 1 exact0 (o.eq big (o.lit 1 0)) (o.lit 1 0)) (o.lit 1 0) (or1 o (or1 o bad low) (o.eq same (o.lit 1 0)))]
  else [s, ex, f]

/-- The error in units of the last place of the register, and "too large". `K = T (n+2)` has `kb` bits. The scale of the register is the unit. -/
def errUp (W kb : ℕ) (K flag : β) : β × β := (o.mux W flag (o.shr W K (o.lit 32 0)) (o.lit W 0), o.lit 1 0)

/-- `K * 2^(M-e)`, `M` the larger of the kept scale and `e`. -/
def errPeak (W w kb ew : ℕ) (K e pk flag : β) : β × β :=
  let d := o.sub ew (o.max ew pk e) e
  let far := o.lt (o.lit ew (w - 1)) d
  let x := o.shl (W + kb) K d
  let big := o.mux 1 flag (or1 o far (o.eq (o.eq (o.shr kb x (o.lit 32 W)) (o.lit kb 0)) (o.lit 1 0))) (o.lit 1 0)
  (o.mux W flag (o.shr W x (o.lit 32 0)) (o.lit W 0), big)

/-- A bound given as `bm * 2^be`, `bm` of 8 bits: `bm * 2^(be-e)` rounded up to a whole unit (at most one unit too much). -/
def errGiven (W w ew : ℕ) (bm be e flag : β) : β × β :=
  let sh := o.sub (ew + 2) (o.add (ew + 2) be (o.lit (ew + 2) 8)) e            -- negative: less than one unit
  let neg := o.shr 1 sh (o.lit 32 (ew + 1))
  let far := o.mux 1 neg (o.lit 1 0) (o.lt (o.lit (ew + 2) (w + 7)) sh)
  let x := o.shl (W + 16) bm sh
  let v := o.add W (o.mux W neg (o.lit W 0) (o.shr W x (o.lit 32 8))) (o.lit W 1)
  let high := o.eq (o.eq (o.shr 8 x (o.lit 32 (W + 8))) (o.lit 8 0)) (o.lit 1 0)
  let big := o.mux 1 flag (or1 o (or1 o far (o.mux 1 neg (o.lit 1 0) high)) (o.eq v (o.lit W 0))) (o.lit 1 0)
  (o.mux W flag v (o.lit W 0), big)

/-- Inputs of the output circuit of each unit. -/
def outIns (k : String) (w ew kb : ℕ) : List (String × ℕ) :=
  [("rs", 1), ("rm", w), ("re", ew)] ++ match k with
  | "plain" => []
  | "peak" => [("rk", ew), ("rf", 1), ("K", kb)]
  | "up" => [("rf", 1), ("K", kb)]
  | _ => [("rf", 1), ("bm", 8), ("be", ew)]

/-- The output circuit of each unit. `off` as in `finish`, for `W = w+1` (`w` for plain). -/
def output (k : String) (w ew kb q x cb J off : ℕ) (i : String → β) : List β :=
  let W := if k = "plain" then w else w + 1
  let (err, big) := match k with
    | "plain" => (o.lit W 0, o.lit 1 0)
    | "peak" => errPeak o W w kb ew (i "K") (i "re") (i "rk") (i "rf")
    | "up" => errUp o W kb (i "K") (i "rf")
    | _ => errGiven o W w ew (i "bm") (i "be") (i "re") (i "rf")
  finish o (k != "plain") W cb J q x ew off (i "rs") (o.shr W (i "rm") (o.lit 32 0)) (i "re") err big
end KC.Hw
