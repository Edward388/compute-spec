import KC.Peak
import KC.Up
import KC.Out
import KC.Subnormal
import KC.Full
import KC.Grid
import KC.Cell
import KC.Tile
import KC.Restart
import KC.Whole
import KC.Check
import KC.Unit

/-!
Prints the circuit of `KC/Circuit.lean` as Verilog, and evaluates the same definition on numbers.
`vOps` is NOT covered by the proofs: that the printed text means what `natOps` says is checked by
comparing the two on all inputs (small formats) and by an equivalence checker (see design/).
Usage: emit verilog NAME n p x w c   |   emit table n p x w c   (table: one line per input, all inputs)
-/
open KC.Hw

inductive V where
  | inp (name : String) (w : Nat)
  | op (w : Nat) (sym : String) (args : List V)
deriving Inhabited

def V.width : V → Nat | .inp _ w => w | .op w _ _ => w
def bin (s : String) (w : Nat) (a b : V) : V := .op w s [a, b]
def vOps : Ops V where
  lit w n := .op w s!"{w}'d{n}" []
  add := bin "+"
  sub := bin "-"
  mul := bin "*"
  shl := bin "<<"
  shr := bin ">>"
  max := bin "max"
  mux w c a b := .op w "mux" [c, a, b]
  eq := bin "==" 1
  lt := bin "<" 1

/-- Printed lines, known expressions, and names of nodes already visited (by address: the expression is a graph
with much sharing, and walking it as a tree would take exponential time). -/
structure St where
  m : Std.HashMap String String := {}
  ls : Array String := #[]
  seen : Std.HashMap USize String := {}
  keep : Array V := #[]
  ref : Bool := false
abbrev M := StateM St

/-- The reference text of a gate for the equivalence check: `natOps` written out, with every operand first copied to a wire
of its own width, sums and products computed without truncation and only then reduced, and shifts written as a choice between
constant shifts. Nothing relies on Verilog's rules for the width of an expression. -/
def refLine (x : String) (w : Nat) (s : String) (as : List V) (xs : List String) : String :=
  let ws := as.map V.width
  let nm := (List.range as.length).map fun i => s!"{x}_{i}"
  let decl := String.join ((nm.zip (ws.zip xs)).map fun (a, b, v) => s!"  wire [{b-1}:0] {a} = {v};\n")
  let W := (ws.foldl max w) + 1
  let ext (k : Nat) (i : Nat) := s!"\{\{{k - ws.getD i 0}\{1'b0}}, {nm.getD i ""}}"
  let wide (k : Nat) (f : String) := s!"  wire [{k-1}:0] {x}_w = {f};\n  wire [{w-1}:0] {x} = {x}_w[{w-1}:0];"
  let one (c : String) := s!"  wire {x}_b = {c};\n  wire [{w-1}:0] {x} = {x}_b;"
  let bw := ws.getD 1 1
  let aw := ws.getD 0 1
  let cases (n : Nat) (dir : String) := " | ".intercalate ((List.range n).filterMap fun k =>
    if k < 2 ^ bw then some s!"(({nm.getD 1 ""} == {bw}'d{k}) ? ({ext (aw + w + 1) 0} {dir} {k}) : {aw + w + 1}'d0)" else none)
  decl ++ match s with
    | "+" => wide W s!"{ext W 0} + {ext W 1}"
    | "-" => wide (W + 1) (s!"{ext (W+1) 0} + ({W+1}'d{2 ^ w} - ({ext (W+1) 1} & {W+1}'d{2 ^ w - 1}))")
    | "*" => wide (aw + bw + w) s!"{ext (aw + bw + w) 0} * {ext (aw + bw + w) 1}"
    | "<<" => wide (aw + w + 1) (cases w "<<")
    | ">>" => wide (aw + w + 1) (cases aw ">>")
    | "max" => wide W s!"({ext W 0} > {ext W 1}) ? {ext W 0} : {ext W 1}"
    | "mux" => wide W s!"({nm.getD 0 ""} == {aw}'d0) ? {ext W 2} : {ext W 1}"
    | "==" => one s!"{ext W 0} == {ext W 1}"
    | _ => one s!"{ext W 0} < {ext W 1}"
unsafe def V.emitU (v : V) : M String := do
  let a := ptrAddrUnsafe v
  if let some x := (← get).seen[a]? then return x
  let x ← match v with
    | .inp n _ => pure n
    | .op _ s [] => pure s
    | .op w s as => do
      let mut xs : List String := []
      for b in as do xs := xs ++ [← V.emitU b]
      let rhs := match s, xs with
        | "max", [a, b] => s!"({a} > {b}) ? {a} : {b}"
        | "mux", [c, a, b] => s!"({c} != 0) ? {a} : {b}"
        | s, [a, b] => s!"{a} {s} {b}"
        | s, _ => s
      let key := s!"{w}|{rhs}"
      match (← get).m[key]? with
      | some x => pure x
      | none =>
        let x := s!"t{(← get).m.size}"
        modify fun st => { st with m := st.m.insert key x, ls := st.ls.push (if st.ref then refLine x w s as xs else s!"  wire [{w-1}:0] {x} = {rhs};") }
        pure x
  modify fun st => { st with seen := st.seen.insert a x, keep := st.keep.push v }
  return x
@[implemented_by V.emitU] opaque V.emit (v : V) : M String

/-- Two operands per product. -/
def design {β} (o : Ops β) (p x : Nat) (g : Cfg) {n : Nat} (a b : Fin n → Num β) : Out β :=
  block o g fun i => prod o p x (a i) (b i)

def cfg (p x w c : Nat) : Cfg := { mw := 2 * p, ew := x + 1, w := w, c := c }

def verilog (name : String) (n p x w c : Nat) : String :=
  let inp (z : String) (i : Fin n) : Num V := ⟨.inp s!"{z}s{i}" 1, .inp s!"{z}m{i}" p, .inp s!"{z}e{i}" x⟩
  let g := cfg p x w c
  let r := design vOps p x g (inp "a") (inp "b")
  let go : M (List String) := [r.neg, r.mag, r.exp, r.lostPos, r.lostNeg].mapM V.emit
  let (outs, st) := go.run {}
  let ls := st.ls
  let ports := (List.range n).flatMap fun i => ["a", "b"].flatMap fun z =>
    [s!"  input {z}s{i}", s!"  input [{p-1}:0] {z}m{i}", s!"  input [{x-1}:0] {z}e{i}"]
  let ops := [("neg", 1), ("mag", w + c), ("exp", x + 1), ("lost_pos", 1), ("lost_neg", 1)]
  let oports := ops.map fun (s, k) => s!"  output [{k-1}:0] {s}"
  let asg := (ops.zip outs).map fun ((s, _), v) => s!"  assign {s} = {v};"
  s!"// Printed by Emit.lean from KC.Hw.block; n={n} products, p={p}, exponent bits={x}, window={w}, carry bits={c}\n// SPDX-License-Identifier: Apache-2.0   Copyright 2026 Yoonsu Lee   https://github.com/Edward388/compute-spec\nmodule {name}(\n" ++
    ",\n".intercalate (ports ++ oports) ++ ");\n" ++ "\n".intercalate (ls.toList ++ asg) ++ "\nendmodule\n"

/-- Input number `k` read as operands: a0 is the lowest `1+p+x` bits, then b0, a1, ... Each is e, m, s from low to high. -/
def decode (p x k j : Nat) : Num Nat :=
  let v := k / 2 ^ (j * (1 + p + x))
  ⟨v / 2 ^ (p + x) % 2, v / 2 ^ x % 2 ^ p, v % 2 ^ x⟩

def table (n p x w c lo hi : Nat) : IO Unit := do
  let out ← IO.getStdout
  let mut buf := ""
  for k in [lo:hi] do
    let r := design natOps p x (cfg p x w c) (fun i : Fin n => decode p x k (2 * i)) (fun i => decode p x k (2 * i + 1))
    buf := buf ++ s!"{(((r.neg * 2 ^ (w + c) + r.mag) * 2 ^ (x + 1) + r.exp) * 2 + r.lostPos) * 2 + r.lostNeg}\n"
    if buf.length > 100000 then out.putStr buf; buf := ""
  out.putStr buf

/-- Registers of each kind, first one at the top of the packed word. The ONLY place where register widths are written.
`next` gives their next values in the same order; the printers refuse to print if a width differs from the width of the Lean expression. -/
def fields (k : String) (w ew : Nat) : List (String × Nat) := match k with
  | "loss" => [("rs", 1), ("rm", w), ("re", ew), ("pm", 8), ("pe", ew), ("nm", 8), ("ne", ew)]
  | "fixed" => [("rr", w)]
  | "dual" => [("rr", 2 + w + ew)]
  | "plain" => [("rs", 1), ("rm", w), ("re", ew)]
  | "peak" => [("rs", 1), ("rm", w), ("re", ew), ("rk", ew), ("rf", 1)]
  | "upx" | "upx+sub" | "upc" | "upc+sub" => [("rs", 1), ("rm", w), ("re", ew), ("rf", 1), ("rp", 1)]
  | _ => [("rs", 1), ("rm", w), ("re", ew), ("rf", 1)]

/-- One step, for printing (`vOps`) and for computing (`natOps`) alike. -/
def next {β} (o : Ops β) (k : String) (w c ew J mw : Nat) {n : Nat} (mode : β) (reg : String → β) (pr : Fin n → Num β) : List β :=
  let pl := fun i => place o w mw (pr i)
  match k with
  | "loss" => let r := lossStep o w c ew J ⟨reg "rs", reg "rm", reg "re"⟩ (reg "pm", reg "pe") (reg "nm", reg "ne") pl
    [r.1.s, r.1.m, r.1.e, r.2.1.1, r.2.1.2, r.2.2.1, r.2.2.2]
  | "fixed" => [fixedStep o w (reg "rr") pr]
  | "dual" => [dual o w c ew J mw mode (reg "rr") pr]
  | "peak" => let r := peakStep o w c ew J ⟨reg "rs", reg "rm", reg "re", reg "rf"⟩ (reg "rk") pl   -- largest scale kept (KC/Peak.lean)
    [r.1.s, r.1.m, r.1.e, r.2, r.1.flag]
  | "up" => let r := upStep o w c ew (J + 1) J ⟨reg "rs", reg "rm", reg "re", reg "rf"⟩ pl   -- scale only moves up (KC/Up.lean); J+1 bits for a shift of at most c
    [r.s, r.m, r.e, r.flag]
  | _ => let r := step o w c ew J ⟨reg "rs", reg "rm", reg "re", if k == "plain" then o.lit 1 0 else reg "rf"⟩ pl
    [r.s, r.m, r.e] ++ if k == "plain" then [] else [r.flag]

def nextV (k : String) (w c ew J mw : Nat) {n : Nat} (pr : Fin n → Num V) : List (String × Nat × V) :=
  let f := fields k w ew
  let v := next vOps k w c ew J mw (.inp "mode" 1) (fun s => .inp s ((f.lookup s).getD 0)) pr
  if f.map (·.2) == v.map V.width then (f.zip v).map fun ((s, b), x) => (s, b, x)
  else panic! s!"register widths {f} differ from expression widths {v.map V.width}"

/-- Whole units with clocked registers: inputs and state are registered, so every path is register to register.
`k` is the kind: plain, flag, loss, fixed, dual. For `fixed`, `w` is the full two's complement width. -/
-- `accOnly`: the products come in from outside, so the multipliers are not part of the module.
def unitV (accOnly : Bool) (k name : String) (n p x w c ew J : Nat) : String :=
  let inp (z : String) (i : Fin n) : Num V := ⟨.inp s!"{z}s{i}" 1, .inp s!"{z}m{i}" p, .inp s!"{z}e{i}" x⟩
  let pr : Fin n → Num V := fun i => if accOnly then ⟨.inp s!"xs{i}" 1, .inp s!"xm{i}" (2 * p), .inp s!"xe{i}" (x + 1)⟩
    else prod vOps p x (inp "a" i) (inp "b" i)
  let regs := nextV k w c ew J (2 * p) pr
  let (outs, st) := ((regs.map (·.2.2)).mapM V.emit : M _).run {}
  let ins := (if accOnly then (List.range n).flatMap fun i => [(s!"xs{i}", 1), (s!"xm{i}", 2 * p), (s!"xe{i}", x + 1)] else
    (List.range n).flatMap fun i => ["a", "b"].flatMap fun z => [(s!"{z}s{i}", 1), (s!"{z}m{i}", p), (s!"{z}e{i}", x)]) ++
    (if k == "dual" then [("mode", 1)] else [])
  let nl := "\n"
  s!"// Printed by Emit.lean: {k} n={n} p={p} exponent bits={x} w={w} c={c} register exponent bits={ew}; register bits={(regs.map (·.2.1)).sum}\n// SPDX-License-Identifier: Apache-2.0   Copyright 2026 Yoonsu Lee   https://github.com/Edward388/compute-spec\nmodule {name}(\n  input clk, input rst,\n" ++
    (",\n".intercalate (ins.map (fun (s, b) => s!"  input [{b-1}:0] i_{s}") ++ regs.map (fun (s, b, _) => s!"  output reg [{b-1}:0] {s}"))) ++ ");\n" ++
    nl.intercalate (ins.map fun (s, b) => s!"  reg [{b-1}:0] {s}; always @(posedge clk) {s} <= i_{s};") ++ nl ++ nl.intercalate st.ls.toList ++ nl ++
    nl.intercalate ((regs.zip outs).map fun ((s, b, _), v) => s!"  always @(posedge clk) {s} <= rst ? {b}'d0 : {v};") ++ "\nendmodule\n"

/-- One part of the unit alone, between registers, to see where the area goes. The inputs of a part are the outputs of
the part before it, so logic that two parts share is counted twice and simplification across parts is not seen. -/
def partV (k name : String) (n p x w c ew J : Nat) : String :=
  let g : Cfg := ⟨w, ew, w, c⟩
  let pl : Fin n → Num V := fun i => place vOps w (2 * p) ⟨.inp s!"xs{i}" 1, .inp s!"xm{i}" (2 * p), .inp s!"xe{i}" (x + 1)⟩
  let u : Fin (n + 1) → Num V := Fin.cons ⟨.inp "rs" 1, .inp "rm" w, .inp "re" ew⟩ pl
  let xin := (List.range n).flatMap fun i => [(s!"xs{i}", 1), (s!"xm{i}", 2 * p), (s!"xe{i}", x + 1)]
  let st := [("rs", 1), ("rm", w), ("re", ew)]
  let ab := (List.range n).flatMap fun i => ["a", "b"].flatMap fun z => [(s!"{z}s{i}", 1), (s!"{z}m{i}", p), (s!"{z}e{i}", x)]
  let ds := (List.range (n + 1)).map fun i => (s!"d{i}", ew)
  let sg := (List.range (n + 1)).map fun i => (s!"s{i}", 1)
  let ks := (List.range (n + 1)).map fun i => (s!"k{i}", w)
  let sm (f : Fin (n + 1) → V) := fold (n + 1) f (vOps.add (w + c)) (vOps.lit (w + c) 0)
  let P := sm fun i => vOps.mux w (.inp s!"s{i}" 1) (vOps.lit w 0) (.inp s!"k{i}" w)
  let N := sm fun i => vOps.mux w (.inp s!"s{i}" 1) (.inp s!"k{i}" w) (vOps.lit w 0)
  let lo : Fin (n + 1) → V := fun i => orAll vOps fun b : Fin w => vOps.mux 1 (vOps.shr 1 (u i).m (vOps.lit 32 b))
    (vOps.lt (vOps.lit 32 b) (.inp s!"d{i}" ew)) (vOps.lit 1 0)
  let cnt := fold (n + 1) (fun i => vOps.mux 1 (u i).s (vOps.lit 1 0) (.inp s!"l{i}" 1)) (vOps.add 5) (vOps.lit 5 0)
  let L := lossAdd vOps ew (.inp "lm" 8, .inp "le" ew) cnt (.inp "tp" ew) (.inp "q" 1) (.inp "e2" ew)
  let z := renorm vOps w c ew J (.inp "mag" (w + c)) (.inp "tp" ew)
  let (ins, outs) : List (String × Nat) × List (Nat × V) := match k with
    | "mul" => (ab, (List.finRange n).flatMap fun i => let q := prod vOps p x ⟨.inp s!"as{i}" 1, .inp s!"am{i}" p, .inp s!"ae{i}" x⟩ ⟨.inp s!"bs{i}" 1, .inp s!"bm{i}" p, .inp s!"be{i}" x⟩
        [(1, q.s), (2 * p, q.m), (x + 1, q.e)])
    | "scale" => (xin ++ st, (ew, top vOps g u) :: (List.finRange (n + 1)).map fun i => (ew, dist vOps g u i))
    | "shift" => (xin ++ st ++ ds, (List.finRange (n + 1)).map fun i => (w, vOps.shr w (wide vOps g u i) (.inp s!"d{i}" ew)))
    | "add" => (sg ++ ks, [(1, vOps.lt P N), (w + c, vOps.mux (w + c) (vOps.lt P N) (vOps.sub (w + c) N P) (vOps.sub (w + c) P N))])
    | "norm" => ([("mag", w + c), ("tp", ew)], [(w, z.1), (ew, z.2.1), (1, z.2.2)])
    | "lost" => (xin ++ st ++ ds, (List.finRange (n + 1)).map fun i => (1, lo i))
    | _ => ((List.range (n + 1)).map (fun i => (s!"l{i}", 1)) ++ xin ++ st ++ [("lm", 8), ("le", ew), ("tp", ew), ("q", 1), ("e2", ew)], [(8, L.1), (ew, L.2)])
  let (names, str) := ((outs.map (·.2)).mapM V.emit : M _).run {}
  let nl := "\n"
  let on := (List.range outs.length).zip (outs.zip names)
  s!"// Part {k}\nmodule {name}(\n  input clk,\n" ++ ",\n".intercalate (ins.map (fun (s, b) => s!"  input [{b-1}:0] i_{s}") ++ on.map (fun (i, (b, _), _) => s!"  output reg [{b-1}:0] o{i}")) ++ ");\n" ++
    nl.intercalate (ins.map fun (s, b) => s!"  reg [{b-1}:0] {s}; always @(posedge clk) {s} <= i_{s};") ++ nl ++ nl.intercalate str.ls.toList ++ nl ++
    nl.intercalate (on.map fun (i, _, v) => s!"  always @(posedge clk) o{i} <= {v};") ++ "\nendmodule\n"

/-- The same step without clocked registers, one packed output, for the comparison with `utable`. -/
-- KIND+sub: operands are stored fields (fraction without the hidden bit), subnormal numbers read as they are (KC/Subnormal.lean).
-- KIND+zero: stored fields, subnormal numbers read as 0; only to compare the area.
def combV (ref : Bool) (kind name : String) (n p x w c ew J : Nat) : String :=
  let k := (kind.splitOn "+").headD kind
  let md := ((kind.splitOn "+").drop 1).headD ""
  let mb := if md == "" then p else p - 1
  let inp (z : String) (i : Fin n) : Num V :=
    let s : V := .inp s!"{z}s{i}" 1; let m : V := .inp s!"{z}m{i}" mb; let e : V := .inp s!"{z}e{i}" x
    if md == "sub" then operand vOps p x s e m
    else if md == "zero" then ⟨s, vOps.mux p (vOps.eq e (vOps.lit x 0)) (vOps.lit p 0) (vOps.add p m (vOps.lit p (2 ^ (p - 1)))), e⟩
    else ⟨s, m, e⟩
  let pr : Fin n → Num V := fun i => prod vOps p x (inp "a" i) (inp "b" i)
  let ins := (List.range n).flatMap (fun i => ["a", "b"].flatMap fun z => [(s!"{z}e{i}", x), (s!"{z}m{i}", mb), (s!"{z}s{i}", 1)])
  -- upx: the whole unit of KC/Full.lean, operands as stored, one more bit for infinity and NaN
  -- upc: the same with the input check of KC/Check.lean, subnormal numbers are refused instead of read
  let regs := if k == "upx" || k == "upc" then
      let rd (z : String) (i : Fin n) : V × V × V := (.inp s!"{z}s{i}" 1, .inp s!"{z}e{i}" x, .inp s!"{z}m{i}" (p - 1))
      let r := (if k == "upc" then checkStep vOps p x w c ew (J + 1) J else fullStep vOps p x w c ew (J + 1) J) (⟨.inp "rs" 1, .inp "rm" w, .inp "re" ew, .inp "rf" 1⟩, .inp "rp" 1) (fun i : Fin n => (rd "a" i, rd "b" i))
      let f := fields k w ew; let v := [r.1.s, r.1.m, r.1.e, r.1.flag, r.2]
      if f.map (·.2) == v.map V.width then (f.zip v).map fun ((s, b), y) => (s, b, y) else panic! "register widths"
    else nextV k w c ew J (2 * p) pr
  let st := (if k == "dual" then [("mode", 1)] else []) ++ regs.map fun (s, b, _) => (s, b)
  let outs := regs.map (·.2)
  let (names, str) := ((outs.map (·.2)).mapM V.emit : M _).run { ref := ref }
  let nl := "\n"
  s!"// Printed by Emit.lean: {k}, one step without registers, n={n} p={p} exponent bits={x} w={w} c={c} register exponent bits={ew} J={J}\nmodule {name}(\n" ++
    ",\n".intercalate ((ins ++ st).map (fun (s, b) => s!"  input [{b-1}:0] {s}") ++ [s!"  output [{(outs.map (·.1)).sum - 1}:0] out"]) ++ ");\n" ++ nl.intercalate str.ls.toList ++
    -- every field is first cut to its register width, so that the packed output has the stated layout
    String.join (((List.range outs.length).zip (outs.zip names)).map fun (i, (b, _), v) => s!"\n  wire [{b-1}:0] q{i} = {v};") ++
    "\n  assign out = {" ++ ", ".intercalate ((List.range outs.length).map fun i => s!"q{i}") ++ "};\nendmodule\n"

/-- One step computed by Lean. `q` packs the input: operands as in `decode`, above them the registers with the last field lowest.
The result packs the registers the same way. -/
def stepNat (kind : String) (n p x w c ew J q : Nat) : Nat :=
  let k := (kind.splitOn "+").headD kind
  let sub := ((kind.splitOn "+").drop 1).headD "" == "sub"
  let mb := if sub then p - 1 else p
  let rd := fun j => let u := decode mb x q j; if sub then operand natOps p x u.s u.e u.m else u
  let pr := fun i : Fin n => prod natOps p x (rd (2 * i)) (rd (2 * i + 1))
  let f := fields k w ew
  let v := q / 2 ^ (2 * n * (1 + mb + x))
  let vals := (f.foldr (fun (s, b) (r : List (String × Nat) × Nat) => ((s, r.2 % 2 ^ b) :: r.1, r.2 / 2 ^ b)) ([], v)).1
  let reg := fun s => (vals.lookup s).getD 0
  let out := if k == "upx" || k == "upc" then
      let rd := fun j => let u := decode mb x q j; (u.s, u.e, u.m)
      let r := (if k == "upc" then checkStep natOps p x w c ew (J + 1) J else fullStep natOps p x w c ew (J + 1) J) (⟨reg "rs", reg "rm", reg "re", reg "rf"⟩, reg "rp") (fun i : Fin n => (rd (2 * i), rd (2 * i + 1)))
      [r.1.s, r.1.m, r.1.e, r.1.flag, r.2]
    else next natOps k w c ew J (2 * p) 0 reg pr
  (f.zip out).foldl (fun a ((_, b), y) => a * 2 ^ b + y) 0

def utable (k : String) (n p x w c ew J lo hi : Nat) : IO Unit := do
  let out ← IO.getStdout
  let mut buf := ""
  for q in [lo:hi] do
    buf := buf ++ s!"{stepNat k n p x w c ew J q}\n"
    if buf.length > 100000 then out.putStr buf; buf := ""
  out.putStr buf

/-- Packed inputs in hexadecimal, one per line on standard input; one packed result per line. -/
partial def ulines (k : String) (n p x w c ew J : Nat) : IO Unit := do
  let h ← IO.getStdin
  let out ← IO.getStdout
  let rec go : IO Unit := do
    let l ← h.getLine
    if l.isEmpty then return
    let q := l.trimAscii.toString.foldl (fun a ch => a * 16 + (if ch.isDigit then ch.toNat - 48 else ch.toNat - 87)) 0
    out.putStrLn (String.ofList (Nat.toDigits 16 (stepNat k n p x w c ew J q)))
    go
  go

/-- KIND `ups`: the scale-only-up unit with subnormal results (KC/Subnormal.lean). -/
def outAny {β} (o : Ops β) (k : String) (w ew kb q x cb J off : Nat) (i : String → β) : List β :=
  if k == "ups" then outputS o w ew kb q x cb J off i else if k == "upx" then outputFull o w ew kb q x cb J off i else output o k w ew kb q x cb J off i
def outInsAny (k : String) (w ew kb : Nat) := outIns (if k == "ups" || k == "upx" then "up" else k) w ew kb ++ if k == "upx" then [("rp", 1)] else []

/-- The output circuit (KC/Out.lean), no registers. Outputs from the top: sign, exponent, fraction, and "not sure" (not for plain). -/
def outV (ref : Bool) (k name : String) (w ew kb q x cb J off : Nat) : String :=
  let ins := outInsAny k w ew kb
  let vs := outAny vOps k w ew kb q x cb J off (fun s => .inp s ((ins.lookup s).getD 0))
  let (names, str) := (vs.mapM V.emit : M _).run { ref := ref }
  let bs := vs.map V.width
  let nl := "\n"
  s!"// Printed by Emit.lean: output circuit for {k}, w={w} ew={ew} K bits={kb} q={q} x={x} off={off}\nmodule {name}(\n" ++
    ",\n".intercalate (ins.map (fun (s, b) => s!"  input [{b-1}:0] {s}") ++ [s!"  output [{bs.sum - 1}:0] out"]) ++ ");\n" ++ nl.intercalate str.ls.toList ++
    String.join (((List.range vs.length).zip (bs.zip names)).map fun (i, b, v) => s!"\n  wire [{b-1}:0] q{i} = {v};") ++
    "\n  assign out = {" ++ ", ".intercalate ((List.range vs.length).map fun i => s!"q{i}") ++ "};\nendmodule\n"

/-- The same circuit on numbers: packed inputs in hexadecimal (first input on top), one per line. -/
partial def outLines (k : String) (w ew kb q x cb J off : Nat) : IO Unit := do
  let h ← IO.getStdin
  let out ← IO.getStdout
  let ins := outInsAny k w ew kb
  let bs := (outAny vOps k w ew kb q x cb J off (fun s => .inp s ((ins.lookup s).getD 0))).map V.width
  let rec go : IO Unit := do
    let l ← h.getLine
    if l.isEmpty then return
    let v := l.trimAscii.toString.foldl (fun a ch => a * 16 + (if ch.isDigit then ch.toNat - 48 else ch.toNat - 87)) 0
    let vals := (ins.foldr (fun (s, b) (r : List (String × Nat) × Nat) => ((s, r.2 % 2 ^ b) :: r.1, r.2 / 2 ^ b)) ([], v)).1
    let r := outAny natOps k w ew kb q x cb J off (fun s => (vals.lookup s).getD 0)
    out.putStrLn (String.ofList (Nat.toDigits 16 ((bs.zip r).foldl (fun a (b, y) => a * 2 ^ b + y) 0)))
    go
  go

/-! The grid of KC/Grid.lean with the cells of KC/Cell.lean. Operands of a row or a column travel as one word of `n` stored numbers, number 0 lowest, each as sign, exponent, fraction from the top.
The word of a row has one bit more on top: the mark of the last step of a matrix. -/

/-- The wrapper: what `gridStep` connects. Every cell is one module `pe` (stage2/pipe.py) which holds its operand registers and shows them. -/
def gridV (name : String) (R C S n p x w ew : Nat) : String :=
  let b := n * (p + x)
  let sb := 3 + w + ew
  let cell := fun (i, j) =>
    let l := if j == 0 then s!"ia{i}" else s!"a{i}_{j-1}"
    let u := if i == 0 then s!"ib{j}" else s!"b{i-1}_{j}"
    let pins := (List.range n).flatMap fun k => [("a", l, s!"a{i}_{j}"), ("b", u, s!"b{i}_{j}")].flatMap fun (z, src, dst) =>
      let q := k * (p + x)
      [("m", q + p - 2, q), ("e", q + p - 1 + x - 1, q + p - 1), ("s", q + p + x - 1, q + p + x - 1)].flatMap fun (f, hi, lo) =>
        [s!".i_{z}{f}{k}({src}[{hi}:{lo}])", s!".o_{z}{f}{k}({dst}[{hi}:{lo}])"]
    s!"  wire [{b}:0] a{i}_{j}; wire [{b-1}:0] b{i}_{j};\n  pe c{i}_{j}(.clk(clk), .rst(rst), .i_last({l}[{b}]), .o_last(a{i}_{j}[{b}]), " ++ ", ".intercalate pins ++
      s!", .rs(r{i}_{j}[{sb-1}]), .rm(r{i}_{j}[{sb-2}:{ew+2}]), .re(r{i}_{j}[{ew+1}:2]), .rf(r{i}_{j}[1]), .rp(r{i}_{j}[0]), .held(h{i}_{j}));\n"
  let all := (List.range R).flatMap fun i => (List.range C).map fun j => (i, j)
  s!"// Printed by Emit.lean: gridStep (KC/Grid.lean) with heldStep (KC/Cell.lean), {R} x {C} cells, {S} stages, {n} products each\nmodule {name}(\n  input clk, input rst,\n" ++
    ",\n".intercalate ((List.range R).map (fun i => s!"  input [{b}:0] ia{i}") ++ (List.range C).map (fun j => s!"  input [{b-1}:0] ib{j}") ++
      all.flatMap fun (i, j) => [s!"  output [{sb-1}:0] r{i}_{j}", s!"  output [{S*sb-1}:0] h{i}_{j}"]) ++ ");\n" ++
    String.join (all.map cell) ++ "endmodule\n"

/-- The step counters of KC/Tile.lean: `S` numbers in turn, and the ones handed over (place 0 lowest). -/
def stepsV (S limit : Nat) : String :=
  let b := Nat.log2 (limit + 1) + 1
  let zero := s!"{b}'d0"
  let head := s!"// Printed by Emit.lean: counters (KC/Tile.lean), {S} in turn, limit {limit}\nmodule steps(input clk, input rst, input valid, input last, output [{b-1}:0] now, output [{S*b-1}:0] held);\n"
  let q := (List.range S).map fun k => s!"  reg [{b-1}:0] c{k};" ++ (if k == 0 then "" else s!" reg m{k};") ++ s!" reg [{b-1}:0] h{k};\n"
  let next := s!"  wire [{b-1}:0] up = (valid & (c0 <= {b}'d{limit})) ? c0 + {b}'d1 : c0;\n"
  let arr := if S == 1 then ("up", "last") else ("c1", "m1")
  let mid := (List.range S).filterMap fun k => if k == 0 then none else
    let (v, m) := if k + 1 == S then ("up", "last") else (s!"c{k+1}", s!"m{k+1}")
    some s!"  always @(posedge clk) c{k} <= rst ? {zero} : {v};\n  always @(posedge clk) m{k} <= rst ? 1'd0 : {m};\n"
  let hs := (List.range S).map fun k => s!"  always @(posedge clk) h{k} <= rst ? {zero} : {arr.2} ? {if k + 1 == S then arr.1 else s!"h{k+1}"} : h{k};\n"
  head ++ String.join q ++ next ++ s!"  always @(posedge clk) c0 <= (rst | {arr.2}) ? {zero} : {arr.1};\n" ++ String.join mid ++ String.join hs ++
    "  assign now = c0;\n  assign held = {" ++ ", ".intercalate ((List.range S).reverse.map fun k => s!"h{k}") ++ "};\nendmodule\n"

/-- The tile of KC/Restart.lean (`tileStep`, `done`): reset counter, gate, delays, step counters, line of marks, grid. All words of one clock come together; what stands on them in a clock that is not valid does not matter. -/
def tileV (R C S n p x w ew limit : Nat) : String :=
  let b := n * (p + x)
  let sb := 3 + w + ew
  let cb := S * (Nat.log2 (limit + 1) + 1)
  let F := R + C + S
  let fb := Nat.log2 F + 1
  let D := S + R + C - 1
  let line := fun (z : String) (i wd : Nat) (src : String) =>
    s!"  wire [{wd-1}:0] {z}{i}_0 = {src};\n" ++ String.join ((List.range i).map fun k => s!"  reg [{wd-1}:0] {z}{i}_{k+1}; always @(posedge clk) {z}{i}_{k+1} <= {z}{i}_{k};\n")
  let rows := (List.range R).map fun i => line "a" i (b + 1) (s!"\{on_last, wa{i} & " ++ s!"\{{b}\{on}}}")
  let cols := (List.range C).map fun j => line "b" j b (s!"wb{j} & " ++ s!"\{{b}\{on}}")
  let all := (List.range R).flatMap fun i => (List.range C).map fun j => (i, j)
  let outs := all.flatMap fun (i, j) => [(s!"r{i}_{j}", sb), (s!"h{i}_{j}", S * sb)]
  s!"// Printed by Emit.lean: tile16 (KC/Tile.lean), {R} x {C} cells, {S} stages, {n} products each, limit {limit}\nmodule tile(\n  input clk, input rst, input valid, input last,\n" ++
    ",\n".intercalate ((List.range R).map (fun i => s!"  input [{b-1}:0] wa{i}") ++ (List.range C).map (fun j => s!"  input [{b-1}:0] wb{j}") ++
      outs.map (fun (s, k) => s!"  output [{k-1}:0] {s}") ++ [s!"  output [{cb/S-1}:0] now", s!"  output [{cb-1}:0] count", s!"  output [{R*C-1}:0] done", "  output ready"]) ++ ");\n" ++
    s!"  reg [{fb-1}:0] fl; always @(posedge clk) fl <= rst ? {fb}'d{F} : (fl == {fb}'d0) ? {fb}'d0 : fl - {fb}'d1;\n  assign ready = ~rst & (fl == {fb}'d0); wire off = ~ready;\n" ++
    s!"  wire on = valid & ready; wire on_last = last & ready;\n  reg [{D-1}:0] dn; always @(posedge clk) dn <= \{dn[{D-2}:0], on_last};\n  assign done = \{" ++
    ", ".intercalate (all.reverse.map fun (i, j) => s!"dn[{S+i+j}]") ++ s!"} & \{{R*C}\{ready}};\n" ++ String.join rows ++ String.join cols ++
    "  steps t(.clk(clk), .rst(off), .valid(on), .last(on_last), .now(now), .held(count));\n  grid g(.clk(clk), .rst(off), " ++
    ", ".intercalate ((List.range R).map (fun i => s!".ia{i}(a{i}_{i})") ++ (List.range C).map (fun j => s!".ib{j}(b{j}_{j})") ++ outs.map fun (s, _) => s!".{s}({s})") ++ ");\nendmodule\n"

instance : Inhabited (Acc Nat) := ⟨⟨0, 0, 0, 0⟩⟩

/-- The tile computed by Lean, clock by clock. One line of hexadecimal words per clock: reset valid last wa0 .. wb0 .. ; in a clock with reset nothing comes in.
Answer: for every cell place 0 of the loop and the second register, then place 0 of the counters, the numbers handed over, `done` (cell 0 0 lowest) and `ready`; place 0 lowest. -/
partial def gridLines (R C S n p x w c ew J start limit : Nat) : IO Unit := do
  let h ← IO.getStdin
  let out ← IO.getStdout
  let hex := fun (l : String) => l.foldl (fun a ch => a * 16 + (if ch.isDigit then ch.toNat - 48 else ch.toNat - 87)) 0
  let init : Acc Nat × Nat := (⟨0, 0, start, 0⟩, 0)
  let cb := Nat.log2 (limit + 1) + 1
  let f : Acc Nat × Nat → Nat → Nat → Acc Nat × Nat := fun r u v =>
    fullStep natOps p x w c ew (J + 1) J r fun i : Fin n =>
      let rd := fun (q : Nat) => let z := q / 2 ^ (i.val * (p + x)); (z / 2 ^ (p + x - 1) % 2, z / 2 ^ (p - 1) % 2 ^ x, z % 2 ^ (p - 1))
      (rd u, rd v)
  let pack := fun (y : Acc Nat × Nat) => (((y.1.s * 2 ^ w + y.1.m) * 2 ^ ew + y.1.e) * 2 + y.1.flag) * 2 + y.2
  let str := fun (v : Nat) => String.ofList (Nat.toDigits 16 v)
  let rec go (g : Grid (Held (Acc Nat × Nat)) (Nat × Bool) Nat) (la : Nat → Nat → Nat × Bool) (lb : Nat → Nat → Nat) (ct : Held Nat) (dn : Nat) (fl : Nat) : IO Unit := do
    let l ← h.getLine
    if l.isEmpty then return
    let q := ((l.trimAscii.toString.splitOn " ").map hex).toArray
    let rst := q[0]! == 1
    let on := !rst && fl == 0
    let v := q[1]! == 1 && on
    let m := q[2]! == 1 && on
    let fl' := if rst then R + C + S else fl - 1
    let dn' := (dn * 2 + (if m then 1 else 0)) % 2 ^ (R + C + S)
    let rdy := !rst && fl' == 0
    let wa := fun i => (if v then q[i + 3]! else 0, m)
    let wb := fun j => if v then q[R + 3 + j]! else 0
    let ia := fun i => if i = 0 then wa i else la i (i - 1)
    let ib := fun j => if j = 0 then wb j else lb j (j - 1)
    let g' := if on then gridStep (heldStep S f init) ia ib g else gridReset (heldStart init) ia ib g
    let ct' := if on then heldStep S (fun n (x : Bool) (_ : Unit) => countTo limit n x) 0 ct (v, m) () else heldStart 0
    -- the same values, kept as numbers
    let la' := (Array.range R).map fun i => (Array.range R).map fun k => lineStep (wa i) (la i) k
    let lb' := (Array.range C).map fun j => (Array.range C).map fun k => lineStep (wb j) (lb j) k
    let a := (Array.range R).map fun i => (Array.range C).map fun j => g'.a i j
    let bb := (Array.range R).map fun i => (Array.range C).map fun j => g'.b i j
    let rh := (Array.range R).map fun i => (Array.range C).map fun j => let z := g'.c i j; ((Array.range S).map fun k => z.q k, (Array.range S).map fun k => z.h k)
    let r := rh.map fun u => u.map (·.1)
    let hh := rh.map fun u => u.map (·.2)
    let cq := (Array.range S).map fun k => ct'.q k
    let ch := (Array.range S).map fun k => ct'.h k
    let rr := fun (i j k : Nat) => let u := r[i]!; let w := u[j]!; w[k]!
    let hr := fun (i j k : Nat) => let u := hh[i]!; let w := u[j]!; w[k]!
    let two := fun {γ : Type} [Inhabited γ] (z : Array (Array γ)) (i j : Nat) => let u := z[i]!; u[j]!
    out.putStrLn (" ".intercalate (((List.range R).flatMap fun i => (List.range C).flatMap fun j =>
      [str (pack (rr i j 0).1), str ((List.range S).foldl (fun acc k => acc + pack (hr i j k) * 2 ^ (k * (3 + w + ew))) 0)]) ++
      [str (cq[0]!).1, str ((List.range S).foldl (fun acc k => acc + ch[k]! * 2 ^ (k * cb)) 0),
        str (((List.range R).flatMap fun i => (List.range C).map fun j => if rdy && dn' / 2 ^ (S + i + j) % 2 == 1 then 2 ^ (i * C + j) else 0).sum), if rdy then "1" else "0"]))
    go ⟨fun i j => two a i j, fun i j => two bb i j, fun i j => ⟨fun k => rr i j k, fun k => hr i j k⟩⟩ (fun i k => two la' i k) (fun j k => two lb' j k)
      ⟨fun k => cq[k]!, fun k => ch[k]!⟩ dn' fl'
  go ⟨fun _ _ => (0, false), fun _ _ => 0, fun _ _ => heldStart init⟩ (fun _ _ => (0, false)) (fun _ _ => 0) (heldStart 0) 0 0

/-- The registers around the tile of KC/Whole.lean (`unitStep`): line of the numbers of steps, `ctlStep`, output register, output circuit (module `answer`). `R C S` results, one per clock. -/
def wholeV (R C S n p x w ew limit : Nat) : String :=
  let b := n * (p + x)
  let sb := 3 + w + ew
  let tb := Nat.log2 (limit + 1) + 1
  let N := R * C * S
  let kb := Nat.log2 (2 * S + N) + 1
  let nb := max 1 (Nat.log2 (N - 1) + 1)
  let pb := Nat.log2 S + 1
  let all := (List.range R).flatMap fun i => (List.range C).map fun j => (i, j)
  let D := R + C - 1
  let pick := fun (wd : Nat) (src : Nat → Nat → Nat → String) => " |\n    ".intercalate (all.flatMap fun (i, j) => (List.range S).map fun s => s!"(\{{wd}\{at_{(i * C + j) * S + s}}} & {src i j s})")
  s!"// Printed by Emit.lean: unitStep (KC/Whole.lean), {R} x {C} cells, {S} stages, limit {limit}\nmodule whole(\n  input clk, input rst, input valid, input last,\n" ++
    String.join ((List.range R).map (fun i => s!"  input [{b-1}:0] wa{i},\n") ++ (List.range C).map (fun j => s!"  input [{b-1}:0] wb{j},\n")) ++
    s!"  output ready, output room, output reg o_v, output reg o_bad, output reg [7:0] o_q, output reg [{nb-1}:0] o_n, output reg [{tb-1}:0] o_T, output reg [{sb-1}:0] o_r, output [16:0] ans,\n" ++
    s!"  output reg [{pb-1}:0] ph, output reg [{kb-1}:0] cnt, output reg bad, output reg [7:0] q, output [{D*S*tb-1}:0] line);\n" ++
    String.join (all.map fun (i, j) => s!"  wire [{sb-1}:0] r{i}_{j}; wire [{S*sb-1}:0] h{i}_{j};\n") ++ s!"  wire [{tb-1}:0] now; wire [{S*tb-1}:0] count; wire [{R*C-1}:0] done;\n  tile t(.clk(clk), .rst(rst), .valid(valid), .last(last), " ++
    String.join ((List.range R).map (fun i => s!".wa{i}(wa{i}), ") ++ (List.range C).map (fun j => s!".wb{j}(wb{j}), ") ++ all.map fun (i, j) => s!".r{i}_{j}(r{i}_{j}), .h{i}_{j}(h{i}_{j}), ") ++
    ".now(now), .count(count), .done(done), .ready(ready));\n" ++
    String.join ((List.range D).map fun k => s!"  reg [{S*tb-1}:0] hc{k}; always @(posedge clk) hc{k} <= ready ? {if k == 0 then "count" else s!"hc{k-1}"} : {S*tb}'d0;\n") ++
    "  assign line = {" ++ ", ".intercalate ((List.range D).reverse.map fun k => s!"hc{k}") ++ "};\n" ++
    s!"  wire idle = (cnt == {kb}'d0); assign room = idle & ready;\n  wire wrong = idle ? (last & (ph != {pb}'d0)) : (cnt < {kb}'d{S}) ? ~last : last;\n" ++
    s!"  always @(posedge clk) ph <= (~ready | (ph == {pb}'d{S-1})) ? {pb}'d0 : ph + {pb}'d1;\n" ++
    s!"  always @(posedge clk) cnt <= ~ready ? {kb}'d0 : idle ? \{{kb-1}'d0, last} : (cnt == {kb}'d{2*S+N-1}) ? {kb}'d0 : cnt + {kb}'d1;\n" ++
    "  always @(posedge clk) bad <= ready & (bad | wrong);\n  always @(posedge clk) q <= ~ready ? 8'd0 : (idle & last) ? q + 8'd1 : q;\n" ++
    s!"  wire scan = (cnt >= {kb}'d{2*S}); wire [{kb-1}:0] n_ = scan ? cnt - {kb}'d{2*S} : {kb}'d0;\n" ++
    String.join ((List.range N).map fun k => s!"  wire at_{k} = (n_ == {kb}'d{k});\n") ++
    s!"  always @(posedge clk) o_r <= {pick sb fun i j s => s!"h{i}_{j}[{(s+1)*sb-1}:{s*sb}]"};\n  always @(posedge clk) o_T <= {pick tb fun i j s => s!"hc{i+j}[{(s+1)*tb-1}:{s*tb}]"};\n" ++
    s!"  always @(posedge clk) o_n <= n_[{nb-1}:0];\n  always @(posedge clk) o_bad <= bad;\n  always @(posedge clk) o_q <= q;\n  always @(posedge clk) o_v <= ready & scan;\n" ++
    s!"  wire [20:0] T_ = \{{21-tb}'d0, o_T};\n  answer a(.rs(o_r[{sb-1}]), .rm(o_r[{sb-2}:{ew+2}]), .re(o_r[{ew+1}:2]), .rf(o_r[1]), .K((T_ << 3) + (T_ << 1)), .rp(o_r[0] | (o_T > {tb}'d{limit}) | o_bad), .out(ans));\nendmodule\n"

/-- The registers of KC/Whole.lean around the tile, by Lean. One line per clock: the words of the wires, then the line that `tilelines` prints for the same clock.
Answer, all as they stand after the clock: ready room v bad q n T r ans ph cnt bad q line. -/
partial def wholeLines (R C S w ew limit : Nat) : IO Unit := do
  let h ← IO.getStdin
  let out ← IO.getStdout
  let hex := fun (l : String) => l.foldl (fun a ch => a * 16 + (if ch.isDigit then ch.toNat - 48 else ch.toNat - 87)) 0
  let sb := 3 + w + ew
  let tb := Nat.log2 (limit + 1) + 1
  let D := R + C - 1
  let str := fun (v : Nat) => String.ofList (Nat.toDigits 16 v)
  let rec go (held : Array Nat) (count fl : Nat) (hc : Array Nat) (c : Ctl) : IO Unit := do
    let l ← h.getLine
    if l.isEmpty then return
    let z := ((l.trimAscii.toString.splitOn " ").map hex).toArray
    let rst := z[0]! == 1
    let on := !rst && fl == 0
    let fl' := if rst then R + C + S else fl - 1
    let n := c.cnt - 2 * S
    let i := n / (C * S)
    let j := n / S % C
    let r := held[i * C + j]! / 2 ^ (n % S * sb) % 2 ^ sb
    let T := hc[i + j]! / 2 ^ (n % S * tb) % 2 ^ tb
    let v := on && decide (2 * S ≤ c.cnt)
    let hc' := (Array.range D).map fun k => if on then lineStep count (fun k => hc[k]!) k else 0
    let c' := if on then ctlStep S (R * (C * S)) (z[2]! == 1) c else ctlStart
    let rp := or1 natOps (or1 natOps (r % 2) (natOps.lt limit T)) (if c.bad then 1 else 0)
    let g := outputFull natOps w ew 21 8 8 6 5 3971 fun s => if s = "rp" then rp else regIn (⟨r / 2 ^ (sb - 1), r / 2 ^ (ew + 2) % 2 ^ w, r / 4 % 2 ^ ew, r / 2 % 2⟩ : Acc Nat) (fun _ => T * 10) s
    let ans := match g with
      | [s, e, f, u] => ((s * 256 + e) * 128 + f) * 2 + u
      | _ => 0
    let b := fun (x : Bool) => if x then "1" else "0"
    let rdy := !rst && fl' == 0
    out.putStrLn (" ".intercalate [b rdy, b (rdy && c'.cnt == 0), b v, b c.bad, str c.q, str n, str T, str r, str ans, str c'.ph, str c'.cnt, b c'.bad, str c'.q, str ((List.range D).foldl (fun a k => a + hc'[k]! * 2 ^ (k * (S * tb))) 0)])
    let base := 3 + R + C
    go ((Array.range (R * C)).map fun k => z[base + 2 * k + 1]!) z[base + 2 * (R * C) + 1]! fl' hc' c'
  go (Array.replicate (R * C) 0) 0 0 (Array.replicate D 0) ctlStart

def main (args : List String) : IO Unit := do
  match args with
  | "verilog" :: name :: rest => match rest.map String.toNat! with
    | [n, p, x, w, c] => IO.print (verilog name n p x w c)
    | _ => throw (IO.userError "usage")
  | "unit" :: k :: name :: rest => match rest.map String.toNat! with
    | [n, p, x, w, c, ew, J] => IO.print (unitV false k name n p x w c ew J)
    | _ => throw (IO.userError "usage: emit unit KIND NAME n p x w c ew J")
  | "acc" :: k :: name :: rest => match rest.map String.toNat! with
    | [n, p, x, w, c, ew, J] => IO.print (unitV true k name n p x w c ew J)
    | _ => throw (IO.userError "usage: emit acc KIND NAME n p x w c ew J")
  | "comb" :: k :: name :: rest => match rest.map String.toNat! with
    | [n, p, x, w, c, ew, J] => IO.print (combV false k name n p x w c ew J)
    | _ => throw (IO.userError "usage: emit comb KIND NAME n p x w c ew J")
  | "ref" :: k :: name :: rest => match rest.map String.toNat! with
    | [n, p, x, w, c, ew, J] => IO.print (combV true k name n p x w c ew J)
    | _ => throw (IO.userError "usage: emit ref KIND NAME n p x w c ew J")
  | "utable" :: k :: rest => match rest.map String.toNat! with
    | [n, p, x, w, c, ew, J, lo, hi] => utable k n p x w c ew J lo hi
    | _ => throw (IO.userError "usage: emit utable KIND n p x w c ew J lo hi")
  | "ulines" :: k :: rest => match rest.map String.toNat! with
    | [n, p, x, w, c, ew, J] => ulines k n p x w c ew J
    | _ => throw (IO.userError "usage: emit ulines KIND n p x w c ew J < inputs")
  | "fields" :: k :: rest => match rest.map String.toNat! with
    | [w, ew] => for (s, b) in fields k w ew do IO.println s!"{s} {b}"
    | _ => throw (IO.userError "usage: emit fields KIND w ew")
  | "out" :: k :: name :: rest => match rest.map String.toNat! with
    | [w, ew, kb, q, x, cb, J, off] => IO.print (outV false k name w ew kb q x cb J off)
    | _ => throw (IO.userError "usage: emit out KIND NAME w ew kb q x cb J off")
  | "outref" :: k :: name :: rest => match rest.map String.toNat! with
    | [w, ew, kb, q, x, cb, J, off] => IO.print (outV true k name w ew kb q x cb J off)
    | _ => throw (IO.userError "usage: emit outref KIND NAME w ew kb q x cb J off")
  | "outins" :: k :: rest => match rest.map String.toNat! with
    | [w, ew, kb] => for (s, b) in outInsAny k w ew kb do IO.println s!"{s} {b}"
    | _ => throw (IO.userError "usage: emit outins KIND w ew kb")
  | "outlines" :: k :: rest => match rest.map String.toNat! with
    | [w, ew, kb, q, x, cb, J, off] => outLines k w ew kb q x cb J off
    | _ => throw (IO.userError "usage: emit outlines KIND w ew kb q x cb J off")
  | "part" :: k :: name :: rest => match rest.map String.toNat! with
    | [n, p, x, w, c, ew, J] => IO.print (partV k name n p x w c ew J)
    | _ => throw (IO.userError "usage: emit part KIND NAME n p x w c ew J")
  | "grid" :: name :: rest => match rest.map String.toNat! with
    | [R, C, S, n, p, x, w, ew] => IO.print (gridV name R C S n p x w ew)
    | _ => throw (IO.userError "usage: emit grid NAME R C S n p x w ew")
  | "tile" :: rest => match rest.map String.toNat! with
    | [R, C, S, n, p, x, w, ew, limit] => IO.print (stepsV S limit ++ gridV "grid" R C S n p x w ew ++ tileV R C S n p x w ew limit)
    | _ => throw (IO.userError "usage: emit tile R C S n p x w ew limit")
  | "whole" :: rest => match rest.map String.toNat! with
    | [R, C, S, n, p, x, w, ew, limit] => IO.print (stepsV S limit ++ gridV "grid" R C S n p x w ew ++ tileV R C S n p x w ew limit ++ outV false "upx" "answer" w ew 21 8 8 6 5 3971 ++ wholeV R C S n p x w ew limit)
    | _ => throw (IO.userError "usage: emit whole R C S n p x w ew limit")
  | "wholelines" :: rest => match rest.map String.toNat! with
    | [R, C, S, w, ew, limit] => wholeLines R C S w ew limit
    | _ => throw (IO.userError "usage: emit wholelines R C S w ew limit < wires and tilelines")
  | "tilelines" :: rest => match rest.map String.toNat! with
    | [R, C, S, n, p, x, w, c, ew, J, start, limit] => gridLines R C S n p x w c ew J start limit
    | _ => throw (IO.userError "usage: emit tilelines R C S n p x w c ew J start limit < inputs")
  | "table" :: rest => match rest.map String.toNat! with
    | [n, p, x, w, c, lo, hi] => table n p x w c lo hi
    | _ => throw (IO.userError "usage")
  | _ => throw (IO.userError "usage")
