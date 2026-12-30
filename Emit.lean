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
abbrev M := StateM St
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
        modify fun st => { st with m := st.m.insert key x, ls := st.ls.push s!"  wire [{w-1}:0] {x} = {rhs};" }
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

/-- Whole units with clocked registers: inputs and state are registered, so every path is register to register.
`k` is the kind: plain, flag, loss, fixed, dual. For `fixed`, `w` is the full two's complement width. -/
def unitV (k name : String) (n p x w c ew J : Nat) : String :=
  let inp (z : String) (i : Fin n) : Num V := ⟨.inp s!"{z}s{i}" 1, .inp s!"{z}m{i}" p, .inp s!"{z}e{i}" x⟩
  let pr : Fin n → Num V := fun i => prod vOps p x (inp "a" i) (inp "b" i)
  let pl := fun i => place vOps w (2 * p) (pr i)
  let a : Acc V := ⟨.inp "rs" 1, .inp "rm" w, .inp "re" ew, .inp "rf" 1⟩
  let regs : List (String × Nat × V) := match k with
    | "loss" => let r := lossStep vOps w c ew J a.num (.inp "pm" 8, .inp "pe" ew) (.inp "nm" 8, .inp "ne" ew) pl
      [("rs", 1, r.1.s), ("rm", w, r.1.m), ("re", ew, r.1.e), ("pm", 8, r.2.1.1), ("pe", ew, r.2.1.2), ("nm", 8, r.2.2.1), ("ne", ew, r.2.2.2)]
    | "fixed" => [("rr", w, fixedStep vOps w (.inp "rr" w) pr)]
    | "dual" => [("rr", 2 + w + ew, dual vOps w c ew J (2 * p) (.inp "mode" 1) (.inp "rr" (2 + w + ew)) pr)]
    | _ => let r := step vOps w c ew J a pl
      [("rs", 1, r.s), ("rm", w, r.m), ("re", ew, r.e)] ++ if k == "flag" then [("rf", 1, r.flag)] else []
  let (outs, st) := ((regs.map (·.2.2)).mapM V.emit : M _).run {}
  let ins := (List.range n).flatMap (fun i => ["a", "b"].flatMap fun z => [(s!"{z}s{i}", 1), (s!"{z}m{i}", p), (s!"{z}e{i}", x)]) ++
    (if k == "dual" then [("mode", 1)] else [])
  let nl := "\n"
  s!"// Printed by Emit.lean: {k} n={n} p={p} exponent bits={x} w={w} c={c} register exponent bits={ew}; register bits={(regs.map (·.2.1)).sum}\n// SPDX-License-Identifier: Apache-2.0   Copyright 2026 Yoonsu Lee   https://github.com/Edward388/compute-spec\nmodule {name}(\n  input clk, input rst,\n" ++
    (",\n".intercalate (ins.map (fun (s, b) => s!"  input [{b-1}:0] i_{s}") ++ regs.map (fun (s, b, _) => s!"  output reg [{b-1}:0] {s}"))) ++ ");\n" ++
    nl.intercalate (ins.map fun (s, b) => s!"  reg [{b-1}:0] {s}; always @(posedge clk) {s} <= i_{s};") ++ nl ++ nl.intercalate st.ls.toList ++ nl ++
    nl.intercalate ((regs.zip outs).map fun ((s, b, _), v) => s!"  always @(posedge clk) {s} <= rst ? {b}'d0 : {v};") ++ "\nendmodule\n"

def main (args : List String) : IO Unit := do
  match args with
  | "verilog" :: name :: rest => match rest.map String.toNat! with
    | [n, p, x, w, c] => IO.print (verilog name n p x w c)
    | _ => throw (IO.userError "usage")
  | "unit" :: k :: name :: rest => match rest.map String.toNat! with
    | [n, p, x, w, c, ew, J] => IO.print (unitV k name n p x w c ew J)
    | _ => throw (IO.userError "usage: emit unit KIND NAME n p x w c ew J")
  | "table" :: rest => match rest.map String.toNat! with
    | [n, p, x, w, c, lo, hi] => table n p x w c lo hi
    | _ => throw (IO.userError "usage")
  | _ => throw (IO.userError "usage")
