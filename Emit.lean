import KC.Circuit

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

abbrev M := StateM (Std.HashMap String String × Array String)
partial def V.emit : V → M String
  | .inp n _ => pure n
  | .op _ s [] => pure s
  | .op w s as => do
    let xs ← as.mapM V.emit
    let rhs := match s, xs with
      | "max", [a, b] => s!"({a} > {b}) ? {a} : {b}"
      | "mux", [c, a, b] => s!"({c} != 0) ? {a} : {b}"
      | s, [a, b] => s!"{a} {s} {b}"
      | s, _ => s
    let key := s!"{w}|{rhs}"
    let (m, ls) ← get
    match m[key]? with
    | some x => pure x
    | none =>
      let x := s!"t{m.size}"
      set (m.insert key x, ls.push s!"  wire [{w-1}:0] {x} = {rhs};")
      pure x

/-- Two operands per product. -/
def design {β} (o : Ops β) (p x : Nat) (g : Cfg) {n : Nat} (a b : Fin n → Num β) : Out β :=
  block o g fun i => prod o p x (a i) (b i)

def cfg (p x w c : Nat) : Cfg := { mw := 2 * p, ew := x + 1, w := w, c := c }

def verilog (name : String) (n p x w c : Nat) : String :=
  let inp (z : String) (i : Fin n) : Num V := ⟨.inp s!"{z}s{i}" 1, .inp s!"{z}m{i}" p, .inp s!"{z}e{i}" x⟩
  let g := cfg p x w c
  let r := design vOps p x g (inp "a") (inp "b")
  let go : M (List String) := [r.neg, r.mag, r.exp, r.lostPos, r.lostNeg].mapM V.emit
  let (outs, (_, ls)) := go.run ({}, #[])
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

def main (args : List String) : IO Unit := do
  match args with
  | "verilog" :: name :: rest => match rest.map String.toNat! with
    | [n, p, x, w, c] => IO.print (verilog name n p x w c)
    | _ => throw (IO.userError "usage")
  | "table" :: rest => match rest.map String.toNat! with
    | [n, p, x, w, c, lo, hi] => table n p x w c lo hi
    | _ => throw (IO.userError "usage")
  | _ => throw (IO.userError "usage")
