import One.Whole
open One
/-! the plan run by Lean itself, on inputs from a file: K then K pairs then the expected bits, one case a line -/
def main (args : List String) : IO Unit := do
  let ls ← IO.FS.lines args[0]!
  let mut bad := #[0,0,0]; let mut n := 0
  for l in ls do
    let v := (l.splitOn " ").filterMap String.toNat? |>.toArray
    let K := v[0]!
    let x := fun k => BitVec.ofNat 16 v[1 + 2 * k]!
    let y := fun k => BitVec.ofNat 16 v[2 + 2 * k]!
    n := n + 1
    for (z, i) in [(onC, 0), (onTPU, 1), (onCircuit, 2)] do
      let r := (wholeSum z).answer z.W x y K
      if r.toNat ≠ v[1 + 2 * K]! then
        if bad[i]! < 3 then IO.println s!"sizes {i}: {l} got {r.toNat}"
        bad := bad.modify i (· + 1)
  IO.println s!"cases {n}, different: {bad}"
