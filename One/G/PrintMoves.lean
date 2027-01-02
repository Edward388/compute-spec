import One.CText
import One.G.Moves

/-! Prints neg16.c, b16to32.c and argmax32.c, reads each back from the disk, and compares the trees.
usage: lake env lean --run One/G/PrintMoves.lean OUTDIR -/

open One One.C One.G.Moves

def pre : String := "#include <stdint.h>\ntypedef uint64_t W;\n"

def one (out : String) (p : Prog) (ti tr : Sym) : IO Bool := do
  unless p.fits 64 do IO.eprintln "the program does not fit"; return false
  let f := ofProg 64 p
  IO.FS.writeFile out (pre ++ String.ofList (lettersT ti tr f) ++ "\n")
  let t ← IO.FS.readFile out
  unless pre.isPrefixOf t do IO.eprintln "FAILED: the first two lines"; return false
  if readBackT ti tr (t.toList.drop pre.length) = some f then
    IO.println s!"{out}: READ BACK: the same tree | {(f.toksT ti tr).length} words | {t.length} letters | variables {f.vars} | boxes {f.boxes}"; return true
  else IO.println s!"{out}: FAILED: the file does not give the tree"; return false

def main (a : List String) : IO UInt32 := do
  let d := a.headD "."
  let ok1 ← one (d ++ "/neg16.c") negP .u16 .u16
  let ok2 ← one (d ++ "/b16to32.c") widenP .u16 .u32
  let ok3 ← one (d ++ "/argmax32.c") argmaxP .u32 .u32
  return if ok1 && ok2 && ok3 then 0 else 1
