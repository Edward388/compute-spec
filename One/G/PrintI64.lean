import One.CText
import One.G.I64

/-! Prints i64to32.c, reads it back from the disk, and compares the trees.
usage: lake env lean --run One/G/PrintI64.lean OUTDIR -/

open One One.C

def pre : String := "#include <stdint.h>\ntypedef uint64_t W;\n"

def main (a : List String) : IO UInt32 := do
  let d := a.headD "."
  let p := One.G.IT.prog
  unless p.fits 64 do IO.eprintln "the program does not fit"; return 1
  let f := ofProg 64 p
  let out := d ++ "/i64to32.c"
  IO.FS.writeFile out (pre ++ String.ofList (lettersT .u32 .u32 f) ++ "\n")
  let t ← IO.FS.readFile out
  unless pre.isPrefixOf t do IO.eprintln "FAILED: the first two lines"; return 1
  if readBackT .u32 .u32 (t.toList.drop pre.length) = some f then
    IO.println s!"{out}: READ BACK: the same tree | {(f.toksT .u32 .u32).length} words | {t.length} letters | variables {f.vars} | boxes {f.boxes}"; return 0
  else IO.println s!"{out}: FAILED: the file does not give the tree"; return 1
