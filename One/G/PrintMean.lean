import One.CText
import One.G.MeanProg

/-! Prints generate_g/mean32.c from `One.G.MN.prog`, reads it back from the disk, and compares the trees.
The C function has the heading of the other printed files: answer(x, y, n); y is not read.
usage: lake env lean --run One/G/PrintMean.lean OUTDIR -/

open One One.C

def pre : String := "#include <stdint.h>\ntypedef uint64_t W;\n"

def main (a : List String) : IO UInt32 := do
  let out := a.headD "." ++ "/mean32.c"
  unless One.G.MN.prog.fits 64 do IO.eprintln "the program does not fit"; return 1
  let f := ofProg 64 One.G.MN.prog
  IO.FS.writeFile out (pre ++ String.ofList (lettersT .u32 .u32 f) ++ "\n")
  let t ← IO.FS.readFile out
  unless pre.isPrefixOf t do IO.eprintln "FAILED: the first two lines"; return 1
  if readBackT .u32 .u32 (t.toList.drop pre.length) = some f then
    IO.println s!"{out}: READ BACK: the same tree | {t.length} letters | variables {f.vars} | boxes {f.boxes}"; return 0
  else IO.println s!"{out}: FAILED: the file does not give the tree"; return 1
