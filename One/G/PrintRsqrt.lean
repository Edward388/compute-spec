import One.CText
import One.G.RsqrtProg

/-! Prints generate_g/rsqrt32.c from `One.G.RS.prog`, reads it back from the disk, and compares the trees.
The C function has the heading of the other printed files: answer(x, y, n); it reads x[0] only and is called with n = 1.
usage: lake env lean --run One/G/PrintRsqrt.lean OUTDIR -/

open One One.C

def pre : String := "#include <stdint.h>\ntypedef uint64_t W;\n"

def main (a : List String) : IO UInt32 := do
  let out := a.headD "." ++ "/rsqrt32.c"
  unless One.G.RS.prog.fits 64 do IO.eprintln "the program does not fit"; return 1
  let f := ofProg 64 One.G.RS.prog
  IO.FS.writeFile out (pre ++ String.ofList (lettersT .u32 .u32 f) ++ "\n")
  let t ← IO.FS.readFile out
  unless pre.isPrefixOf t do IO.eprintln "FAILED: the first two lines"; return 1
  if readBackT .u32 .u32 (t.toList.drop pre.length) = some f then
    IO.println s!"{out}: READ BACK: the same tree | {t.length} letters"; return 0
  else IO.println s!"{out}: FAILED: the file does not give the tree"; return 1
