import One.CText
import One.G.Whole32

/-! Prints the two C files for fp32 inputs (answer rounded to fp32, and to bf16), reads each back from the disk, and compares the trees.
usage: lake env lean --run One/G/Print32.lean OUTDIR -/

open One One.C One.W32

def pre : String := "#include <stdint.h>\ntypedef uint64_t W;\n"

def one (out : String) (F : Fmt) (tr : Sym) : IO Bool := do
  let plan := wholeSum W32.onC F
  unless plan.fits 64 do IO.eprintln "the program does not fit"; return false
  let f := ofProg 64 plan
  IO.FS.writeFile out (pre ++ String.ofList (lettersT .u32 tr f) ++ "\n")
  let t ← IO.FS.readFile out
  unless pre.isPrefixOf t do IO.eprintln "FAILED: the first two lines"; return false
  if readBackT .u32 tr (t.toList.drop pre.length) = some f then
    IO.println s!"{out}: READ BACK: the same tree | {(f.toksT .u32 tr).length} words | {t.length} letters | variables {f.vars} | boxes {f.boxes}"; return true
  else IO.println s!"{out}: FAILED: the file does not give the tree"; return false

def main (a : List String) : IO UInt32 := do
  let d := a.headD "."
  let ok1 ← one (d ++ "/answer32_f32.c") toF32 .u32
  let ok2 ← one (d ++ "/answer32_b16.c") toB16 .u16
  return if ok1 && ok2 then 0 else 1
