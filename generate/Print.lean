import One.CText
import One.WholeRight

/-! Prints the C file, reads the file back from the disk, and compares the trees. usage: lake env lean --run generate/Print.lean OUT.c -/

open One One.C

def pre : String := "#include <stdint.h>\ntypedef uint64_t W;\n"
def plan : Prog := wholeSum onC

def main (a : List String) : IO UInt32 := do
  let out := a.headD "answer.c"
  unless plan.fits 64 do IO.eprintln "the program does not fit"; return 1
  let f := ofProg 64 plan
  IO.FS.writeFile out (pre ++ String.ofList (letters f) ++ "\n")
  let t ← IO.FS.readFile out
  unless pre.isPrefixOf t do IO.eprintln "FAILED: the first two lines"; return 1
  let g := readBack (t.toList.drop pre.length)
  if g = some f then IO.println s!"READ BACK: the same tree | {f.toks.length} words | {t.length} letters | variables {f.vars} | boxes {f.boxes}"; return 0
  else IO.println "FAILED: the file does not give the tree"; return 1
