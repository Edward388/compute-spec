import One.CText
import One.G.SoftProg

/-! Prints generate_g/soft_thi.c, soft_tlo.c (the fp64 sum t of a row, high and low 32 bits, from `One.G.SM.progHi/progLo`)
and soft_w.c (the bf16 weight from e, t and the largest score, from `One.G.SM.progW`), reads each back from the disk and
compares the trees. Headings as the other printed files: answer(x, y, n).
usage: lake env lean --run One/G/PrintSoft.lean OUTDIR -/

open One One.C

def pre : String := "#include <stdint.h>\ntypedef uint64_t W;\n"

def one (dir name : String) (p : Prog) (tr : Sym) : IO Bool := do
  let out := dir ++ "/" ++ name
  unless p.fits 64 do IO.eprintln s!"{name}: the program does not fit"; return false
  let f := ofProg 64 p
  IO.FS.writeFile out (pre ++ String.ofList (lettersT .u32 tr f) ++ "\n")
  let t ← IO.FS.readFile out
  unless pre.isPrefixOf t do IO.eprintln s!"{name}: FAILED: the first two lines"; return false
  if readBackT .u32 tr (t.toList.drop pre.length) = some f then
    IO.println s!"{out}: READ BACK: the same tree | {t.length} letters | variables {f.vars} | boxes {f.boxes}"; return true
  else IO.println s!"{out}: FAILED: the file does not give the tree"; return false

def main (a : List String) : IO UInt32 := do
  let d := a.headD "."
  let a1 ← one d "soft_thi.c" One.G.SM.progHi .u32
  let a2 ← one d "soft_tlo.c" One.G.SM.progLo .u32
  let a3 ← one d "soft_w.c" One.G.SM.progW .u16
  return if a1 && a2 && a3 then 0 else 1
