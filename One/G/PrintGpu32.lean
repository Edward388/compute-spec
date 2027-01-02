import One.GpuTextT
import One.G.Whole32
import One.G.Moves
import One.G.MeanProg
import One.G.RsqrtProg
import One.G.I64
import One.G.SiluProg
import One.G.TrigProg
import One.G.ExpProg
import One.G.SoftProg

/-! Prints, for every program of generate_g, a CUDA and a HIP file with the kernels it needs (generate_gpu32/NAME_rows.cu,
NAME_dot.cu and .hip), each = the trusted first lines of the maker + the letters of the C function (letter for letter those of
generate_g/NAME.c after its two first lines; checked here against the file) + the kernel and its launch loop. Each file is read
back from the disk: the function part must give the same tree, the rest the same kernel and loop (`readGpuT`).
usage: lake env lean --run One/G/PrintGpu32.lean OUTDIR GENERATE_G_DIR [B G] (B G: a smaller chip card, to test the splitting) -/

open One One.C One.Gpu

def pre : String := "#include <stdint.h>\ntypedef uint64_t W;\n"

/-- the trusted lines of each maker (as tests/OneGpu.lean) -/
def lines : List (String × String) := [
  ("cu", "#include <cuda_runtime.h>\n#include <stdint.h>\ntypedef unsigned long long W;\n#define restrict __restrict__\n#define START(GRID, BLOCK, ...) if ((cells<<<(unsigned)(GRID), (unsigned)(BLOCK)>>>(__VA_ARGS__), cudaGetLastError()) != cudaSuccess) return 1\n#define FINISH (cudaDeviceSynchronize() != cudaSuccess)\nstatic __device__\n"),
  ("hip", "#include <hip/hip_runtime.h>\n#include <stdint.h>\ntypedef unsigned long long W;\n#define restrict __restrict__\n#define START(GRID, BLOCK, ...) if ((cells<<<(unsigned)(GRID), (unsigned)(BLOCK)>>>(__VA_ARGS__), hipGetLastError()) != hipSuccess) return 1\n#define FINISH (hipDeviceSynchronize() != hipSuccess)\nstatic __device__\n")]

/-- name of the printed C file, program, input and answer types, and the kernels that the glue uses -/
def all : List (String × Prog × T × T × List (String × Kernel)) := [
  ("answer32_f32", W32.wholeSum W32.onC W32.toF32, .u32, .u32, [("rows", rowsKernel), ("dot", theKernel)]),
  ("answer32_b16", W32.wholeSum W32.onC W32.toB16, .u32, .u16, [("rows", rowsKernel), ("dot", theKernel)]),
  ("neg16", One.G.Moves.negP, .u16, .u16, [("rows", rowsKernel)]),
  ("b16to32", One.G.Moves.widenP, .u16, .u32, [("rows", rowsKernel)]),
  ("argmax32", One.G.Moves.argmaxP, .u32, .u32, [("rows", rowsKernel)]),
  ("mean32", One.G.MN.prog, .u32, .u32, [("rows", rowsKernel)]),
  ("rsqrt32", One.G.RS.prog, .u32, .u32, [("rows", rowsKernel)]),
  ("i64to32", One.G.IT.prog, .u32, .u32, [("rows", rowsKernel)]),
  ("silu16", One.G.SLP.prog, .u16, .u16, [("rows", rowsKernel)]),
  ("sin32", One.G.TRP.prog 0, .u32, .u32, [("rows", rowsKernel)]),
  ("cos32", One.G.TRP.prog 1, .u32, .u32, [("rows", rowsKernel)]),
  ("exp32", One.G.EX.prog, .u32, .u32, [("rows", rowsKernel)]),
  ("soft_thi", One.G.SM.progHi, .u32, .u32, [("rows", rowsKernel)]),
  ("soft_tlo", One.G.SM.progLo, .u32, .u32, [("rows", rowsKernel)]),
  ("soft_w", One.G.SM.progW, .u32, .u16, [("rows", rowsKernel)])]

def main (a : List String) : IO UInt32 := do
  let dir := a.headD "."
  let gdir := a.getD 1 "."
  let B := (a[2]?.bind String.toNat?).getD card.B
  let G := (a[3]?.bind String.toNat?).getD card.G
  if h : 0 < B ∧ 0 < G ∧ G * B < 2 ^ 32 then
    let c : Card := ⟨B, G, h.1, h.2.1, h.2.2⟩
    let mut bad := 0
    let mut n := 0
    for (name, p, ti, tr, ks) in all do
      unless p.fits 64 do IO.eprintln s!"{name}: the program does not fit"; bad := bad + 1; continue
      let f := ofProg 64 p
      let fs := String.ofList (lettersT ti.sym tr.sym f)
      let cpu ← IO.FS.readFile (gdir ++ "/" ++ name ++ ".c")
      unless cpu == pre ++ fs ++ "\n" do IO.eprintln s!"FAILED: {name}: the letters differ from {name}.c"; bad := bad + 1; continue
      for (kn, k) in ks do
        let g := gpuFileT ti tr k c
        for (ext, lp) in lines do
          let out := s!"{dir}/{name}_{kn}.{ext}"
          IO.FS.writeFile out (lp ++ fs ++ "\n" ++ String.ofList g.letters)
          let t ← IO.FS.readFile out
          unless lp.isPrefixOf t do IO.eprintln s!"FAILED: {out}: the first lines"; bad := bad + 1; continue
          let r := t.toList.drop lp.length
          if readBackT ti.sym tr.sym (r.take fs.length) = some f ∧ readGpuT ti tr (r.drop (fs.length + 1)) = some g then
            IO.println s!"READ BACK {name}_{kn}.{ext}: the same function as {name}.c, the same kernel and loop | {t.length} letters | blocks of {c.B} threads, at most {c.G} blocks"
            n := n + 1
          else IO.eprintln s!"FAILED: {out} does not give the trees"; bad := bad + 1
    IO.println s!"PRINTED {n} files, {bad} failed"
    return if bad == 0 then 0 else 1
  else IO.eprintln "not a chip card: a launch would not stay below 2^32 threads"; return 1
