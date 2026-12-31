import One.GpuText

/-! Prints the CUDA and the HIP file, reads both back from the disk, and compares the trees. usage: lake env lean --run generate/PrintGpu.lean FOLDER -/

open One One.C One.Gpu

/-- The lines that are trusted. They differ between the makers; everything after them is the same, letter for letter. -/
def lines : List (String × String) := [
  ("answer.cu", "#include <cuda_runtime.h>\n#include <stdint.h>\ntypedef unsigned long long W;\n#define restrict __restrict__\n#define START(GRID, BLOCK, ...) if ((cells<<<(unsigned)(GRID), (unsigned)(BLOCK)>>>(__VA_ARGS__), cudaGetLastError()) != cudaSuccess) return 1\n#define FINISH (cudaDeviceSynchronize() != cudaSuccess)\nstatic __device__\n"),
  ("answer.hip", "#include <hip/hip_runtime.h>\n#include <stdint.h>\ntypedef unsigned long long W;\n#define restrict __restrict__\n#define START(GRID, BLOCK, ...) if ((cells<<<(unsigned)(GRID), (unsigned)(BLOCK)>>>(__VA_ARGS__), hipGetLastError()) != hipSuccess) return 1\n#define FINISH (hipDeviceSynchronize() != hipSuccess)\nstatic __device__\n")]

def main (a : List String) : IO UInt32 := do
  let dir := a.headD "."
  -- a smaller card can be asked for, to test the splitting: threads in a block, blocks in a launch
  let B := (a[1]?.bind String.toNat?).getD card.B
  let G := (a[2]?.bind String.toNat?).getD card.G
  if h : 0 < B ∧ 0 < G ∧ G * B < 2 ^ 32 then
    let c : Card := ⟨B, G, h.1, h.2.1, h.2.2⟩
    let f := String.ofList (letters theC); let g := String.ofList (gpuFile c).letters
    for (name, pre) in lines do
      let out := dir ++ "/" ++ name
      IO.FS.writeFile out (pre ++ f ++ "\n" ++ g)
      let t ← IO.FS.readFile out
      unless pre.isPrefixOf t do IO.eprintln "FAILED: the first lines"; return 1
      let r := t.toList.drop pre.length
      let n := f.length
      unless readBack (r.take n) = some theC ∧ readGpu (r.drop n) = some (gpuFile c) do IO.eprintln s!"FAILED: {name} does not give the trees"; return 1
      IO.println s!"READ BACK {name}: the same function, kernel and loop | {t.length} letters | blocks of {c.B} threads, at most {c.G} blocks"
    return 0
  else IO.eprintln "not a chip card: a launch would not stay below 2^32 threads"; return 1
