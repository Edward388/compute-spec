import One.FastFile

/-! Prints the fast kernel for CUDA and HIP, reads both back from the disk, compares the trees. usage: lake env lean --run PrintFast.lean FOLDER [blocks in a launch] -/

open One One.C One.Gpu One.FastText

/-- The lines that are trusted. `UP`: a bf16 word as fp64. `FP`, `BITS`: 64 bits as fp64 and back. `ABS`: the sign bit cleared. `SYNC`: the barrier. -/
def common : String := "typedef unsigned long long W;\n#define restrict __restrict__\nstatic __device__ __forceinline__ double FP(W a) { union { W u; double d; } c; c.u = a; return c.d; }\nstatic __device__ __forceinline__ W BITS(double a) { union { W u; double d; } c; c.d = a; return c.u; }\nstatic __device__ __forceinline__ double ABS(double a) { return FP(BITS(a) & 0x7fffffffffffffffull); }\nstatic __device__ __forceinline__ double UP(uint16_t a) { union { uint32_t u; float f; } c; c.u = (uint32_t)a << 16; return (double)c.f; }\n#define SYNC __syncthreads()\n"
def maker (inc api : String) : String := s!"#include <{inc}>\n#include <stdint.h>\n{common}#define START(GRID, BLOCK, ...) if ((cells<<<(unsigned)(GRID), (unsigned)(BLOCK)>>>(__VA_ARGS__), {api}GetLastError()) != {api}Success) return 1\n#define FINISH ({api}DeviceSynchronize() != {api}Success)\nstatic __device__\n"
def lines : List (String × String) := [("fast.cu", maker "cuda_runtime.h" "cuda"), ("fast.hip", maker "hip/hip_runtime.h" "hip")]
/-- the options that belong to the text: nothing fused, subnormal fp32 numbers kept, no fast-math -/
def options : String := "CUDA: nvcc -fmad=false -ftz=false -prec-div=true -prec-sqrt=true      (never -use_fast_math)\nHIP: hipcc -ffp-contract=off -fno-gpu-flush-denormals-to-zero      (never -ffast-math)\n"

def main (a : List String) : IO UInt32 := do
  let dir := a.headD "."
  let G := (a[1]?.bind String.toNat?).getD cardF.G
  if h : 0 < G ∧ G * 256 < 2 ^ 32 then
    let c : Card := ⟨1, G, by norm_num, h.1, by have := h.2; omega⟩
    let f := String.ofList (letters theC); let g := String.ofList (fastFile c).letters
    IO.FS.writeFile (dir ++ "/OPTIONS.txt") options
    for (name, pre) in lines do
      let out := dir ++ "/" ++ name
      IO.FS.writeFile out (pre ++ f ++ "\n" ++ g)
      let t ← IO.FS.readFile out
      unless pre.isPrefixOf t do IO.eprintln "FAILED: the first lines"; return 1
      let r := t.toList.drop pre.length
      let n := f.length
      unless readBack (r.take n) = some theC ∧ readFast (r.drop n) = some (fastFile c) do IO.eprintln s!"FAILED: {name} does not give the trees"; return 1
      IO.println s!"READ BACK {name}: the same function, kernel and loop | {t.length} letters | blocks of 256 threads, at most {c.G} blocks"
    return 0
  else IO.eprintln "not a chip card: a launch would not stay below 2^32 threads"; return 1
