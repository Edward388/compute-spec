import One.G.Exp

/-! The Lean definition `One.F32.alg` run on inputs; prints "x answer" in hex.
usage: lake env lean --run tests/g32/exp_alg_sample.lean N          the edges (±0, ±tiny, ±1, near the overflow and underflow
                                                                    limits, ±∞, NaN) and i * 65521 mod 2^32 for i < N
       lake env lean --run tests/g32/exp_alg_sample.lean A C        the inputs 16 i + (7 i mod 16) for A ≤ i < A + C -/

def edges : List ℕ := [0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x00800000, 0x33800000, 0xb3800000, 0x3f800000, 0xbf800000,
  0x42b17217, 0x42b17218, 0x42b17219, 0xc2cff1b4, 0xc2cff1b5, 0xc2ce8ed0, 0xc2ce8ed1, 0x42ffffff, 0x43000000, 0xc2ffffff,
  0xc3000000, 0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000, 0x7fc00000, 0x7f800001, 0xffc00000, 0x3e800000, 0xbe800000]

def hex8 (n : ℕ) : String := let s := String.ofList (Nat.toDigits 16 n); String.ofList (List.replicate (8 - s.length) '0') ++ s

def main (a : List String) : IO UInt32 := do
  match a with
  | [s, c] =>
    let s := s.toNat!; let c := c.toNat!
    for j in [0:c] do
      let i := s + j; let x := (16 * i + 7 * i % 16) % 2 ^ 32
      IO.println s!"{hex8 x} {hex8 (One.F32.alg (BitVec.ofNat 32 x))}"
  | _ =>
    let n := (a.headD "1000").toNat!
    let xs := edges ++ (List.range n).map (fun i => i * 65521 % 2 ^ 32)
    for x in xs do IO.println s!"{hex8 x} {hex8 (One.F32.alg (BitVec.ofNat 32 x))}"
  return 0
