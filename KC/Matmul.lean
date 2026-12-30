import Mathlib

/-!
# Reference specification and error bounds for dot products and matrix products

The reference is the exact real value. A kernel on any chip is modelled by the
rounding function it uses and the order (a binary tree) in which it adds.
Two chips are compared only through the shared reference.

Hardware assumption, stated as a hypothesis everywhere: each rounding `r` has
relative error at most `u` for EVERY real number (`RelRound r u`). No finite format does
that; it describes a format with unbounded exponent range, and agrees with IEEE rounding
as long as nothing overflows or underflows. Subnormal results are therefore excluded too.
Fused multiply-add is not modelled. Whether a given instruction satisfies it is a fact
about the chip and is NOT proved here.
-/

namespace KC

/-- `r` rounds with relative error at most `u`. -/
def RelRound (r : ℝ → ℝ) (u : ℝ) : Prop := ∀ x, |r x - x| ≤ u * |x|

/-- The order in which a kernel adds the terms indexed by `ι`. -/
inductive SumTree (ι : Type*) where
  | leaf (i : ι)
  | node (l r : SumTree ι)

namespace SumTree
variable {ι : Type*}

/-- Largest number of additions any single term goes through. -/
def height : SumTree ι → ℕ
  | leaf _ => 0
  | node l r => max l.height r.height + 1

/-- The terms used, with multiplicity. -/
def leaves : SumTree ι → Multiset ι
  | leaf i => {i}
  | node l r => l.leaves + r.leaves

/-- What the chip computes: terms `t`, every addition rounded by `r`. -/
def eval (rnd : ℝ → ℝ) (t : ι → ℝ) : SumTree ι → ℝ
  | leaf i => t i
  | node l r => rnd (l.eval rnd t + r.eval rnd t)

/-- Error of a rounded sum whose terms already carry relative error `p`. -/
theorem eval_error {rnd : ℝ → ℝ} {u p : ℝ} (hu : 0 ≤ u) (hp : 0 ≤ p)
    (h : RelRound rnd u) (x t : ι → ℝ) (ht : ∀ i, |t i - x i| ≤ p * |x i|) (T : SumTree ι) :
    |T.eval rnd t - (T.leaves.map x).sum|
      ≤ ((1 + p) * (1 + u) ^ T.height - 1) * (T.leaves.map fun i => |x i|).sum := by
  induction T with
  | leaf i => simpa [eval, leaves, height] using ht i
  | node l r ihl ihr =>
    simp only [eval, leaves, height, Multiset.map_add, Multiset.sum_add]
    set a := l.eval rnd t
    set b := r.eval rnd t
    set A := (l.leaves.map x).sum
    set B := (r.leaves.map x).sum
    set A' := (l.leaves.map fun i => |x i|).sum
    set B' := (r.leaves.map fun i => |x i|).sum
    set m := max l.height r.height
    have hA' : 0 ≤ A' := Multiset.sum_nonneg (by simp)
    have hB' : 0 ≤ B' := Multiset.sum_nonneg (by simp)
    have hA : |A| ≤ A' := by
      simpa [A, A', Multiset.map_map] using Multiset.abs_sum_le_sum_abs (s := l.leaves.map x)
    have hB : |B| ≤ B' := by
      simpa [B, B', Multiset.map_map] using Multiset.abs_sum_le_sum_abs (s := r.leaves.map x)
    have h1 : (1:ℝ) ≤ 1 + u := by linarith
    have pl : (1 + u) ^ l.height ≤ (1 + u) ^ m := pow_le_pow_right₀ h1 (le_max_left _ _)
    have pr : (1 + u) ^ r.height ≤ (1 + u) ^ m := pow_le_pow_right₀ h1 (le_max_right _ _)
    set c := (1 + p) * (1 + u) ^ m
    have hl : |a - A| ≤ (c - 1) * A' := ihl.trans
      (mul_le_mul_of_nonneg_right (by have := mul_le_mul_of_nonneg_left pl (by linarith : 0 ≤ 1 + p); linarith) hA')
    have hr : |b - B| ≤ (c - 1) * B' := ihr.trans
      (mul_le_mul_of_nonneg_right (by have := mul_le_mul_of_nonneg_left pr (by linarith : 0 ≤ 1 + p); linarith) hB')
    have hs : |a + b - (A + B)| ≤ (c - 1) * (A' + B') := by
      calc |a + b - (A + B)| = |(a - A) + (b - B)| := by ring_nf
        _ ≤ |a - A| + |b - B| := abs_add_le _ _
        _ ≤ _ := by linarith
    have hab : |a + b| ≤ c * (A' + B') := by
      calc |a + b| = |(a + b - (A + B)) + (A + B)| := by ring_nf
        _ ≤ |a + b - (A + B)| + |A + B| := abs_add_le _ _
        _ ≤ (c - 1) * (A' + B') + (A' + B') := by
            have := abs_add_le A B; linarith
        _ = _ := by ring
    calc |rnd (a + b) - (A + B)| = |(rnd (a + b) - (a + b)) + (a + b - (A + B))| := by ring_nf
      _ ≤ |rnd (a + b) - (a + b)| + |a + b - (A + B)| := abs_add_le _ _
      _ ≤ u * (c * (A' + B')) + (c - 1) * (A' + B') := by
          have := (h (a + b)).trans (mul_le_mul_of_nonneg_left hab hu); linarith
      _ = ((1 + p) * (1 + u) ^ (m + 1) - 1) * (A' + B') := by simp only [c]; ring

end SumTree

/-! ## Dot product and matrix product -/

variable {ι : Type*} [Fintype ι]

/-- Reference: the exact real dot product. -/
def dotRef (a b : ι → ℝ) : ℝ := ∑ i, a i * b i

/-- Scale of the error: sum of absolute products. -/
def dotAbs (a b : ι → ℝ) : ℝ := ∑ i, |a i * b i|

/-- One chip's dot-product kernel: rounding of products, of sums, of the stored
result, and the order of addition (each term used exactly once). -/
structure DotKernel (ι : Type*) [Fintype ι] where
  mulR : ℝ → ℝ
  addR : ℝ → ℝ
  outR : ℝ → ℝ
  up : ℝ
  ua : ℝ
  uo : ℝ
  up_nonneg : 0 ≤ up
  ua_nonneg : 0 ≤ ua
  uo_nonneg : 0 ≤ uo
  mul_ok : RelRound mulR up
  add_ok : RelRound addR ua
  out_ok : RelRound outR uo
  tree : SumTree ι
  complete : tree.leaves = Finset.univ.val

namespace DotKernel

/-- What the kernel returns. -/
def run (K : DotKernel ι) (a b : ι → ℝ) : ℝ :=
  K.outR (K.tree.eval K.addR fun i => K.mulR (a i * b i))

/-- Relative growth from products and additions. -/
def gamma (K : DotKernel ι) : ℝ := (1 + K.up) * (1 + K.ua) ^ K.tree.height - 1

/-- Certified distance to the reference. The first part scales with `dotAbs`, the
second (rounding of the stored result) with the result itself. -/
def bound (K : DotKernel ι) (a b : ι → ℝ) : ℝ :=
  (1 + K.uo) * (K.gamma * dotAbs a b) + K.uo * |dotRef a b|

theorem certified (K : DotKernel ι) (a b : ι → ℝ) :
    |K.run a b - dotRef a b| ≤ K.bound a b := by
  have e := K.tree.eval_error K.ua_nonneg K.up_nonneg K.add_ok (fun i => a i * b i)
    (fun i => K.mulR (a i * b i)) (fun i => K.mul_ok _)
  rw [K.complete] at e
  change |_ - dotRef a b| ≤ K.gamma * dotAbs a b at e
  unfold run bound
  set s := K.tree.eval K.addR fun i => K.mulR (a i * b i)
  have o := K.out_ok s
  have hs : |s| ≤ |s - dotRef a b| + |dotRef a b| := by
    simpa using abs_add_le (s - dotRef a b) (dotRef a b)
  have t : |K.outR s - dotRef a b| ≤ |K.outR s - s| + |s - dotRef a b| := abs_sub_le _ _ _
  have := mul_le_mul_of_nonneg_left (hs.trans (add_le_add_left e _)) K.uo_nonneg
  nlinarith

/-- Two chips, one reference: their answers differ by at most the sum of the bounds. -/
theorem cross_chip (K L : DotKernel ι) (a b : ι → ℝ) :
    |K.run a b - L.run a b| ≤ K.bound a b + L.bound a b := by
  have h := abs_sub_le (K.run a b) (dotRef a b) (L.run a b)
  have := K.certified a b
  have := L.certified a b
  rw [abs_sub_comm (dotRef a b)] at h
  linarith

/-- What the kernel holds before storing: all products and additions done. -/
def acc (K : DotKernel ι) (a b : ι → ℝ) : ℝ :=
  K.tree.eval K.addR fun i => K.mulR (a i * b i)

theorem acc_error (K : DotKernel ι) (a b : ι → ℝ) :
    |K.acc a b - dotRef a b| ≤ K.gamma * dotAbs a b := by
  have e := K.tree.eval_error K.ua_nonneg K.up_nonneg K.add_ok (fun i => a i * b i)
    (fun i => K.mulR (a i * b i)) (fun i => K.mul_ok _)
  rw [K.complete] at e
  exact e

/-- A monotone rounding that is constant on `[x - b, x + b]` cannot tell `s` from `x`. -/
theorem round_eq_of_stable {R : ℝ → ℝ} (hR : Monotone R) {x s b : ℝ}
    (hb : R (x - b) = R (x + b)) (h : |s - x| ≤ b) : R s = R x := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have b0 : 0 ≤ b := (abs_nonneg _).trans h
  have a1 := hR (show x - b ≤ s by linarith)
  have a2 := hR (show s ≤ x + b by linarith)
  have a3 := hR (show x - b ≤ x by linarith)
  have a4 := hR (show x ≤ x + b by linarith)
  linarith

/-- Second reference: the rounded exact value. Away from rounding boundaries the kernel
returns exactly `R (dotRef a b)`. -/
theorem run_eq_rounded_ref (K : DotKernel ι) (hR : Monotone K.outR) (a b : ι → ℝ)
    (hs : K.outR (dotRef a b - K.gamma * dotAbs a b) = K.outR (dotRef a b + K.gamma * dotAbs a b)) :
    K.run a b = K.outR (dotRef a b) :=
  round_eq_of_stable hR hs (K.acc_error a b)

/-- Two chips that store with the same rounding return the same number whenever the exact
value is away from rounding boundaries by each chip's own accumulation bound. -/
theorem cross_chip_eq (K L : DotKernel ι) (hKL : K.outR = L.outR) (hR : Monotone K.outR)
    (a b : ι → ℝ)
    (hK : K.outR (dotRef a b - K.gamma * dotAbs a b) = K.outR (dotRef a b + K.gamma * dotAbs a b))
    (hL : L.outR (dotRef a b - L.gamma * dotAbs a b) = L.outR (dotRef a b + L.gamma * dotAbs a b)) :
    K.run a b = L.run a b := by
  rw [K.run_eq_rounded_ref hR a b hK, L.run_eq_rounded_ref (hKL ▸ hR) a b hL, hKL]

end DotKernel

/-- Reference matrix product is Mathlib's exact `A * B` over the reals. A kernel may use
a different order of addition for every output entry. -/
theorem matmul_certified {m n : Type*} (K : m → n → DotKernel ι)
    (A : Matrix m ι ℝ) (B : Matrix ι n ℝ) (i : m) (j : n) :
    |(K i j).run (A i) (fun k => B k j) - (A * B) i j| ≤ (K i j).bound (A i) (fun k => B k j) := by
  simpa [Matrix.mul_apply, dotRef] using (K i j).certified (A i) (fun k => B k j)

theorem matmul_cross_chip {m n : Type*} (K L : m → n → DotKernel ι)
    (A : Matrix m ι ℝ) (B : Matrix ι n ℝ) (i : m) (j : n) :
    |(K i j).run (A i) (fun k => B k j) - (L i j).run (A i) (fun k => B k j)|
      ≤ (K i j).bound (A i) (fun k => B k j) + (L i j).bound (A i) (fun k => B k j) :=
  (K i j).cross_chip (L i j) _ _

end KC

#print axioms KC.matmul_certified
#print axioms KC.matmul_cross_chip
#print axioms KC.DotKernel.cross_chip_eq
