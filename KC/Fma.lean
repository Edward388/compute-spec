import KC.Matmul

/-!
# Fused multiply-add

`fma a b s` computes `rnd (a * b + s)`: the product is not rounded on its own. In the
model of `KC.Matmul` this is the special case "product rounding = identity, `up = 0`".
An FMA loop usually starts from a zero accumulator, so the tree may also have zero leaves
(`none`); the first FMA then rounds once more than a tree that starts from a product.
-/

namespace KC
variable {ι : Type*}

/-- Terms of an FMA kernel: a zero start value, or an exact product. -/
def fmaTerm (a b : ι → ℝ) : Option ι → ℝ
  | none => 0
  | some i => a i * b i

theorem sum_option {f : Option ι → ℝ} (h0 : f none = 0) (s : Multiset (Option ι)) :
    (s.map f).sum = ((s.filterMap id).map fun i => f (some i)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons o s ih =>
    cases o with
    | none => rw [Multiset.map_cons, Multiset.sum_cons, h0, zero_add, ih,
        Multiset.filterMap_cons_none _ _ rfl]
    | some i => rw [Multiset.map_cons, Multiset.sum_cons, ih,
        Multiset.filterMap_cons_some id _ _ rfl, Multiset.map_cons, Multiset.sum_cons]

variable [Fintype ι]

/-- Any arrangement of FMAs and additions, started from products or zeros, in which each
product is used exactly once. Covers several FMA lanes that are added at the end. -/
theorem fma_error {rnd : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u) (h : RelRound rnd u) (a b : ι → ℝ)
    (T : SumTree (Option ι)) (hT : T.leaves.filterMap id = Finset.univ.val) :
    |T.eval rnd (fmaTerm a b) - dotRef a b| ≤ ((1 + u) ^ T.height - 1) * dotAbs a b := by
  have e := T.eval_error hu le_rfl h (fmaTerm a b) (fmaTerm a b) (fun i => by simp)
  rw [sum_option (f := fmaTerm a b) rfl, sum_option (f := fun o => |fmaTerm a b o|) (by simp [fmaTerm]),
    hT, add_zero, one_mul] at e
  exact e

/-- The usual loop: `s := 0; for each i: s := fma (a i) (b i) s`. The head of the list is
the last step. -/
def fmaChain (rnd : ℝ → ℝ) (a b : ι → ℝ) : List ι → ℝ
  | [] => 0
  | i :: l => rnd (fmaChain rnd a b l + a i * b i)

/-- The same loop as a tree. -/
def fmaTree : List ι → SumTree (Option ι)
  | [] => .leaf none
  | i :: l => .node (fmaTree l) (.leaf (some i))

omit [Fintype ι] in
theorem fmaTree_eval (rnd : ℝ → ℝ) (a b : ι → ℝ) (l : List ι) :
    (fmaTree l).eval rnd (fmaTerm a b) = fmaChain rnd a b l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [fmaTree, SumTree.eval, fmaChain, ih, fmaTerm]

omit [Fintype ι] in
theorem fmaTree_height (l : List ι) : (fmaTree l).height = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [fmaTree, SumTree.height, ih]

omit [Fintype ι] in
theorem fmaTree_leaves (l : List ι) : (fmaTree l).leaves.filterMap id = (l : Multiset ι) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [fmaTree, SumTree.leaves, SumTree.leaves, add_comm, Multiset.singleton_add,
      Multiset.filterMap_cons_some id _ _ rfl, ih, Multiset.cons_coe]

/-- FMA loop over all `n` terms, before storing: `n` roundings, none for the products. -/
theorem fmaChain_error {rnd : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u) (h : RelRound rnd u) (a b : ι → ℝ)
    (l : List ι) (hl : (l : Multiset ι) = Finset.univ.val) :
    |fmaChain rnd a b l - dotRef a b| ≤ ((1 + u) ^ Fintype.card ι - 1) * dotAbs a b := by
  have hn : l.length = Fintype.card ι := by
    have := congrArg Multiset.card hl
    simpa using this
  have e := fma_error hu h a b (fmaTree l) ((fmaTree_leaves l).trans hl)
  rwa [fmaTree_eval, fmaTree_height, hn] at e

/-- FMA loop with a rounded store, against the exact real value. -/
theorem fmaChain_certified {rnd out : ℝ → ℝ} {u uo : ℝ} (hu : 0 ≤ u) (huo : 0 ≤ uo)
    (h : RelRound rnd u) (ho : RelRound out uo) (a b : ι → ℝ)
    (l : List ι) (hl : (l : Multiset ι) = Finset.univ.val) :
    |out (fmaChain rnd a b l) - dotRef a b|
      ≤ (1 + uo) * (((1 + u) ^ Fintype.card ι - 1) * dotAbs a b) + uo * |dotRef a b| := by
  have e := fmaChain_error hu h a b l hl
  set s := fmaChain rnd a b l
  have o := ho s
  have hs : |s| ≤ |s - dotRef a b| + |dotRef a b| := by
    simpa using abs_add_le (s - dotRef a b) (dotRef a b)
  have t : |out s - dotRef a b| ≤ |out s - s| + |s - dotRef a b| := abs_sub_le _ _ _
  have := mul_le_mul_of_nonneg_left (hs.trans (add_le_add_left e _)) huo
  nlinarith

/-- FMA loop with a monotone store, against the rounded exact value. -/
theorem fmaChain_eq_rounded_ref {rnd out : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u) (h : RelRound rnd u)
    (hm : Monotone out) (a b : ι → ℝ) (l : List ι) (hl : (l : Multiset ι) = Finset.univ.val)
    (hs : out (dotRef a b - ((1 + u) ^ Fintype.card ι - 1) * dotAbs a b)
        = out (dotRef a b + ((1 + u) ^ Fintype.card ι - 1) * dotAbs a b)) :
    out (fmaChain rnd a b l) = out (dotRef a b) :=
  DotKernel.round_eq_of_stable hm hs (fmaChain_error hu h a b l hl)

end KC

#print axioms KC.fma_error
#print axioms KC.fmaChain_certified
#print axioms KC.fmaChain_eq_rounded_ref
