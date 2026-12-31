import One.Near

/-!
# The fast plan for one place: when it decides, it gives the answer of the definition

Everything about numbers is here: products, sums, bound, both ends, rounding. What is still open is that the printed program of 256 threads
computes `s` and `a` in this shape (`kernel`), and the way to the exact function when it does not decide.
-/

namespace One

open KC.MeanFull KC.DotFull KC.TreeSum

/-- **When the fast plan decides, its answer is the one of the definition.** For up to 2^40 products of finite bf16 numbers.
`s`, `a`: the two fp64 sums of the 256 threads; `e`: the bound, rounded or drawn into the next operation by the compiler;
`l`, `h`: the bits of the two ends. The hypothesis on the chip and the compiler is `F64 r`, nothing else. -/
theorem fast_right {r : ℝ → ℝ} (R : F64 r) {k1 : ℝ} (K1 : Near101 k1) (x y : ℕ → BitVec 16) (n : ℕ) (n2 : n ≤ 2 ^ 40) (fin : ∀ i < n, Finite (x i) ∧ Finite (y i))
    {s a e e' : ℝ} {l h : ℕ}
    (hs : s = (kernel (fun i => r (val (x i) * val (y i))) n).fl r)
    (ha : a = (kernel (fun i => r (val (x i) * val (y i))) n).flabs r)
    (he : Fence r k1 ((n + 255) / 256 + 8) a e) (he' : Fence r k1 ((n + 255) / 256 + 8) a e')
    (hl : dval l = r (s - e)) (hh : dval h = r (s + e'))
    (a0 : a ≠ 0) (same : round16 l = round16 h) (nz : index l ≠ 0) :
    Answer (fun k : Fin n => x k) (fun k : Fin n => y k) (round16 l) := by
  subst hs ha
  have b := And.intro (dot_between R K1 x y n n2 fin e he a0).1 (dot_between R K1 x y n n2 fin e' he' a0).2
  have t : ∑ i ∈ Finset.range n, val (x i) * val (y i) = ((total (fun k : Fin n => x k) (fun k : Fin n => y k) : ℤ) : ℝ) * two (-266) := by
    unfold total
    rw [Finset.sum_range, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold val
    rw [show (-266:ℤ) = -133 + -133 by norm_num, ← two_add]
    push_cast; ring
  rw [t, ← hl, ← hh] at b
  have R1 := ends_decide b.1 b.2 same nz
  have f : ∀ k : Fin n, ¬ special (x k) (y k) := fun k hk => by
    rcases hk with q | q
    · exact q (fin k k.isLt).1
    · exact q (fin k k.isLt).2
  have nn : ∀ k : Fin n, ¬ prodNaN (x k) (y k) := fun k hk => by
    have u := (fin k k.isLt).1; have v := (fin k k.isLt).2
    unfold Finite at u v
    rcases hk with q | q | q | q
    · exact absurd q.1 (by omega)
    · exact absurd q.1 (by omega)
    · exact absurd q.1.1 (by omega)
    · exact absurd q.1.1 (by omega)
  refine ⟨fun _ => R1, ?_, ?_, ?_⟩
  · rintro (⟨k, hk⟩ | ⟨⟨k, hk, _⟩, _⟩)
    · exact absurd hk (nn k)
    · exact absurd hk (f k)
  · rintro _ ⟨k, hk⟩ _; exact absurd hk (f k)
  · rintro _ ⟨k, hk⟩ _; exact absurd hk (f k)

end One

#print axioms One.fast_right
