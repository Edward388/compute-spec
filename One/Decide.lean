import One.Bits
import One.Gpu

/-!
# The end of the fast kernel: decided, or the exact function

`final` is what thread 0 does with the two words in box 0. Every test is on the bits, so nothing is left to the comparison of fp64 numbers.
If one test fails, the C function of the simple kernel is called. `final_right`: in every case the result is the answer of the definition.
-/

namespace One.Bits

open KC.TreeSum KC.MeanFull KC.DotFull One.Block

variable {r : ℝ → ℝ}

instance (u : ℕ) : Decidable (dfin u) := by unfold dfin; infer_instance

/-- A word whose lower 63 bits are not all 0 is not the number 0. -/
theorem dman_ne {u : ℕ} (h : u % 2 ^ 63 ≠ 0) : dman u ≠ 0 := by
  intro q
  unfold dman at q
  have e : u % 2 ^ 63 = u % 2 ^ 52 + 2 ^ 52 * (u / 2 ^ 52 % 2 ^ 11) := by
    rw [show (2:ℕ) ^ 63 = 2 ^ 52 * 2 ^ 11 by rw [← pow_add], Nat.mod_mul]
  by_cases z : u / 2 ^ 52 % 2 ^ 11 = 0
  · rw [if_pos z] at q; rw [z] at e; exact h (by rw [e]; simpa using q)
  · rw [if_neg z] at q; exact absurd (Nat.eq_zero_of_add_eq_zero_left q) (by positivity)

theorem dval_ne {u : ℕ} (h : u % 2 ^ 63 ≠ 0) : dval u ≠ 0 := by
  have m : (dman u : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (dman_ne h)
  have s : dsize u ≠ 0 := div_ne_zero (mul_ne_zero m (pow_ne_zero _ two_ne_zero)) (pow_ne_zero _ two_ne_zero)
  have t := (two_pos (-133)).ne'
  unfold dval
  split_ifs
  · exact mul_ne_zero (neg_ne_zero.2 s) t
  · exact mul_ne_zero s t

/-- are the two sums enough? `l`, `h`: the two ends, `a`: the sum of the absolute values. Bits only. -/
def enough (l h a : ℕ) : Prop := dfin l ∧ dfin h ∧ a % 2 ^ 63 ≠ 0 ∧ round16 l = round16 h ∧ index l ≠ 0

instance (l h a : ℕ) : Decidable (enough l h a) := by unfold enough; infer_instance

/-- what thread 0 writes; `none` would be a C function without meaning, which does not happen (`final_right`) -/
def final (c : Fp r) (f : Fuse) (x y : ℕ → BitVec 16) (n : ℕ) (v : ℕ × ℕ) : Option (BitVec 16) :=
  if enough (low c f n v) (high c f n v) v.2 then some (round16 (low c f n v)) else C.theC.answer 64 x y n

/-- **Zero never comes from the fast way**: whenever the lower end is rounded to a zero, +0 or -0, the exact function is asked. -/
theorem zero_exact (c : Fp r) (f : Fuse) (x y : ℕ → BitVec 16) (n : ℕ) (v : ℕ × ℕ) (h : index (low c f n v) = 0) : final c f x y n v = C.theC.answer 64 x y n :=
  if_neg fun q => q.2.2.2.2 h

theorem exact_right (x y : ℕ → BitVec 16) (n : ℕ) (hn : n ≤ 2 ^ 20) :
    ∃ v, C.theC.answer 64 x y n = some v ∧ Answer (fun k : Fin n => x k) (fun k : Fin n => y k) v := by
  have h := C.ofProg_right (wholeSum onC) C.theC_fits x y n (by omega)
  have g := wholeSum_onC x y n hn
  have h' : C.theC.answer 64 x y n = some _ := h
  exact ⟨_, h', g⟩

/-- **One output of the fast kernel.** At most 2^20 products, any inputs, any order of the 256 threads between the barriers, a chip and a compiler
that keep the rules `Fp`: the kernel has a result, and it is the exact sum of the products rounded once, whichever of the two ways was taken. -/
theorem final_right (c : Fp r) (f : Fuse) (x y : ℕ → BitVec 16) (n : ℕ) (hn : n ≤ 2 ^ 20) {m m' m'' : ℕ → ℕ × ℕ}
    (a : After 256 (own fun t => loop c f x y n t ((n + 255) / 256)) m m') (b : Halves (both c) 256 8 m' m'') :
    ∃ v, final c f x y n (m'' 0) = some v ∧ Answer (fun k : Fin n => x k) (fun k : Fin n => y k) v := by
  by_cases h : enough (low c f n (m'' 0)) (high c f n (m'' 0)) (m'' 0).2
  · have e : final c f x y n (m'' 0) = some (round16 (low c f n (m'' 0))) := if_pos h
    obtain ⟨f1, f2, z, s, i⟩ := h
    exact ⟨_, e, block_answers c f x y n (hn.trans (by norm_num)) a b _ _ rfl rfl f1 f2 (dval_ne z) s i⟩
  · have e : final c f x y n (m'' 0) = C.theC.answer 64 x y n := if_neg h
    rw [e]; exact exact_right x y n hn

/-- The boxes that `final_right` speaks about exist for every start: the block always gets to its end. -/
theorem block_ends (c : Fp r) (f : Fuse) (x y : ℕ → BitVec 16) (n : ℕ) (m : ℕ → ℕ × ℕ) :
    ∃ m' m'', After 256 (own fun t => loop c f x y n t ((n + 255) / 256)) m m' ∧ Halves (both c) 256 8 m' m'' := by
  have a := anyOrder (own_apart (fun t => loop c f x y n t ((n + 255) / 256)) 256) _ (List.Perm.refl _) m
  obtain ⟨m'', h⟩ := halves_exist (both c) 256 8 (inOrder (own fun t => loop c f x y n t ((n + 255) / 256)) (List.range 256) m)
  exact ⟨_, _, a, h⟩

end One.Bits

#print axioms One.Bits.final_right
#print axioms One.Bits.block_ends
