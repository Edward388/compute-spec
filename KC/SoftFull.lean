import KC.MeanFull

/-!
# The softmax of one row by 256 threads

The kernel adds the exponentials of a row in fp64 in the tree of the mean, computes two ends `s (1 - e)` and `s (1 + e)`, and divides every
exponential by both. If both quotients round to the same bf16 number, that number is the one of the definition:
the exact sum, rounded to fp64; the exponential divided by it in fp64; rounded to bf16.
`x i` are the exponentials as fp32 numbers. That the program's exponential is right is not a matter of this file.
-/

namespace KC.SoftFull

open KC.TreeSum KC.MeanFull

/-- `1.01 * (double)(h + 4) * 0x1p-53`, every step rounded. -/
noncomputable def bound (r : ℝ → ℝ) (h : ℕ) : ℝ := r (r (r 1.01 * ((h + 4 : ℕ) : ℝ)) * two (-53))

theorem bound_size {r : ℝ → ℝ} (R : IEEE64 r) {h : ℕ} (hh : h ≤ 2 ^ 33) :
    1.009 * ((h:ℝ) + 4) * two (-53) ≤ bound r h ∧ bound r h ≤ 1 / 1000 := by
  have h0 : (0:ℝ) ≤ h := Nat.cast_nonneg h
  have h1 : (h:ℝ) ≤ 2 ^ 33 := by exact_mod_cast hh
  have low : two (-1022) ≤ 1 / 2 ^ 60 := by rw [← two_60]; exact two_mono (by norm_num)
  have high : (2:ℝ) ^ 40 ≤ two (1023) := by rw [← two40]; exact two_mono (by norm_num)
  unfold bound
  push_cast
  set H : ℝ := (h:ℝ) + 4 with hH
  have H1 : 4 ≤ H := by linarith
  have H2 : H ≤ 2 ^ 34 := by
    have a : (2:ℝ) ^ 34 = 2 ^ 33 + 2 ^ 33 := by norm_num
    have b : (4:ℝ) ≤ 2 ^ 33 := by norm_num
    linarith
  have c := R.pos (v := 1.01) (low.trans (by norm_num)) (le_trans (by norm_num) high)
  set c1 := r 1.01
  have m1 : 0.99999 * 1.01 * H ≤ c1 * H := mul_le_mul_of_nonneg_right c.1 (by linarith)
  have m2 : c1 * H ≤ 1.00001 * 1.01 * H := mul_le_mul_of_nonneg_right c.2 (by linarith)
  norm_num at H2
  have d := R.pos (v := c1 * H) (low.trans (by norm_num; linarith)) (le_trans (by norm_num; linarith) high)
  set c2 := r (c1 * H)
  have u : two (-53) = 1 / 2 ^ 53 := u53
  have d1 : 1.0099 * H ≤ c2 := by linarith [d.1]
  have d2 : c2 ≤ 1.0101 * H := by linarith [d.2]
  have f := R.pos (v := c2 * two (-53)) (low.trans (by rw [u]; norm_num; linarith)) (le_trans (by rw [u]; norm_num; linarith) high)
  rw [u] at f ⊢
  constructor
  · linarith [f.1]
  · norm_num at f ⊢
    linarith [f.2]

theorem flabs_eq (r : ℝ → ℝ) {t : T} (h : Leaves (fun v => 0 ≤ v) t) : t.flabs r = t.fl r := by
  induction t with
  | leaf x => exact abs_of_nonneg h
  | node a b ha hb => simp only [T.flabs, T.fl, ha h.1, hb h.2]

/-- The computed sum of numbers `≥ 0`, whose exact sum is at least 1. -/
theorem sum_near {r : ℝ → ℝ} (R : IEEE64 r) (t : T) (h : ℕ) (h33 : h ≤ 2 ^ 33) (dep : t.depth ≤ h)
    (lv : Leaves Grid t) (nn : Leaves (fun v => 0 ≤ v) t) (top : t.abs ≤ two (168)) (S1 : 1 ≤ t.sum) :
    |t.fl r - t.sum| ≤ 1.003 * (h * two (-53)) * t.fl r ∧ 0.99 ≤ t.fl r ∧ t.fl r ≤ two (169) := by
  have u0 : (0:ℝ) ≤ two (-53) := (two_pos _).le
  have hu : (h:ℝ) * two (-53) ≤ 1 / 1000 := by
    have : (h:ℝ) ≤ 2 ^ 33 := by exact_mod_cast h33
    calc (h:ℝ) * two (-53) ≤ 2 ^ 33 * two (-53) := mul_le_mul_of_nonneg_right this u0
      _ ≤ 1 / 1000 := by rw [u53]; norm_num
  have td : (t.depth:ℝ) * two (-53) ≤ 1 / 1000 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast dep) u0).trans hu
  have pw : (1 + two (-53)) ^ t.depth ≤ 2 := by
    have := pow_up u0 t.depth
    have p : 0 ≤ (1 + two (-53)) ^ t.depth := pow_nonneg (by linarith) _
    nlinarith
  have es := (stays R t lv pw (top.trans (two_mono (by norm_num)))).1
  have err := error_by_computed u0 (cut_rel R) t h dep hu
  have A := (flabs_ge u0 (by rw [u53]; norm_num) (cut_rel R) t).1
  have ub := fl_le R t pw
  rw [flabs_eq _ nn] at err A
  rw [← es] at err A ub
  set s := t.fl r
  have k : 1.003 * ((h:ℝ) * two (-53)) * s ≤ 1.003 * (1 / 1000) * s :=
    mul_le_mul_of_nonneg_right (by linarith) A
  refine ⟨err, ?_, ?_⟩
  · have := abs_le.mp (err.trans k)
    linarith [this.1]
  · calc s ≤ 2 * t.abs := (le_abs_self _).trans ub
      _ ≤ 2 * two (168) := by linarith
      _ = two (169) := by rw [two_double]; norm_num

/-- The two ends as the program computes them hold the exact sum between them. -/
theorem ends {r : ℝ → ℝ} (R : IEEE64 r) {s S : ℝ} {h : ℕ} (hh : h ≤ 2 ^ 33) (s1 : 0.99 ≤ s) (s2 : s ≤ two (169))
    (err : |s - S| ≤ 1.003 * (h * two (-53)) * s) :
    0 < r (s * r (1 - bound r h)) ∧ r (s * r (1 - bound r h)) ≤ S ∧ S ≤ r (s * r (1 + bound r h)) := by
  obtain ⟨e1, e2⟩ := bound_size R hh
  set e := bound r h
  have h0 : (0:ℝ) ≤ h := Nat.cast_nonneg h
  have u0 : 0 < two (-53) := two_pos _
  have u1 : two (-53) ≤ 1 / 1000 := by rw [u53]; norm_num
  set u := two (-53)
  have hu0 : 0 ≤ (h:ℝ) * u := mul_nonneg h0 u0.le
  have e1' : 1.009 * (h * u) + 4.036 * u ≤ e := by linarith
  have low : two (-1022) ≤ 1 / 2 := by
    calc two (-1022) ≤ two (-60) := two_mono (by norm_num)
      _ ≤ 1 / 2 := by rw [two_60]; norm_num
  have four : (4:ℝ) ≤ two (1023) := by
    calc (4:ℝ) ≤ two 40 := by rw [two40]; norm_num
      _ ≤ _ := two_mono (by norm_num)
  have big : 2 * two (169) ≤ two (1023) := by rw [two_double]; exact two_mono (by norm_num)
  have rel : ∀ v, 1 / 2 ≤ v → v ≤ two (1023) → |r v - v| ≤ u * v := fun v a b => by
    have p : 0 < v := by linarith
    have := R.rel (v := v) (by rw [abs_of_pos p]; exact low.trans a) (by rwa [abs_of_pos p])
    rwa [abs_of_pos p] at this
  have p := abs_le.mp (rel (1 - e) (by linarith) (by linarith))
  have P := abs_le.mp (rel (1 + e) (by linarith) (by linarith))
  have ue : 0 ≤ u * e := mul_nonneg u0.le (by linarith)
  have ue' : u * e ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left e2 u0.le
  set a := r (1 - e)
  set b := r (1 + e)
  have a1 : a ≤ 1 - e + u := by linarith [p.2]
  have a2 : 0.9 ≤ a := by linarith [p.1]
  have b1 : 1 + e - 1.001 * u ≤ b := by linarith [P.1]
  have b2 : b ≤ 1.01 := by linarith [P.2]
  have s0 : 0 < s := by linarith
  have sa1 : 0.9 * s ≤ s * a := by nlinarith
  have sa2 : s * a ≤ s := by nlinarith
  have sb1 : s ≤ s * b := by nlinarith
  have sb2 : s * b ≤ 1.01 * s := by nlinarith
  have q := abs_le.mp (rel (s * a) (by linarith) (by linarith))
  have Q := abs_le.mp (rel (s * b) (by linarith) (by linarith))
  have E := abs_le.mp err
  have us : 0 < u * s := mul_pos u0 s0
  have t1 : u * (s * a) ≤ u * s := mul_le_mul_of_nonneg_left sa2 u0.le
  have t2 : u * (s * b) ≤ 1.01 * (u * s) := by
    have := mul_le_mul_of_nonneg_left sb2 u0.le
    linarith
  have es : (1.009 * (h * u) + 4.036 * u) * s ≤ e * s := mul_le_mul_of_nonneg_right e1' s0.le
  have as' : a * s ≤ (1 - e + u) * s := mul_le_mul_of_nonneg_right a1 s0.le
  have bs' : (1 + e - 1.001 * u) * s ≤ b * s := mul_le_mul_of_nonneg_right b1 s0.le
  have hs : 0 ≤ (h * u) * s := mul_nonneg hu0 s0.le
  refine ⟨?_, ?_, ?_⟩
  · have : u * s ≤ 1 / 1000 * s := mul_le_mul_of_nonneg_right u1 s0.le
    linarith [q.1]
  · linarith [q.2, E.1]
  · linarith [Q.1, E.2]

/-- **A weight is never wrong when it is decided**, for rows of up to `2^40` numbers. `x` : the exponentials of the row, fp32 numbers `≥ 0`, one of them 1
(the largest entry minus itself). `y` : the exponential in question. `q` : rounding to bf16, of which only monotony is used. -/
theorem soft_never_wrong {β : Type*} [PartialOrder β] {r : ℝ → ℝ} (R : IEEE64 r) {q : ℝ → β} (mq : Monotone q)
    (x : ℕ → ℝ) (n : ℕ) (n2 : n ≤ 2 ^ 40) (hx : ∀ i < n, Fp32 (x i)) (x0 : ∀ i < n, 0 ≤ x i) (one : ∃ i < n, x i = 1)
    {y : ℝ} (y0 : 0 ≤ y) :
    let s := (kernel x n).fl r
    let e := bound r ((n + 255) / 256 + 8)
    let lo := r (s * r (1 - e))
    let hi := r (s * r (1 + e))
    q (r (y / hi)) = q (r (y / lo)) →
      q (r (y / r (∑ i ∈ Finset.range n, x i))) = q (r (y / hi)) := by
  intro s e lo hi same
  have top : (kernel x n).abs ≤ two (168) := by
    rw [← total_abs, kernel_total abs_zero x n]
    calc ∑ i ∈ Finset.range n, |x i| ≤ ∑ _i ∈ Finset.range n, two (128) :=
          Finset.sum_le_sum fun i hi => (hx i (Finset.mem_range.mp hi)).le
      _ = n * two (128) := by simp
      _ ≤ two (40) * two (128) := by
          refine mul_le_mul_of_nonneg_right ?_ (two_pos _).le
          rw [two40]
          exact_mod_cast n2
      _ = two (168) := by rw [two_add]; norm_num
  have sum : (kernel x n).sum = ∑ i ∈ Finset.range n, x i := by rw [← total_sum]; exact kernel_total rfl x n
  have S1 : 1 ≤ ∑ i ∈ Finset.range n, x i := by
    obtain ⟨i, hi, e1⟩ := one
    rw [← e1]
    exact Finset.single_le_sum (f := x) (fun j hj => x0 j (Finset.mem_range.mp hj)) (Finset.mem_range.mpr hi)
  have h33 : (n + 255) / 256 + 8 ≤ 2 ^ 33 := by omega
  obtain ⟨err, s1, s2⟩ := sum_near R (kernel x n) ((n + 255) / 256 + 8) h33 (kernel_depth x n)
    (rounds_leaves 8 _ fun c => chain_leaves ⟨0, by simp⟩ x n c _ fun i hi => (hx i hi).grid)
    (rounds_leaves 8 _ fun c => chain_leaves le_rfl x n c _ x0) top (by rw [sum]; exact S1)
  rw [sum] at err
  obtain ⟨l0, l, u⟩ := ends R h33 s1 s2 err
  have l' : lo ≤ r (∑ i ∈ Finset.range n, x i) := by have := R.mono l; rwa [R.idem] at this
  have u' : r (∑ i ∈ Finset.range n, x i) ≤ hi := by have := R.mono u; rwa [R.idem] at this
  have S0 : 0 < r (∑ i ∈ Finset.range n, x i) := lt_of_lt_of_le l0 l'
  have g1 := mq (R.mono (div_le_div_of_nonneg_left y0 S0 u'))
  have g2 := mq (R.mono (div_le_div_of_nonneg_left y0 l0 l'))
  exact le_antisymm (g2.trans same.ge) g1

end KC.SoftFull

#print axioms KC.SoftFull.soft_never_wrong
