import KC.MeanFull
import One.Spec

/-!
# The fast plan for one output: products of bf16 numbers added in fp64, with a bound

The same tree as for the mean (256 threads, 8 rounds), now with products. In the theorem at the end: products are exact in fp64, no sum
overflows, nothing is lost to underflow, every product is added once, and the bound with all its roundings, whether or not the compiler
draws the last multiplication of the bound into the subtraction and the addition that follow (fused multiply-add).
What fp64 has to do is the hypothesis `F64`; it stands in the statements and is not an axiom.
-/

namespace KC.DotFull

open KC.TreeSum KC.MeanFull

/-- What is assumed about rounding to fp64 (IEEE 754, to nearest, subnormal numbers kept). `grid`: a multiple of `2^q` stays one. -/
structure F64 (r : ℝ → ℝ) : Prop where
  near : ∀ v, |v| ≤ two (1023) → |r v - v| ≤ max (two (-53) * |v|) (two (-1075))
  exact : ∀ m q : ℤ, |m| ≤ 2 ^ 53 → -1074 ≤ q → q ≤ 970 → r (m * two q) = m * two q
  grid : ∀ v, ∀ q : ℤ, -1074 ≤ q → |v| ≤ two (1023) → (∃ k : ℤ, v = k * two q) → ∃ k : ℤ, r v = k * two q
  mono : Monotone r
  idem : ∀ v, r (r v) = r v

theorem F64.ieee {r : ℝ → ℝ} (R : F64 r) : IEEE64 r :=
  ⟨R.near, R.exact, fun v h g => R.grid v (-149) (by norm_num) h g, R.mono, R.idem⟩

/-- A multiple of `2^-266`: every product of two bf16 numbers is one. -/
def G (v : ℝ) : Prop := ∃ k : ℤ, v = k * two (-266)

theorem G.add {x y : ℝ} (h : G x) (g : G y) : G (x + y) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := g
  exact ⟨a + b, by push_cast; ring⟩

theorem G.abs {x : ℝ} (h : G x) : G |x| := by
  obtain ⟨a, rfl⟩ := h
  refine ⟨|a|, ?_⟩
  rw [abs_mul, abs_of_pos (two_pos (-266)), Int.cast_abs]

theorem G.big {x : ℝ} (h : G x) (n : x ≠ 0) : two (-266) ≤ |x| := by
  obtain ⟨a, rfl⟩ := h
  have a0 : a ≠ 0 := by rintro rfl; simp at n
  have a1 : (1:ℝ) ≤ |(a:ℝ)| := by exact_mod_cast Int.one_le_abs a0
  have p : (0:ℝ) < two (-266) := two_pos _
  rw [abs_mul, abs_of_pos p]
  nlinarith

/-! ## Products of bf16 numbers -/

/-- The value of a finite bf16 number. -/
noncomputable def val (a : BitVec 16) : ℝ := One.units a * two (-133)

theorem size_form {a : BitVec 16} (h : One.Finite a) : ∃ m k : ℕ, m < 2 ^ 8 ∧ k ≤ 253 ∧ One.size a = m * 2 ^ k := by
  have f : One.frac a < 2 ^ 7 := Nat.mod_lt _ (by norm_num)
  unfold One.Finite at h
  unfold One.size
  split_ifs with e
  · exact ⟨One.frac a, 0, by omega, by omega, by simp⟩
  · exact ⟨2 ^ 7 + One.frac a, One.expo a - 1, by omega, by omega, rfl⟩

/-- A product has at most 16 significant bits. -/
theorem prod_form {a b : BitVec 16} (ha : One.Finite a) (hb : One.Finite b) :
    ∃ m q : ℤ, |m| < 2 ^ 16 ∧ -266 ≤ q ∧ q ≤ 240 ∧ val a * val b = m * two q := by
  obtain ⟨m, k, hm, hk, e⟩ := size_form ha
  obtain ⟨n, l, hn, hl, g⟩ := size_form hb
  have A : ∃ m' : ℤ, |m'| < 2 ^ 8 ∧ One.units a = m' * 2 ^ k := by
    unfold One.units; rw [e]; split_ifs
    · exact ⟨-m, by rw [abs_neg, Nat.abs_cast]; exact_mod_cast hm, by push_cast; ring⟩
    · exact ⟨m, by rw [Nat.abs_cast]; exact_mod_cast hm, by push_cast; ring⟩
  have B : ∃ n' : ℤ, |n'| < 2 ^ 8 ∧ One.units b = n' * 2 ^ l := by
    unfold One.units; rw [g]; split_ifs
    · exact ⟨-n, by rw [abs_neg, Nat.abs_cast]; exact_mod_cast hn, by push_cast; ring⟩
    · exact ⟨n, by rw [Nat.abs_cast]; exact_mod_cast hn, by push_cast; ring⟩
  obtain ⟨m', hm', ea⟩ := A
  obtain ⟨n', hn', eb⟩ := B
  refine ⟨m' * n', (k:ℤ) + l - 266, ?_, by omega, by omega, ?_⟩
  · rw [abs_mul]
    calc |m'| * |n'| < 2 ^ 8 * 2 ^ 8 := mul_lt_mul'' hm' hn' (abs_nonneg _) (abs_nonneg _)
      _ = 2 ^ 16 := by norm_num
  · unfold val
    rw [ea, eb, show ((k:ℤ) + l - 266) = (k:ℤ) + ((l:ℤ) + (-133 + -133)) by ring, ← two_add, ← two_add, ← two_add, two_nat, two_nat]
    push_cast; ring

/-- fp64 multiplies two bf16 numbers without any error. -/
theorem prod_exact {r : ℝ → ℝ} (R : F64 r) {a b : BitVec 16} (ha : One.Finite a) (hb : One.Finite b) : r (val a * val b) = val a * val b := by
  obtain ⟨m, q, hm, h1, h2, e⟩ := prod_form ha hb
  rw [e]; exact R.exact m q (hm.le.trans (by norm_num)) (by omega) (by omega)

/-- So a fused multiply-add gives the same bits as a multiplication and an addition. -/
theorem fused_same {r : ℝ → ℝ} (R : F64 r) {a b : BitVec 16} (ha : One.Finite a) (hb : One.Finite b) (s : ℝ) :
    r (s + r (val a * val b)) = r (s + val a * val b) := by rw [prod_exact R ha hb]

theorem prod_grid {a b : BitVec 16} (ha : One.Finite a) (hb : One.Finite b) : G (val a * val b) := by
  obtain ⟨m, q, _, h1, _, e⟩ := prod_form ha hb
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q + 266 by omega)
  refine ⟨m * 2 ^ k, ?_⟩
  rw [e, show q = (k : ℤ) + (-266) by omega, ← two_add, two_nat]
  push_cast; ring

theorem prod_le {a b : BitVec 16} (ha : One.Finite a) (hb : One.Finite b) : |val a * val b| ≤ two (256) := by
  obtain ⟨m, q, hm, _, h2, e⟩ := prod_form ha hb
  have w : |(m:ℝ)| ≤ two (16) := by
    have : ((|m| : ℤ) : ℝ) ≤ ((2 ^ 16 : ℤ) : ℝ) := by exact_mod_cast hm.le
    rw [Int.cast_abs] at this
    have k : two (16) = 2 ^ 16 := by exact_mod_cast two_nat 16
    rw [k]; exact_mod_cast this
  rw [e, abs_mul, abs_of_pos (two_pos q)]
  calc |(m:ℝ)| * two q ≤ two (16) * two (240) := mul_le_mul w (two_mono h2) (two_pos _).le (two_pos _).le
    _ = two (256) := by rw [two_add]; norm_num

/-! ## The sums stay in the range -/

theorem absT_G {t : T} (h : Leaves G t) : Leaves G (absT t) := by
  induction t with
  | leaf x => exact G.abs h
  | node a b ha hb => exact ⟨ha h.1, hb h.2⟩

theorem cut_eq {r : ℝ → ℝ} (R : F64 r) {v : ℝ} (g : G v) (h : |v| ≤ two (1023)) : cut r v = r v := by
  unfold cut
  split_ifs with c
  · rfl
  · by_cases v0 : v = 0
    · rw [v0, R.ieee.zero]
    · exact absurd ⟨(two_mono (by norm_num)).trans (g.big v0), h⟩ c

theorem stays {r : ℝ → ℝ} (R : F64 r) (t : T) (hg : Leaves G t) (hd : (1 + two (-53)) ^ t.depth ≤ 2)
    (ha : t.abs ≤ two (1022)) : t.fl r = t.fl (cut r) ∧ G (t.fl r) := by
  induction t with
  | leaf x => exact ⟨rfl, hg⟩
  | node a b iha ihb =>
    have one : (1:ℝ) ≤ 1 + two (-53) := by linarith [two_pos (-53)]
    have da : (1 + two (-53)) ^ a.depth ≤ 2 := (pow_le_pow_right₀ one (by simp only [T.depth]; omega)).trans hd
    have db : (1 + two (-53)) ^ b.depth ≤ 2 := (pow_le_pow_right₀ one (by simp only [T.depth]; omega)).trans hd
    have a0 := abs_nonneg' a
    have b0 := abs_nonneg' b
    simp only [T.abs] at ha
    obtain ⟨ea, ga⟩ := iha hg.1 da (by linarith)
    obtain ⟨eb, gb⟩ := ihb hg.2 db (by linarith)
    have la := fl_le R.ieee a da
    have lb := fl_le R.ieee b db
    rw [← ea] at la
    rw [← eb] at lb
    have g := ga.add gb
    have top : |a.fl r + b.fl r| ≤ two (1023) := by
      have : two (1023) = 2 * two (1022) := by rw [two_double]; norm_num
      rw [this]
      exact (abs_add_le _ _).trans (by linarith)
    refine ⟨?_, R.grid _ (-266) (by norm_num) top g⟩
    simp only [T.fl]
    rw [← ea, ← eb, cut_eq R g top]

/-! ## The bound -/

/-- What the constant 1.01 has to be. The program has the bits 0x3ff028f5c28f5c29; any number this close would do. -/
def Near101 (k : ℝ) : Prop := 0.99999 * 1.01 ≤ k ∧ k ≤ 1.00001 * 1.01

/-- `k * (double)(h + 4) * 0x1p-53`, from left to right, every step rounded. -/
noncomputable def coef (r : ℝ → ℝ) (k : ℝ) (h : ℕ) : ℝ := r (r (k * ((h + 4 : ℕ) : ℝ)) * two (-53))

theorem coef_size {r : ℝ → ℝ} (R : IEEE64 r) {k : ℝ} (c : Near101 k) {h : ℕ} (hh : h ≤ 2 ^ 33) :
    1.0095 * ((h + 4 : ℕ) : ℝ) * two (-53) ≤ coef r k h ∧ coef r k h ≤ 1 / 2 := by
  have H1 : (4:ℝ) ≤ ((h + 4 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg h : (0:ℝ) ≤ h)]
  have H2 : ((h + 4 : ℕ) : ℝ) ≤ 2 ^ 34 := by
    have : h + 4 ≤ 2 ^ 34 := by omega
    exact_mod_cast this
  unfold coef
  set H := ((h + 4 : ℕ) : ℝ)
  have low : two (-1022) ≤ 1 / 2 ^ 60 := by rw [← two_60]; exact two_mono (by norm_num)
  have high : (2:ℝ) ^ 40 ≤ two (1023) := by rw [← two40]; exact two_mono (by norm_num)
  unfold Near101 at c
  set c1 := k
  have p : 1 ≤ c1 * H ∧ c1 * H ≤ 2 ^ 40 := by constructor <;> nlinarith [c.1, c.2]
  have d := R.pos (v := c1 * H) (low.trans (le_trans (by norm_num) p.1)) (p.2.trans high)
  set c2 := r (c1 * H)
  have d1 : 1.0099 * H ≤ c2 := by nlinarith [c.1, d.1]
  have d2 : c2 ≤ 1.0101 * H := by nlinarith [c.2, d.2]
  have e := R.pos (v := c2 * two (-53))
    (low.trans (by rw [u53]; norm_num; linarith))
    (le_trans (by rw [u53]; norm_num; linarith) high)
  have u0 : (0:ℝ) < two (-53) := two_pos _
  constructor
  · have := mul_le_mul_of_nonneg_right d1 u0.le
    nlinarith [e.1, mul_pos (by linarith : (0:ℝ) < H) u0]
  · have := mul_le_mul_of_nonneg_right (d2.trans (mul_le_mul_of_nonneg_left H2 (by norm_num))) u0.le
    have k : (1.0101 * 2 ^ 34 : ℝ) * two (-53) ≤ 1 / 4 := by rw [u53]; norm_num
    linarith [e.2]

/-- The bound as the program has it: rounded, or not rounded because the compiler fused it with what follows. -/
def Fence (r : ℝ → ℝ) (k : ℝ) (h : ℕ) (a e : ℝ) : Prop := e = r (coef r k h * a) ∨ e = coef r k h * a

theorem fence_size {r : ℝ → ℝ} (R : IEEE64 r) {k1 : ℝ} (K1 : Near101 k1) {h : ℕ} (hh : h ≤ 2 ^ 33) {a e : ℝ} (a1 : two (-266) ≤ a) (a2 : a ≤ two (1000)) (he : Fence r k1 h a e) :
    1.009 * ((h + 4 : ℕ) : ℝ) * two (-53) * a ≤ e ∧ e ≤ a := by
  obtain ⟨e1, e2⟩ := coef_size R K1 hh
  have H1 : (4:ℝ) ≤ ((h + 4 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg h : (0:ℝ) ≤ h)]
  set H := ((h + 4 : ℕ) : ℝ)
  set c := coef r k1 h
  have u0 : (0:ℝ) < two (-53) := two_pos _
  have a0 : 0 < a := lt_of_lt_of_le (two_pos _) a1
  have k : 0 < H * two (-53) * a := mul_pos (mul_pos (by linarith) u0) a0
  have m := mul_le_mul_of_nonneg_right e1 a0.le
  have m2 := mul_le_mul_of_nonneg_right e2 a0.le
  have e3 : two (-53) ≤ c := by nlinarith
  have f := R.pos (v := c * a)
    (calc two (-1022) ≤ two (-53) * two (-266) := by rw [two_add]; exact two_mono (by norm_num)
      _ ≤ c * a := mul_le_mul e3 a1 (two_pos _).le (u0.le.trans e3))
    (calc c * a ≤ a := by linarith
      _ ≤ two (1023) := a2.trans (two_mono (by norm_num)))
  rcases he with rfl | rfl
  · constructor
    · nlinarith [f.1]
    · nlinarith [f.2]
  · constructor <;> linarith

/-- The two ends, rounded, still hold the exact sum. -/
theorem ends {r : ℝ → ℝ} (R : IEEE64 r) {k1 : ℝ} (K1 : Near101 k1) {s S a e : ℝ} {h : ℕ} (hh : h ≤ 2 ^ 33) (a1 : two (-266) ≤ a) (a2 : a ≤ two (1000)) (he : Fence r k1 h a e)
    (hs : |s| ≤ 1.003 * a) (err : |s - S| ≤ 1.003 * (h * two (-53)) * a) : r (s - e) ≤ S ∧ S ≤ r (s + e) := by
  obtain ⟨f1, f2⟩ := fence_size R K1 hh a1 a2 he
  have u0 : (0:ℝ) < two (-53) := two_pos _
  have a0 : 0 < a := lt_of_lt_of_le (two_pos _) a1
  set w := two (-53) * a with hw
  have w0 : 0 < w := mul_pos u0 a0
  have h0 : (0:ℝ) ≤ h := Nat.cast_nonneg h
  have f1' : 1.009 * ((h:ℝ) + 4) * w ≤ e := by rw [hw]; push_cast at f1; linarith [f1]
  have err' : |s - S| ≤ 1.003 * h * w := by rw [hw]; linarith [err]
  have e0 : 0 ≤ e := le_trans (by positivity) f1'
  have big : two (1000) * 3 ≤ two (1023) := by
    have : two (1023) = two (1000) * two (23) := by rw [two_add]; norm_num
    rw [this]
    have k : two (23) = 2 ^ 23 := by exact_mod_cast two_nat 23
    rw [k]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_pos _).le
  have tiny : two (-1075) ≤ w := by
    calc two (-1075) ≤ two (-53) * two (-266) := by rw [two_add]; exact two_mono (by norm_num)
      _ ≤ w := mul_le_mul_of_nonneg_left a1 u0.le
  have q := abs_le.mp err'
  have near : ∀ v, |v| ≤ |s| + e → |r v - v| ≤ 2.003 * w := by
    intro v hv
    have t : |v| ≤ 2.003 * a := by linarith
    have t3 : |v| ≤ two (1023) := by linarith
    refine (R.near v t3).trans (max_le ?_ (by linarith))
    calc two (-53) * |v| ≤ two (-53) * (2.003 * a) := mul_le_mul_of_nonneg_left t u0.le
      _ = 2.003 * w := by rw [hw]; ring
  have n1 := abs_le.mp (near (s - e) (by have := abs_sub s e; rwa [abs_of_nonneg e0] at this))
  have n2 := abs_le.mp (near (s + e) (by have := abs_add_le s e; rwa [abs_of_nonneg e0] at this))
  have hw0 : 0 ≤ (h:ℝ) * w := by positivity
  constructor <;> nlinarith [n1.2, n2.1, q.1, q.2]

/-! ## The theorem -/

/-- Any shape of additions of depth at most `h`: the exact sum lies between the ends. -/
theorem tree_ends {r : ℝ → ℝ} (R : F64 r) {k1 : ℝ} (K1 : Near101 k1) (t : T) (h : ℕ) (h33 : h ≤ 2 ^ 33) (dep : t.depth ≤ h) (lv : Leaves G t) (top : t.abs ≤ two (296))
    {e : ℝ} (a0 : t.flabs r ≠ 0) (he : Fence r k1 h (t.flabs r) e) : r (t.fl r - e) ≤ t.sum ∧ t.sum ≤ r (t.fl r + e) := by
  have u0 : (0:ℝ) ≤ two (-53) := (two_pos _).le
  have hu : (h:ℝ) * two (-53) ≤ 1 / 1000 := by
    have : (h:ℝ) ≤ 2 ^ 33 := by exact_mod_cast h33
    calc (h:ℝ) * two (-53) ≤ 2 ^ 33 * two (-53) := mul_le_mul_of_nonneg_right this u0
      _ ≤ 1 / 1000 := by rw [u53]; norm_num
  have td : (t.depth:ℝ) * two (-53) ≤ 1 / 1000 := (mul_le_mul_of_nonneg_right (by exact_mod_cast dep) u0).trans hu
  have pw : (1 + two (-53)) ^ t.depth ≤ 2 := by
    have := pow_up u0 t.depth
    have p : 0 ≤ (1 + two (-53)) ^ t.depth := pow_nonneg (by linarith) _
    nlinarith
  have top' : t.abs ≤ two (1022) := top.trans (two_mono (by norm_num))
  have es := (stays R t lv pw top').1
  have ga := stays R (absT t) (absT_G lv) (by rwa [absT_depth]) (by rwa [absT_abs])
  rw [absT_fl, absT_fl] at ga
  obtain ⟨ea, gr⟩ := ga
  have A := flabs_ge u0 (by rw [u53]; norm_num) (cut_rel R.ieee) t
  have err := error_by_computed u0 (cut_rel R.ieee) t h dep hu
  have ub : t.flabs (cut r) ≤ 2 * t.abs := by
    have := fl_le R.ieee (absT t) (by rwa [absT_depth])
    rw [absT_fl, absT_abs] at this
    exact (le_abs_self _).trans this
  rw [← ea] at A err ub
  rw [← es] at err
  generalize t.flabs r = a at *
  generalize t.fl r = s at *
  have an : 0 ≤ a := A.1
  have a1 : two (-266) ≤ a := by have := gr.big a0; rwa [abs_of_nonneg A.1] at this
  have a2 : a ≤ two (1000) := by
    calc a ≤ 2 * two (296) := ub.trans (by linarith)
      _ = two (297) := by rw [two_double]; norm_num
      _ ≤ _ := two_mono (by norm_num)
  have low : 0.999 * t.abs ≤ a := by
    have b := one_add_mul_le_pow (a := -two (-53)) (by rw [u53]; norm_num) t.depth
    have : (0.999:ℝ) ≤ (1 - two (-53)) ^ t.depth := by rw [sub_eq_add_neg]; linarith
    exact (mul_le_mul_of_nonneg_right this (abs_nonneg' t)).trans A.2
  have hs : |s| ≤ 1.003 * a := by
    have z := abs_sum_le t
    have : s = (s - t.sum) + t.sum := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    have k : 1.003 * ((h:ℝ) * two (-53)) * a ≤ 1.003 * (1 / 1000) * a := by
      have := mul_le_mul_of_nonneg_right hu an
      linarith
    have err' : |s - t.sum| ≤ 1.003 * ((h:ℝ) * two (-53)) * a := err
    nlinarith
  exact ends R.ieee K1 h33 a1 a2 he hs err

/-- The exact sum of the products lies between the two ends as the kernel computes them. Up to `2^40` products of finite bf16 numbers, subnormal ones included. -/
theorem dot_between {r : ℝ → ℝ} (R : F64 r) {k1 : ℝ} (K1 : Near101 k1) (x y : ℕ → BitVec 16) (n : ℕ) (n2 : n ≤ 2 ^ 40) (hx : ∀ i < n, One.Finite (x i) ∧ One.Finite (y i)) :
    let t := kernel (fun i => r (val (x i) * val (y i))) n
    ∀ e, Fence r k1 ((n + 255) / 256 + 8) (t.flabs r) e → t.flabs r ≠ 0 →
      r (t.fl r - e) ≤ ∑ i ∈ Finset.range n, val (x i) * val (y i) ∧ ∑ i ∈ Finset.range n, val (x i) * val (y i) ≤ r (t.fl r + e) := by
  intro t e he a0
  have P : ∀ i < n, r (val (x i) * val (y i)) = val (x i) * val (y i) := fun i hi => prod_exact R (hx i hi).1 (hx i hi).2
  have top : t.abs ≤ two (296) := by
    rw [← total_abs, kernel_total abs_zero _ n]
    calc ∑ i ∈ Finset.range n, |r (val (x i) * val (y i))| ≤ ∑ _i ∈ Finset.range n, two (256) :=
          Finset.sum_le_sum fun i hi => by
            have hi := Finset.mem_range.mp hi
            rw [P i hi]; exact prod_le (hx i hi).1 (hx i hi).2
      _ = n * two (256) := by simp
      _ ≤ two (40) * two (256) := by
          refine mul_le_mul_of_nonneg_right ?_ (two_pos _).le
          rw [two40]
          exact_mod_cast n2
      _ = two (296) := by rw [two_add]; norm_num
  have sum : t.sum = ∑ i ∈ Finset.range n, val (x i) * val (y i) := by
    rw [← total_sum]
    refine (kernel_total rfl _ n).trans (Finset.sum_congr rfl fun i hi => P i (Finset.mem_range.mp hi))
  have lv : Leaves G t := rounds_leaves 8 _ fun c => chain_leaves ⟨0, by simp⟩ _ n c _ fun i hi => by
    rw [P i hi]; exact prod_grid (hx i hi).1 (hx i hi).2
  rw [← sum]
  exact tree_ends R K1 t _ (by omega) (kernel_depth _ n) lv top a0 he

/-- **The fast plan is never wrong when it decides**, for up to `2^40` products of finite bf16 numbers, subnormal ones included.
`s` and `a` are the sums as the kernel computes them, `e` its bound (fused or not). `q` is any rounding that keeps the order: if both ends
give the same number, the exact sum rounded once gives it. -/
theorem dot_never_wrong {β : Type*} [PartialOrder β] {r : ℝ → ℝ} (R : F64 r) {k1 : ℝ} (K1 : Near101 k1) {q : ℝ → β} (mq : Monotone q)
    (x y : ℕ → BitVec 16) (n : ℕ) (n2 : n ≤ 2 ^ 40) (hx : ∀ i < n, One.Finite (x i) ∧ One.Finite (y i)) :
    let t := kernel (fun i => r (val (x i) * val (y i))) n
    let s := t.fl r
    let a := t.flabs r
    ∀ e, Fence r k1 ((n + 255) / 256 + 8) a e → a ≠ 0 → q (r (s - e)) = q (r (s + e)) →
      q (∑ i ∈ Finset.range n, val (x i) * val (y i)) = q (r (s - e)) := by
  intro t s a e he a0 same
  obtain ⟨l, u⟩ := dot_between R K1 x y n n2 hx e he a0
  exact decided q mq l u same

end KC.DotFull

#print axioms KC.DotFull.fused_same
#print axioms KC.DotFull.dot_never_wrong
