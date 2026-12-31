import KC.MeanOne

/-!
# The mean by 256 threads, with every number of the program

Nothing is left to a calculation on paper here except what fp64 is: `IEEE64` lists what is assumed about it.
In the theorem at the end: the shape of the additions, the bound `1.01 * (h + 4) * 2^-53 * a` as the program computes it (with all its roundings),
no overflow, no underflow, fp32 numbers taken over without loss, and how many numbers there may be: `n ≤ 2^40`.
-/

namespace KC.MeanFull

open KC.TreeSum

/-- `2^k`, also for negative `k`. -/
noncomputable def two (k : ℤ) : ℝ := (2:ℝ) ^ k

theorem two_pos (k : ℤ) : 0 < two k := by unfold two; positivity
theorem two_add (a b : ℤ) : two a * two b = two (a + b) := (zpow_add₀ (by norm_num) a b).symm
theorem two_mono {a b : ℤ} (h : a ≤ b) : two a ≤ two b := zpow_le_zpow_right₀ (by norm_num) h
theorem two_nat (n : ℕ) : two (n : ℤ) = 2 ^ n := zpow_natCast _ _
theorem two_neg (n : ℕ) : two (-(n : ℤ)) = 1 / 2 ^ n := by unfold two; rw [zpow_neg, zpow_natCast, one_div]
theorem two_double (k : ℤ) : 2 * two k = two (k + 1) := by
  have := two_nat 1
  norm_num at this
  rw [add_comm, ← two_add, this]
theorem two24 : two 24 = 2 ^ 24 := by exact_mod_cast two_nat 24
theorem two40 : two 40 = 2 ^ 40 := by exact_mod_cast two_nat 40
theorem u53 : two (-53) = 1 / 2 ^ 53 := by exact_mod_cast two_neg 53
theorem two_60 : two (-60) = 1 / 2 ^ 60 := by exact_mod_cast two_neg 60

attribute [irreducible] two

/-- A multiple of `2^-149`, the last place of the smallest fp32 numbers. -/
def Grid (v : ℝ) : Prop := ∃ k : ℤ, v = k * two (-149)

/-- The finite numbers of fp32, subnormal ones included. -/
def Fp32 (x : ℝ) : Prop := ∃ m q : ℤ, |m| < 2 ^ 24 ∧ -149 ≤ q ∧ q ≤ 104 ∧ x = m * two q

/-- What is assumed about rounding to fp64 (IEEE 754, to nearest). -/
structure IEEE64 (r : ℝ → ℝ) : Prop where
  near : ∀ v, |v| ≤ two (1023) → |r v - v| ≤ max (two (-53) * |v|) (two (-1075))
  exact : ∀ m q : ℤ, |m| ≤ 2 ^ 53 → -1074 ≤ q → q ≤ 970 → r (m * two q) = m * two q
  grid : ∀ v, |v| ≤ two (1023) → Grid v → Grid (r v)
  mono : Monotone r
  idem : ∀ v, r (r v) = r v

/-- fp32 to fp64 loses nothing. -/
theorem fp32_exact {r : ℝ → ℝ} (R : IEEE64 r) {x : ℝ} (h : Fp32 x) : r x = x := by
  obtain ⟨m, q, hm, h1, h2, rfl⟩ := h
  exact R.exact m q (hm.le.trans (by norm_num)) (by omega) (by omega)

theorem Fp32.grid {x : ℝ} (h : Fp32 x) : Grid x := by
  obtain ⟨m, q, _, h1, _, rfl⟩ := h
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q + 149 by omega)
  refine ⟨m * 2 ^ k, ?_⟩
  have : q = (k : ℤ) + (-149) := by omega
  rw [this, ← two_add, two_nat]
  push_cast
  ring

theorem Fp32.le {x : ℝ} (h : Fp32 x) : |x| ≤ two (128) := by
  obtain ⟨m, q, hm, _, h2, rfl⟩ := h
  have a : |(m:ℝ)| ≤ two (24) := by
    have : ((|m| : ℤ) : ℝ) ≤ ((2 ^ 24 : ℤ) : ℝ) := by exact_mod_cast hm.le
    rw [Int.cast_abs] at this
    push_cast at this
    rw [two24]
    norm_num
    exact this
  have b : two q ≤ two (104) := two_mono h2
  have p : (0:ℝ) < two q := two_pos _
  rw [abs_mul, abs_of_pos p]
  calc |(m:ℝ)| * two q ≤ two (24) * two (104) := mul_le_mul a b p.le (two_pos _).le
    _ = two (128) := by rw [two_add]; norm_num

theorem Grid.add {x y : ℝ} (h : Grid x) (g : Grid y) : Grid (x + y) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := g
  exact ⟨a + b, by push_cast; ring⟩

theorem Grid.abs {x : ℝ} (h : Grid x) : Grid |x| := by
  obtain ⟨a, rfl⟩ := h
  refine ⟨|a|, ?_⟩
  rw [abs_mul, abs_of_pos (two_pos (-149)), Int.cast_abs]

theorem Grid.big {x : ℝ} (h : Grid x) (n : x ≠ 0) : two (-149) ≤ |x| := by
  obtain ⟨a, rfl⟩ := h
  have a0 : a ≠ 0 := by rintro rfl; simp at n
  have a1 : (1:ℝ) ≤ |(a:ℝ)| := by exact_mod_cast Int.one_le_abs a0
  have p : (0:ℝ) < two (-149) := two_pos _
  rw [abs_mul, abs_of_pos p]
  nlinarith

/-- In the normal range the error is relative. -/
theorem IEEE64.rel {r : ℝ → ℝ} (R : IEEE64 r) {v : ℝ} (h1 : two (-1022) ≤ |v|) (h2 : |v| ≤ two (1023)) :
    |r v - v| ≤ two (-53) * |v| := by
  refine (R.near v h2).trans (max_le le_rfl ?_)
  calc two (-1075) = two (-53) * two (-1022) := by rw [two_add]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (two_pos _).le

theorem IEEE64.zero {r : ℝ → ℝ} (R : IEEE64 r) : r 0 = 0 := by
  have := R.exact 0 0 (by norm_num) (by norm_num) (by norm_num)
  simpa using this

/-! ## Sums that stay in the range -/

def Leaves (P : ℝ → Prop) : T → Prop
  | .leaf x => P x
  | .node l r => Leaves P l ∧ Leaves P r

def absT : T → T
  | .leaf x => .leaf |x|
  | .node l r => .node (absT l) (absT r)

theorem absT_fl (r : ℝ → ℝ) (t : T) : (absT t).fl r = t.flabs r := by
  induction t with
  | leaf x => rfl
  | node a b ha hb => simp [absT, T.fl, T.flabs, ha, hb]

theorem absT_abs (t : T) : (absT t).abs = t.abs := by
  induction t with
  | leaf x => simp [absT, T.abs]
  | node a b ha hb => simp [absT, T.abs, ha, hb]

theorem absT_depth (t : T) : (absT t).depth = t.depth := by
  induction t with
  | leaf x => rfl
  | node a b ha hb => simp [absT, T.depth, ha, hb]

theorem absT_leaves {t : T} (h : Leaves Grid t) : Leaves Grid (absT t) := by
  induction t with
  | leaf x => exact Grid.abs h
  | node a b ha hb => exact ⟨ha h.1, hb h.2⟩

open Classical in
/-- `r` where fp64 has its full precision, exact elsewhere: the sums below never see the difference. -/
noncomputable def cut (r : ℝ → ℝ) (v : ℝ) : ℝ :=
  if two (-1022) ≤ |v| ∧ |v| ≤ two (1023) then r v else v

theorem cut_rel {r : ℝ → ℝ} (R : IEEE64 r) (v : ℝ) : |cut r v - v| ≤ two (-53) * |v| := by
  unfold cut
  split_ifs with h
  · exact R.rel h.1 h.2
  · simp only [sub_self, abs_zero]; exact mul_nonneg (two_pos _).le (abs_nonneg _)

theorem cut_eq {r : ℝ → ℝ} (R : IEEE64 r) {v : ℝ} (g : Grid v) (h : |v| ≤ two (1023)) : cut r v = r v := by
  unfold cut
  split_ifs with c
  · rfl
  · by_cases v0 : v = 0
    · rw [v0, R.zero]
    · exact absurd ⟨(two_mono (by norm_num)).trans (g.big v0), h⟩ c

theorem fl_le {r : ℝ → ℝ} (R : IEEE64 r) (t : T) (hd : (1 + two (-53)) ^ t.depth ≤ 2) : |t.fl (cut r)| ≤ 2 * t.abs := by
  have e := error_by_exact (two_pos _).le (cut_rel R) t
  have s := abs_sum_le t
  have a := abs_nonneg' t
  have : t.fl (cut r) = (t.fl (cut r) - t.sum) + t.sum := by ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  nlinarith

/-- No sum on the way leaves the range in which `r` has its full precision. -/
theorem stays {r : ℝ → ℝ} (R : IEEE64 r) (t : T) (hg : Leaves Grid t) (hd : (1 + two (-53)) ^ t.depth ≤ 2)
    (ha : t.abs ≤ two (1022)) : t.fl r = t.fl (cut r) ∧ Grid (t.fl r) := by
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
    have la := fl_le R a da
    have lb := fl_le R b db
    rw [← ea] at la
    rw [← eb] at lb
    have g := ga.add gb
    have top : |a.fl r + b.fl r| ≤ two (1023) := by
      have : two (1023) = 2 * two (1022) := by rw [two_double]; norm_num
      rw [this]
      exact (abs_add_le _ _).trans (by linarith)
    refine ⟨?_, R.grid _ top g⟩
    simp only [T.fl]
    rw [← ea, ← eb, cut_eq R g top]

/-! ## The shape of the additions in the program -/

/-- Thread `t`: starting from 0, the numbers `t, t + 256, ...` below `n`, one after the other. -/
noncomputable def chain (x : ℕ → ℝ) (n t : ℕ) : ℕ → T
  | 0 => .leaf 0
  | m + 1 => if t + 256 * m < n then .node (chain x n t m) (.leaf (x (t + 256 * m))) else chain x n t m

/-- `k` rounds of pairwise additions: `S[t] += S[t + 2^(k-1)]`, then with half the distance, down to 1. -/
def rounds : ℕ → (ℕ → T) → T
  | 0, f => f 0
  | k + 1, f => rounds k fun t => .node (f t) (f (t + 2 ^ k))

/-- The kernel: 256 threads, 8 rounds. -/
noncomputable def kernel (x : ℕ → ℝ) (n : ℕ) : T := rounds 8 fun t => chain x n t ((n + 255) / 256)

theorem chain_succ (x : ℕ → ℝ) (n t m : ℕ) : chain x n t (m + 1) =
    if t + 256 * m < n then .node (chain x n t m) (.leaf (x (t + 256 * m))) else chain x n t m := rfl

theorem chain_depth (x : ℕ → ℝ) (n t m : ℕ) : (chain x n t m).depth ≤ m := by
  induction m with
  | zero => simp [chain, T.depth]
  | succ m ih =>
    rw [chain_succ]
    split_ifs
    · simp only [T.depth]; omega
    · omega

theorem rounds_depth (k d : ℕ) (f : ℕ → T) (h : ∀ t, (f t).depth ≤ d) : (rounds k f).depth ≤ d + k := by
  induction k generalizing f d with
  | zero => simpa [rounds] using h 0
  | succ k ih =>
    have := ih (d + 1) (fun t => .node (f t) (f (t + 2 ^ k))) (fun t => by
      have := h t; have := h (t + 2 ^ k); simp only [T.depth]; omega)
    simp only [rounds]; omega

theorem kernel_depth (x : ℕ → ℝ) (n : ℕ) : (kernel x n).depth ≤ (n + 255) / 256 + 8 :=
  rounds_depth 8 _ _ fun t => chain_depth x n t _

/-- What holds for sums of leaves with any weight function `g` with `g 0 = 0`: for `sum` and `abs`. -/
def total (g : ℝ → ℝ) : T → ℝ
  | .leaf x => g x
  | .node l r => total g l + total g r

theorem total_sum (t : T) : total (fun x => x) t = t.sum := by
  induction t with
  | leaf x => rfl
  | node a b ha hb => simp [total, T.sum, ha, hb]

theorem total_abs (t : T) : total (fun x => |x|) t = t.abs := by
  induction t with
  | leaf x => rfl
  | node a b ha hb => simp [total, T.abs, ha, hb]

theorem chain_total {g : ℝ → ℝ} (g0 : g 0 = 0) (x : ℕ → ℝ) (n t m : ℕ) :
    total g (chain x n t m) = ∑ j ∈ Finset.range m, if t + 256 * j < n then g (x (t + 256 * j)) else 0 := by
  induction m with
  | zero => simp [chain, total, g0]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, chain_succ]
    split_ifs
    · simp [total]
    · simp

theorem rounds_total (g : ℝ → ℝ) (k : ℕ) (f : ℕ → T) : total g (rounds k f) = ∑ t ∈ Finset.range (2 ^ k), total g (f t) := by
  induction k generalizing f with
  | zero => simp [rounds]
  | succ k ih =>
    rw [rounds, ih, pow_succ, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by simp [total, add_comm]

theorem by_rows (F : ℕ → ℝ) (m : ℕ) : ∑ t ∈ Finset.range 256, ∑ j ∈ Finset.range m, F (t + 256 * j) = ∑ i ∈ Finset.range (256 * m), F i := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Finset.sum_range_succ _ m, Finset.sum_add_distrib]
    rw [ih, mul_add, mul_one, Finset.sum_range_add]
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun t _ => congrArg F (Nat.add_comm _ _))

/-- Every number is added exactly once. -/
theorem kernel_total {g : ℝ → ℝ} (g0 : g 0 = 0) (x : ℕ → ℝ) (n : ℕ) : total g (kernel x n) = ∑ i ∈ Finset.range n, g (x i) := by
  unfold kernel
  rw [rounds_total]
  simp only [chain_total g0]
  rw [show (2:ℕ) ^ 8 = 256 by norm_num, by_rows (fun i => if i < n then g (x i) else 0)]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem chain_leaves {P : ℝ → Prop} (p0 : P 0) (x : ℕ → ℝ) (n t m : ℕ) (h : ∀ i < n, P (x i)) : Leaves P (chain x n t m) := by
  induction m with
  | zero => exact p0
  | succ m ih =>
    rw [chain_succ]
    split_ifs with c
    · exact ⟨ih, h _ c⟩
    · exact ih

theorem rounds_leaves {P : ℝ → Prop} (k : ℕ) (f : ℕ → T) (h : ∀ t, Leaves P (f t)) : Leaves P (rounds k f) := by
  induction k generalizing f with
  | zero => exact h 0
  | succ k ih => exact ih _ fun t => ⟨h t, h _⟩

/-! ## The bound as the program computes it -/

/-- `1.01 * (double)(h + 4) * 0x1p-53 * a`, from left to right, every step rounded. -/
noncomputable def fence (r : ℝ → ℝ) (h : ℕ) (a : ℝ) : ℝ := r (r (r (r 1.01 * ((h + 4 : ℕ) : ℝ)) * two (-53)) * a)

theorem IEEE64.pos {r : ℝ → ℝ} (R : IEEE64 r) {v : ℝ} (h1 : two (-1022) ≤ v) (h2 : v ≤ two (1023)) :
    0.99999 * v ≤ r v ∧ r v ≤ 1.00001 * v := by
  have v0 : 0 < v := lt_of_lt_of_le (two_pos _) h1
  have q := R.rel (v := v) (by rwa [abs_of_pos v0]) (by rwa [abs_of_pos v0])
  rw [abs_of_pos v0] at q
  have u : two (-53) ≤ 0.00001 := by rw [u53]; norm_num
  have q := abs_le.mp (q.trans (mul_le_mul_of_nonneg_right u v0.le))
  constructor <;> linarith [q.1, q.2]

theorem fence_size {r : ℝ → ℝ} (R : IEEE64 r) {h : ℕ} (hh : h ≤ 2 ^ 33) {a : ℝ} (a1 : two (-149) ≤ a) (a2 : a ≤ two (1000)) :
    1.009 * ((h + 4 : ℕ) : ℝ) * two (-53) * a ≤ fence r h a ∧ fence r h a ≤ a := by
  have H1 : (4:ℝ) ≤ ((h + 4 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg h : (0:ℝ) ≤ h)]
  have H2 : ((h + 4 : ℕ) : ℝ) ≤ 2 ^ 34 := by
    have : h + 4 ≤ 2 ^ 34 := by omega
    exact_mod_cast this
  set H := ((h + 4 : ℕ) : ℝ)
  have low : two (-1022) ≤ 1 / 2 ^ 60 := by rw [← two_60]; exact two_mono (by norm_num)
  have high : (2:ℝ) ^ 40 ≤ two (1023) := by rw [← two40]; exact two_mono (by norm_num)
  have c := R.pos (v := 1.01) (low.trans (by norm_num)) (le_trans (by norm_num) high)
  set c1 := r 1.01
  have p : 1 ≤ c1 * H ∧ c1 * H ≤ 2 ^ 40 := by constructor <;> nlinarith [c.1, c.2]
  have d := R.pos (v := c1 * H) (low.trans (le_trans (by norm_num) p.1)) (p.2.trans high)
  set c2 := r (c1 * H)
  have d1 : 1.0099 * H ≤ c2 := by nlinarith [c.1, d.1]
  have d2 : c2 ≤ 1.0101 * H := by nlinarith [c.2, d.2]
  have e := R.pos (v := c2 * two (-53))
    (low.trans (by rw [u53]; norm_num; linarith))
    (le_trans (by rw [u53]; norm_num; linarith) high)
  set c3 := r (c2 * two (-53))
  have u0 : (0:ℝ) < two (-53) := two_pos _
  have a0 : 0 < a := lt_of_lt_of_le (two_pos _) a1
  have e1 : 1.0095 * H * two (-53) ≤ c3 := by
    have := mul_le_mul_of_nonneg_right d1 u0.le
    nlinarith [e.1, mul_pos (by linarith : (0:ℝ) < H) u0]
  have e2 : c3 ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right (d2.trans (mul_le_mul_of_nonneg_left H2 (by norm_num))) u0.le
    have k : (1.0101 * 2 ^ 34 : ℝ) * two (-53) ≤ 1 / 4 := by rw [u53]; norm_num
    linarith [e.2]
  have e3 : two (-53) ≤ c3 := by nlinarith
  have f := R.pos (v := c3 * a)
    (calc two (-1022) ≤ two (-53) * two (-149) := by
            rw [two_add]; exact two_mono (by norm_num)
      _ ≤ c3 * a := mul_le_mul e3 a1 (two_pos _).le (u0.le.trans e3))
    (calc c3 * a ≤ a := by nlinarith
      _ ≤ two (1023) := a2.trans (two_mono (by norm_num)))
  have g : fence r h a = r (c3 * a) := rfl
  rw [g]
  constructor
  · have := mul_le_mul_of_nonneg_right e1 a0.le
    have k : 0 < H * two (-53) * a := mul_pos (mul_pos (by linarith) u0) a0
    nlinarith [f.1]
  · nlinarith [f.2]

/-- The two ends, rounded, still hold the exact sum. -/
theorem ends {r : ℝ → ℝ} (R : IEEE64 r) {s S a : ℝ} {h : ℕ} (hh : h ≤ 2 ^ 33) (a1 : two (-149) ≤ a) (a2 : a ≤ two (1000))
    (hs : |s| ≤ 1.003 * a) (err : |s - S| ≤ 1.003 * (h * two (-53)) * a) :
    r (s - fence r h a) ≤ S ∧ S ≤ r (s + fence r h a) := by
  obtain ⟨f1, f2⟩ := fence_size R hh a1 a2
  set e := fence r h a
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
    calc two (-1075) ≤ two (-53) * two (-149) := by
          rw [two_add]; exact two_mono (by norm_num)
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

/-- The same for any shape of additions of depth at most `h`. -/
theorem tree_right {β : Type*} [PartialOrder β] {r : ℝ → ℝ} (R : IEEE64 r) {q : ℝ → β} (mq : Monotone q)
    (t : T) (h n : ℕ) (n1 : 1 ≤ n) (h33 : h ≤ 2 ^ 33) (dep : t.depth ≤ h) (lv : Leaves Grid t) (top : t.abs ≤ two (168))
    {s a : ℝ} (hs' : s = t.fl r) (ha' : a = t.flabs r) (a0 : a ≠ 0)
    (same : q (r (r (s - fence r h a) / n)) = q (r (r (s + fence r h a) / n))) :
    q (r (r t.sum / n)) = q (r (r (s - fence r h a) / n)) := by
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
  have top' : t.abs ≤ two (1022) := top.trans (two_mono (by norm_num))
  have es := (stays R t lv pw top').1
  have ga := stays R (absT t) (absT_leaves lv) (by rwa [absT_depth]) (by rwa [absT_abs])
  rw [absT_fl, absT_fl] at ga
  obtain ⟨ea, gr⟩ := ga
  have A := flabs_ge u0 (by rw [u53]; norm_num) (cut_rel R) t
  have err := error_by_computed u0 (cut_rel R) t h dep hu
  have ub : t.flabs (cut r) ≤ 2 * t.abs := by
    have := fl_le R (absT t) (by rwa [absT_depth])
    rw [absT_fl, absT_abs] at this
    exact (le_abs_self _).trans this
  rw [← ea, ← ha'] at A err ub
  rw [← es, ← hs'] at err
  rw [← ha'] at gr
  have an : 0 ≤ a := A.1
  have a1 : two (-149) ≤ a := by have := gr.big a0; rwa [abs_of_nonneg A.1] at this
  have a2 : a ≤ two (1000) := by
    calc a ≤ 2 * two (168) := ub.trans (by linarith)
      _ = two (169) := by rw [two_double]; norm_num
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
  obtain ⟨l, u⟩ := ends R h33 a1 a2 hs err
  exact MeanOne.mean_decided R.mono mq (by exact_mod_cast n1) (R.idem _) (R.idem _) l u same

/-- **The mean is never wrong when it is decided**, for up to `2^40` fp32 numbers, subnormal ones included.
`s` and `a` are the sums as the kernel computes them, `e` its bound. If both ends give the same fp32 number, that number is
the exact sum, rounded to fp64, divided by `n` in fp64, rounded to fp32. -/
theorem mean_never_wrong {β : Type*} [PartialOrder β] {r : ℝ → ℝ} (R : IEEE64 r) {q : ℝ → β} (mq : Monotone q)
    (x : ℕ → ℝ) (n : ℕ) (n1 : 1 ≤ n) (n2 : n ≤ 2 ^ 40) (hx : ∀ i < n, Fp32 (x i)) :
    let s := (kernel x n).fl r
    let a := (kernel x n).flabs r
    let e := fence r ((n + 255) / 256 + 8) a
    a ≠ 0 → q (r (r (s - e) / n)) = q (r (r (s + e) / n)) →
      q (r (r (∑ i ∈ Finset.range n, x i) / n)) = q (r (r (s - e) / n)) := by
  intro s a e a0 same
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
  rw [← sum]
  exact tree_right R mq (kernel x n) ((n + 255) / 256 + 8) n n1 (by omega) (kernel_depth x n)
    (rounds_leaves 8 _ fun c => chain_leaves ⟨0, by simp⟩ x n c _ fun i hi => (hx i hi).grid) top rfl rfl a0 same

end KC.MeanFull

#print axioms KC.MeanFull.fp32_exact
#print axioms KC.MeanFull.mean_never_wrong
