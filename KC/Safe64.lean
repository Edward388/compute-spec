import KC.Safe

/-!
# The norms computed in fp64: no assumption about underflow

Squares of bf16 numbers are 0 or lie between 2^-266 and 2^256, subnormal numbers included. fp64 reaches from 2^-1022 to 2^1023, so with up
to 2^20 = 1,048,576 entries nothing under- or overflows on the way to `H = 1.02 * |x| * |w|`, in any order of additions. The result may then be
rounded UP to fp32.
-/

namespace KC.Hw

/-- What fp64 rounding does to numbers that are not negative: error at most `u = 2^-53` times the number, for 0 and in the normal range. -/
def Fp64 (fl : ℝ → ℝ) : Prop :=
  ∀ v : ℝ, v = 0 ∨ ((2:ℝ) ^ (-1022 : ℤ) ≤ v ∧ v ≤ 2 ^ (1023 : ℤ)) → (1 - (1 / 2) ^ 53) * v ≤ fl v ∧ fl v ≤ (1 + (1 / 2) ^ 53) * v

/-- 0, or between two powers of two. -/
def Rg (a b : ℤ) (v : ℝ) : Prop := v = 0 ∨ ((2:ℝ) ^ a ≤ v ∧ v ≤ 2 ^ b)

theorem Rg.nonneg {a b : ℤ} {v : ℝ} (h : Rg a b v) : 0 ≤ v := by
  rcases h with q | q
  · exact q.ge
  · exact (by positivity : (0:ℝ) ≤ 2 ^ a).trans q.1

theorem Rg.fits {a b : ℤ} {v : ℝ} (h : Rg a b v) (ha : -1022 ≤ a) (hb : b ≤ 1023) : v = 0 ∨ ((2:ℝ) ^ (-1022 : ℤ) ≤ v ∧ v ≤ 2 ^ (1023 : ℤ)) := by
  rcases h with q | q
  · exact Or.inl q
  · exact Or.inr ⟨(zpow_le_zpow_right₀ (by norm_num) ha).trans q.1, q.2.trans (zpow_le_zpow_right₀ (by norm_num) hb)⟩

theorem Rg.round {fl : ℝ → ℝ} (hf : Fp64 fl) {a b : ℤ} {v : ℝ} (h : Rg a b v) (ha : -1022 ≤ a) (hb : b ≤ 1023) : Rg (a - 1) (b + 1) (fl v) := by
  obtain ⟨l, r⟩ := hf v (h.fits ha hb)
  have v0 := h.nonneg
  have u1 : ((1:ℝ) / 2) ^ 53 ≤ 1 / 2 := by norm_num
  rcases h with q | q
  · left; rw [q] at l r ⊢; simp only [mul_zero] at l r; exact le_antisymm r l
  · right
    rw [zpow_sub_one₀ (by norm_num), zpow_add_one₀ (by norm_num)]
    constructor
    · nlinarith [q.1]
    · nlinarith [q.2]

theorem Rg.sqrt {a b : ℤ} {v : ℝ} (h : Rg (2 * a) (2 * b) v) : Rg a b √v := by
  have e : ∀ x : ℤ, √((2:ℝ) ^ (2 * x)) = 2 ^ x := fun x => by
    rw [show (2:ℝ) ^ (2 * x) = (2 ^ x) ^ 2 by rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring]
    exact Real.sqrt_sq (by positivity)
  rcases h with q | q
  · left; rw [q, Real.sqrt_zero]
  · right; rw [← e a, ← e b]; exact ⟨Real.sqrt_le_sqrt q.1, Real.sqrt_le_sqrt q.2⟩

theorem Rg.mul {a b c d : ℤ} {v x : ℝ} (h : Rg a b v) (g : Rg c d x) : Rg (a + c) (b + d) (v * x) := by
  have g0 := g.nonneg
  rcases h with q | q
  · left; rw [q, zero_mul]
  · rcases g with p | p
    · left; rw [p, mul_zero]
    · right
      rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
      exact ⟨mul_le_mul q.1 p.1 (by positivity) ((by positivity : (0:ℝ) ≤ 2 ^ a).trans q.1), mul_le_mul q.2 p.2 g0 (by positivity)⟩

namespace STree
/-- Number of entries. -/
def size : STree → ℕ | leaf _ => 1 | node l r => l.size + r.size
/-- Every leaf is the square of a bf16 number. -/
def Squares : STree → Prop | leaf v => Rg (-266) 256 v | node l r => l.Squares ∧ r.Squares

theorem size_pos : ∀ s : STree, 1 ≤ s.size
  | leaf _ => le_rfl
  | node l r => (size_pos l).trans (Nat.le_add_right _ _)

theorem depth_le_size : ∀ s : STree, s.depth ≤ s.size
  | leaf _ => le_rfl
  | node l r => by
    have := depth_le_size l; have := depth_le_size r; have := size_pos l; have := size_pos r
    show max l.depth r.depth + 1 ≤ l.size + r.size; omega

theorem powers {m : ℕ} (h : m ≤ 2 ^ 20) : (1 / 2 : ℝ) ≤ (1 - (1 / 2) ^ 53) ^ m ∧ (1 + (1 / 2 : ℝ) ^ 53) ^ m ≤ 2 := by
  have hm : (m : ℝ) ≤ 2 ^ 20 := by exact_mod_cast h
  have b := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1 / 2) ^ 53 by norm_num) m
  rw [show (1:ℝ) + -(1 / 2) ^ 53 = 1 - (1 / 2) ^ 53 by ring] at b
  have lo : (1 / 2 : ℝ) ≤ (1 - (1 / 2) ^ 53) ^ m := by
    refine le_trans ?_ b
    have : (m : ℝ) * (1 / 2) ^ 53 ≤ 2 ^ 20 * (1 / 2) ^ 53 := mul_le_mul_of_nonneg_right hm (by positivity)
    norm_num at this ⊢; linarith
  refine ⟨lo, ?_⟩
  have pr : (1 - (1 / 2 : ℝ) ^ 53) ^ m * (1 + (1 / 2 : ℝ) ^ 53) ^ m ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have p0 : (0:ℝ) < (1 + (1 / 2 : ℝ) ^ 53) ^ m := by positivity
  nlinarith

/-- Nothing leaves the normal range of fp64, so every rounding on the way is a good one. -/
theorem fp64_ok {fl : ℝ → ℝ} (hf : Fp64 fl) : ∀ s : STree, s.Squares → s.size ≤ 2 ^ 20 →
    s.Ok fl ((1 / 2) ^ 53) ∧ (s.comp fl = 0 ∨ (1 - (1 / 2 : ℝ) ^ 53) ^ s.depth * 2 ^ (-266 : ℤ) ≤ s.comp fl) ∧
      0 ≤ s.comp fl ∧ s.comp fl ≤ s.size * ((1 + (1 / 2 : ℝ) ^ 53) ^ s.depth * 2 ^ (256 : ℤ))
  | leaf v, h, _ => by
    have h' : Rg (-266) 256 v := h
    obtain ⟨l, r⟩ := hf v (h'.fits (by norm_num) (by norm_num))
    have v0 := h'.nonneg
    have p0 : (0:ℝ) ≤ 1 - (1 / 2) ^ 53 := by norm_num
    refine ⟨⟨v0, l⟩, ?_, (mul_nonneg p0 v0).trans l, ?_⟩
    · rcases h' with q | q
      · left; show fl v = 0; rw [q] at l r ⊢; simp only [mul_zero] at l r; exact le_antisymm r l
      · right; show (1 - (1 / 2 : ℝ) ^ 53) ^ 1 * _ ≤ fl v
        rw [pow_one]; exact (mul_le_mul_of_nonneg_left q.1 p0).trans l
    · show fl v ≤ ((1 : ℕ) : ℝ) * ((1 + (1 / 2 : ℝ) ^ 53) ^ 1 * _)
      rw [pow_one, Nat.cast_one, one_mul]
      refine r.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rcases h' with q | q
      · rw [q]; positivity
      · exact q.2
  | node l r, h, hs => by
    have hs' : l.size + r.size ≤ 2 ^ 20 := hs
    obtain ⟨lo, ln, l0, lu⟩ := fp64_ok hf l h.1 (by omega)
    obtain ⟨ro, rn, r0, ru⟩ := fp64_ok hf r h.2 (by omega)
    set a := l.comp fl with ha
    set b := r.comp fl with hb
    set M := max l.depth r.depth with hM
    have dM : M + 1 ≤ 2 ^ 20 := (depth_le_size (node l r)).trans hs
    have p0 : (0:ℝ) ≤ 1 - (1 / 2) ^ 53 := by norm_num
    have p1 : (1:ℝ) - (1 / 2) ^ 53 ≤ 1 := by norm_num
    have g1 : (1:ℝ) ≤ 1 + (1 / 2) ^ 53 := by norm_num
    have low : a + b = 0 ∨ (1 - (1 / 2 : ℝ) ^ 53) ^ M * 2 ^ (-266 : ℤ) ≤ a + b := by
      have k : (0:ℝ) ≤ 2 ^ (-266 : ℤ) := by positivity
      rcases ln with q | q
      · rcases rn with p | p
        · left; rw [q, p, add_zero]
        · right
          have := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p0 p1 (le_max_right l.depth r.depth)) k
          linarith
      · right
        have := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p0 p1 (le_max_left l.depth r.depth)) k
        linarith
    have high : a + b ≤ (l.size + r.size : ℕ) * ((1 + (1 / 2 : ℝ) ^ 53) ^ M * 2 ^ (256 : ℤ)) := by
      have k : (0:ℝ) ≤ 2 ^ (256 : ℤ) := by positivity
      have x1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ g1 (le_max_left l.depth r.depth)) k) (Nat.cast_nonneg (α := ℝ) l.size)
      have x2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ g1 (le_max_right l.depth r.depth)) k) (Nat.cast_nonneg (α := ℝ) r.size)
      push_cast; rw [add_mul]; linarith
    obtain ⟨w1, w2⟩ := powers (m := M) (by omega)
    have fit : a + b = 0 ∨ ((2:ℝ) ^ (-1022 : ℤ) ≤ a + b ∧ a + b ≤ 2 ^ (1023 : ℤ)) := by
      rcases low with q | q
      · exact Or.inl q
      · right; constructor
        · refine le_trans ?_ q
          calc (2:ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-267 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
            _ = 1 / 2 * 2 ^ (-266 : ℤ) := by rw [show (-267 : ℤ) = -1 + -266 by norm_num, zpow_add₀ (by norm_num)]; norm_num
            _ ≤ _ := mul_le_mul_of_nonneg_right w1 (by positivity)
        · refine high.trans ?_
          have sz : ((l.size + r.size : ℕ) : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hs'
          calc ((l.size + r.size : ℕ) : ℝ) * ((1 + (1 / 2 : ℝ) ^ 53) ^ M * 2 ^ (256 : ℤ)) ≤ 2 ^ 20 * (2 * 2 ^ (256 : ℤ)) :=
                mul_le_mul sz (mul_le_mul_of_nonneg_right w2 (by positivity)) (by positivity) (by positivity)
            _ = 2 ^ (277 : ℤ) := by rw [show (277 : ℤ) = 20 + 1 + 256 by norm_num, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]; norm_num
            _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    obtain ⟨f1, f2⟩ := hf _ fit
    have ab0 : 0 ≤ a + b := add_nonneg l0 r0
    refine ⟨⟨lo, ro, f1⟩, ?_, (mul_nonneg p0 ab0).trans f1, ?_⟩
    · show fl (a + b) = 0 ∨ (1 - (1 / 2 : ℝ) ^ 53) ^ (M + 1) * _ ≤ fl (a + b)
      rcases low with q | q
      · left; rw [q] at f1 f2 ⊢; simp only [mul_zero] at f1 f2; exact le_antisymm f2 f1
      · right; rw [pow_succ']; rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left q p0).trans f1
    · show fl (a + b) ≤ ((l.size + r.size : ℕ) : ℝ) * ((1 + (1 / 2 : ℝ) ^ 53) ^ (M + 1) * _)
      refine f2.trans ((mul_le_mul_of_nonneg_left high (by positivity)).trans (le_of_eq ?_))
      rw [pow_succ]; ring

/-- The computed sum of squares is 0 or between 2^-268 and 2^278. -/
theorem fp64_range {fl : ℝ → ℝ} (hf : Fp64 fl) (s : STree) (h : s.Squares) (hs : s.size ≤ 2 ^ 20) : Rg (2 * -134) (2 * 139) (s.comp fl) := by
  obtain ⟨_, ln, _, lu⟩ := fp64_ok hf s h hs
  obtain ⟨w1, w2⟩ := powers (m := s.depth) (s.depth_le_size.trans hs)
  rcases ln with q | q
  · exact Or.inl q
  · right; constructor
    · refine le_trans ?_ q
      calc (2:ℝ) ^ (2 * -134 : ℤ) ≤ 2 ^ (-267 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ = 1 / 2 * 2 ^ (-266 : ℤ) := by rw [show (-267 : ℤ) = -1 + -266 by norm_num, zpow_add₀ (by norm_num)]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right w1 (by positivity)
    · refine lu.trans ?_
      have sz : (s.size : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hs
      calc (s.size : ℝ) * ((1 + (1 / 2 : ℝ) ^ 53) ^ s.depth * 2 ^ (256 : ℤ)) ≤ 2 ^ 20 * (2 * 2 ^ (256 : ℤ)) :=
            mul_le_mul sz (mul_le_mul_of_nonneg_right w2 (by positivity)) (by positivity) (by positivity)
        _ = 2 ^ (277 : ℤ) := by rw [show (277 : ℤ) = 20 + 1 + 256 by norm_num, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]; norm_num
        _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
end STree

/-- **The recommended way to get `H`.** bf16 inputs, both sums of squares, both square roots and the products computed in fp64, in any order,
up to 1,048,576 entries: `h = fl (k * fl (fl (sqrt X) * fl (sqrt Y)))`, where `k` is 1.02 in fp64. Any `H >= h` is safe, for example `h` rounded UP to
fp32. Nothing is assumed about underflow. `hT`: up to 14,128,181 steps of 8 products for window 36 (`euclid_steps`). -/
theorem never_wrong_fp64 {w c ew J n E K : ℕ} (z : Sizes w c ew J n E K) (b : ℤ) (l : List (Fin n → Num ℕ))
    (hl : l.length * n ≤ 2 ^ K) (ht : ∀ t ∈ l, ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E)
    (hm : ∀ t ∈ l, ∀ i, (t i).m = 0 ∨ 2 ^ w ≤ 4 * (t i).m) (hT : 128 * (l.length * (4 * (n + 1) + 2)) ≤ 2 ^ w)
    {L : List (Fin n → ℝ × ℝ)} (hL : List.Forall₂ (fun t f => ∀ i, val b (t i) = (f i).1 * (f i).2) l L)
    {fl : ℝ → ℝ} (hf : Fp64 fl) {sx sw : STree} (qx : sx.Squares) (qw : sw.Squares) (nx : sx.size ≤ 2 ^ 20) (nw : sw.size ≤ 2 ^ 20)
    (hx : sx.sum = (L.map fun f => ∑ i, (f i).1 ^ 2).sum) (hw : sw.sum = (L.map fun f => ∑ i, (f i).2 ^ 2).sum)
    {k : ℝ} (k1 : 1.02 * (1 - (1 / 2) ^ 53) ≤ k) (k2 : k ≤ 2) {H : ℝ}
    (hH : fl (k * fl (fl √(sx.comp fl) * fl √(sw.comp fl))) ≤ H) {R : ℝ → ℝ} (hR : Monotone R) {y : ℝ} :
    let r := runUnit w c ew J l Acc.zero
    let err : ℝ := if r.flag = 0 then 0 else l.length * stepErr w n H
    certify R (val b r.num) err err = some y → y = R (l.map fun t => ∑ i, val b (t i)).sum := by
  have p0 : (0:ℝ) ≤ 1 - (1 / 2) ^ 53 := by norm_num
  have x1 := (sx.fp64_range hf qx nx).sqrt
  have w1 := (sw.fp64_range hf qw nw).sqrt
  have x2 := (hf _ (x1.fits (by norm_num) (by norm_num))).1
  have w2 := (hf _ (w1.fits (by norm_num) (by norm_num))).1
  have x3 := x1.round hf (by norm_num) (by norm_num)
  have w3 := w1.round hf (by norm_num) (by norm_num)
  have m1 := x3.mul w3
  have m2 := (hf _ (m1.fits (by norm_num) (by norm_num))).1
  have m3 := m1.round hf (by norm_num) (by norm_num)
  have kr : Rg 0 1 k := by
    right; rw [zpow_zero, zpow_one]; refine ⟨le_trans ?_ k1, k2⟩; norm_num
  have h1 := (hf _ ((kr.mul m3).fits (by norm_num) (by norm_num))).1
  set X := √(sx.comp fl) with hX
  set Y := √(sw.comp fl) with hY
  have X0 : 0 ≤ X := Real.sqrt_nonneg _
  have Y0 : 0 ≤ Y := Real.sqrt_nonneg _
  refine never_wrong_euclid_computed z b l hl ht hm hT hL (u := (1 / 2) ^ 53) (by positivity) (by norm_num) (STree.fp64_ok hf sx qx nx).1
    (STree.fp64_ok hf sw qw nw).1 hx hw (d := 2 ^ 20) (sx.depth_le_size.trans nx) (sw.depth_le_size.trans nw) (by norm_num) ?_ hR
  refine le_trans ?_ hH
  set u : ℝ := 1 - (1 / 2) ^ 53 with hu
  calc 1.02 * u ^ 5 * (X * Y) = u * ((1.02 * u) * (u * ((u * X) * (u * Y)))) := by ring
    _ ≤ u * (k * fl (fl X * fl Y)) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul k1 (le_trans ?_ m2) (by positivity) kr.nonneg) p0
      exact mul_le_mul_of_nonneg_left (mul_le_mul x2 w2 (by positivity) x3.nonneg) p0
    _ ≤ _ := h1

end KC.Hw

#print axioms KC.Hw.never_wrong_fp64
