import One.G.Trig

/-!
# sin and cos: the series, Horner, and the whole numbers beside it

* `sin_T`: for 0 ≤ ρ ≤ 1 there is T with sin ρ = ρ T, 0 ≤ T ≤ 1, and T within 2^-64 of 1 - (Horner of 11 steps, sin).
* `cos_T`: the same for cos ρ itself.
  Both from Mathlib's series of sin and cos and its bound for alternating series with falling terms.
* `gch_encl`: the two whole numbers of `gch` hold 2^64 (1 - T) between them, when Zl ≤ ρ² 2^64 ≤ Zu.
-/

set_option linter.all false
set_option maxRecDepth 20000

namespace One.G.TR

open Real One.F32 Finset

/-! ## The series -/

/-- the terms, without their signs: z^n / (2n + 1)! (cf = 0, sin) and z^n / (2n)! (cf = 1, cos) -/
noncomputable def fT (cf : ℕ) (z : ℝ) (n : ℕ) : ℝ := z ^ n / ((2 * n + 1 - cf).factorial : ℝ)

theorem fT_nonneg (cf : ℕ) {z : ℝ} (hz : 0 ≤ z) (n : ℕ) : 0 ≤ fT cf z n := by unfold fT; positivity

theorem fT_summable (cf : ℕ) (hcf : cf ≤ 1) {z : ℝ} (hz : 0 ≤ z) : Summable (fT cf z) := by
  refine Summable.of_nonneg_of_le (fT_nonneg cf hz) (fun n => ?_) (Real.summable_pow_div_factorial z)
  unfold fT
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact_mod_cast Nat.factorial_le (by omega)

theorem fT_anti (cf : ℕ) (hcf : cf ≤ 1) {z : ℝ} (hz : 0 ≤ z) (h1 : z ≤ 1) : Antitone (fT cf z) := by
  refine antitone_nat_of_succ_le (fun n => ?_)
  unfold fT
  have a : z ^ (n + 1) ≤ z ^ n := pow_le_pow_of_le_one hz h1 (by omega)
  have b : ((2 * n + 1 - cf).factorial : ℝ) ≤ ((2 * (n + 1) + 1 - cf).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  calc z ^ (n + 1) / ((2 * (n + 1) + 1 - cf).factorial : ℝ) ≤ z ^ n / ((2 * (n + 1) + 1 - cf).factorial : ℝ) := by
        gcongr
    _ ≤ z ^ n / ((2 * n + 1 - cf).factorial : ℝ) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity) b

/-- the sum of the alternating series -/
noncomputable def ST (cf : ℕ) (z : ℝ) : ℝ := ∑' n : ℕ, (-1) ^ n * fT cf z n

theorem ST_bound (cf : ℕ) (hcf : cf ≤ 1) {z : ℝ} (hz : 0 ≤ z) (h1 : z ≤ 1) (n : ℕ) :
    |ST cf z - ∑ i ∈ range n, (-1) ^ i * fT cf z i| ≤ fT cf z n :=
  alternating_series_error_bound _ (fT_anti cf hcf hz h1) (fT_summable cf hcf hz) n

theorem ST_le (cf : ℕ) (hcf : cf ≤ 1) {z : ℝ} (hz : 0 ≤ z) (h1 : z ≤ 1) : ST cf z ≤ 1 := by
  have := (fT_anti cf hcf hz h1).tendsto_le_alternating_series ((fT_summable cf hcf hz).tendsto_alternating_series_tsum) 0
  have e : ∑ i ∈ range (2 * 0 + 1), (-1) ^ i * fT cf z i = 1 := by
    simp [fT]
  rw [e] at this; exact this

theorem ST_ge (cf : ℕ) (hcf : cf ≤ 1) {z : ℝ} (hz : 0 ≤ z) (h1 : z ≤ 1) : 0 ≤ ST cf z := by
  have := (fT_anti cf hcf hz h1).alternating_series_le_tendsto ((fT_summable cf hcf hz).tendsto_alternating_series_tsum) 1
  have e : ∑ i ∈ range (2 * 1), (-1) ^ i * fT cf z i = 1 - z / ((3 - cf).factorial : ℝ) := by
    simp [fT, Finset.sum_range_succ]; interval_cases cf <;> norm_num <;> ring
  rw [e] at this
  refine le_trans ?_ this
  have : ((3 - cf).factorial : ℝ) ≥ 1 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [sub_nonneg, div_le_one (by linarith)]; linarith

theorem sin_ST (x : ℝ) : sin x = x * ST 0 (x ^ 2) := by
  have h1 := Real.hasSum_sin x
  have h2 := ((fT_summable 0 (by norm_num) (sq_nonneg x)).alternating).hasSum.mul_left x
  refine h1.unique (h2.congr_fun ?_)
  intro n; unfold fT; simp only [Nat.sub_zero]; rw [pow_succ, pow_mul]; ring

theorem cos_ST (x : ℝ) : cos x = ST 1 (x ^ 2) := by
  have h1 := Real.hasSum_cos x
  have h2 := ((fT_summable 1 le_rfl (sq_nonneg x)).alternating).hasSum
  refine h1.unique (h2.congr_fun ?_)
  intro n; unfold fT; rw [show 2 * n + 1 - 1 = 2 * n by omega, pow_mul]; ring

/-! ## Horner on g = 1 - h -/

noncomputable def cc (cf k : ℕ) : ℝ := (((2 * k - cf) * (2 * k - cf + 1) : ℕ) : ℝ)

noncomputable def gr (z : ℝ) (cf : ℕ) (l : List ℕ) (g : ℝ) : ℝ := l.foldl (fun (g : ℝ) (k : ℕ) => z * (1 - g) / cc cf k) g

theorem horner_sin (z : ℝ) : 1 - gr z 0 ks 0 = ∑ i ∈ range 12, (-1) ^ i * fT 0 z i := by
  simp only [gr, ks, List.foldl, cc, fT, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring

theorem horner_cos (z : ℝ) : 1 - gr z 1 ks 0 = ∑ i ∈ range 12, (-1) ^ i * fT 1 z i := by
  simp only [gr, ks, List.foldl, cc, fT, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring

theorem horner_T (cf : ℕ) (hcf : cf ≤ 1) {z : ℝ} (hz : 0 ≤ z) (h1 : z ≤ 1) :
    |(1 - ST cf z) - gr z cf ks 0| ≤ 1 / 2 ^ 64 := by
  have hb := ST_bound cf hcf hz h1 12
  have he : (1 - ST cf z) - gr z cf ks 0 = (1 - gr z cf ks 0) - ST cf z := by ring
  have hs : 1 - gr z cf ks 0 = ∑ i ∈ range 12, (-1) ^ i * fT cf z i := by
    interval_cases cf
    · exact horner_sin z
    · exact horner_cos z
  rw [he, hs, abs_sub_comm]
  refine le_trans hb ?_
  unfold fT
  have a : z ^ 12 ≤ 1 := pow_le_one₀ hz h1
  have b : (2 ^ 64 : ℝ) ≤ ((2 * 12 + 1 - cf).factorial : ℝ) := by
    interval_cases cf <;> norm_num [Nat.factorial]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-! ## The whole numbers beside Horner -/

theorem cc_ge (cf k : ℕ) (hcf : cf ≤ 1) (hk : 1 ≤ k) : 2 ≤ cc cf k := by
  unfold cc
  have : 2 ≤ (2 * k - cf) * (2 * k - cf + 1) := by
    have : 1 ≤ 2 * k - cf := by omega
    nlinarith
  exact_mod_cast this

theorem gstep_eq (zl zu cf : ℕ) (g : ℕ × ℕ) (k : ℕ) :
    gstep zl zu cf g k = ((zl - (zl * g.2 / 2 ^ 64 + 1)) / ((2 * k - cf) * (2 * k - cf + 1)),
      (zu - zu * g.1 / 2 ^ 64) / ((2 * k - cf) * (2 * k - cf + 1)) + 1) := rfl

theorem gchain (zl zu cf : ℕ) (hcf : cf ≤ 1) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hzl : (zl : ℝ) ≤ 2 ^ 64 * z) (hzu : 2 ^ 64 * z ≤ zu) (l : List ℕ) (hl : ∀ k ∈ l, 1 ≤ k) (L U : ℕ) (g : ℝ)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (h1 : (L : ℝ) ≤ 2 ^ 64 * g) (h2 : 2 ^ 64 * g ≤ U) :
    ((l.foldl (gstep zl zu cf) (L, U)).1 : ℝ) ≤ 2 ^ 64 * gr z cf l g ∧
      2 ^ 64 * gr z cf l g ≤ (l.foldl (gstep zl zu cf) (L, U)).2 ∧ 0 ≤ gr z cf l g ∧ gr z cf l g ≤ 1 := by
  induction l generalizing L U g with
  | nil => exact ⟨h1, h2, hg0, hg1⟩
  | cons k l ih =>
    have hk : 1 ≤ k := hl k (by simp)
    simp only [List.foldl, gr] at *
    have hc := cc_ge cf k hcf hk
    have hc0 : (0 : ℝ) < cc cf k := by linarith
    have hcn : 0 < (2 * k - cf) * (2 * k - cf + 1) := by
      have : 1 ≤ 2 * k - cf := by omega
      positivity
    have hcc : (((2 * k - cf) * (2 * k - cf + 1) : ℕ) : ℝ) = cc cf k := rfl
    have hg'0 : 0 ≤ z * (1 - g) / cc cf k := by
      apply div_nonneg _ hc0.le; nlinarith
    have hg'1 : z * (1 - g) / cc cf k ≤ 1 := by
      rw [div_le_one hc0]; nlinarith
    apply ih (fun j hj => hl j (by simp [hj])) _ _ _ hg'0 hg'1
    · -- the lower number
      simp only
      obtain ⟨_, b⟩ := fl_bounds (zl * U) (2 ^ 64) (by positivity)
      set A := zl - (zl * U / 2 ^ 64 + 1) with hA
      have hA' : (A : ℝ) ≤ 2 ^ 64 * (z * (1 - g)) := by
        apply cast_tsub_le _ _ _ (by nlinarith)
        push_cast at b ⊢
        have b' : (zl : ℝ) * U / 2 ^ 64 < ((zl * U / 2 ^ 64 : ℕ) : ℝ) + 1 := by
          rw [div_lt_iff₀ (by positivity)]; linarith
        have hzl0 : (0 : ℝ) ≤ zl := by positivity
        rcases le_total (U : ℝ) (2 ^ 64) with hU | hU
        · have : (zl : ℝ) * (1 - U / 2 ^ 64) ≤ 2 ^ 64 * z * (1 - U / 2 ^ 64) := by
            apply mul_le_mul_of_nonneg_right hzl; rw [sub_nonneg, div_le_one (by positivity)]; exact hU
          have : 2 ^ 64 * z * (1 - U / 2 ^ 64) ≤ 2 ^ 64 * (z * (1 - g)) := by
            have : (U : ℝ) / 2 ^ 64 ≥ g := by rw [ge_iff_le, le_div_iff₀ (by positivity)]; linarith
            nlinarith
          have e : (zl : ℝ) * (1 - U / 2 ^ 64) = zl - zl * U / 2 ^ 64 := by ring
          linarith
        · have : (zl : ℝ) * U / 2 ^ 64 ≥ zl := by
            rw [ge_iff_le, le_div_iff₀ (by positivity)]; nlinarith
          nlinarith
      obtain ⟨a, _⟩ := fl_bounds A ((2 * k - cf) * (2 * k - cf + 1)) hcn
      rw [hcc] at a
      have : ((A / ((2 * k - cf) * (2 * k - cf + 1)) : ℕ) : ℝ) ≤ (A : ℝ) / cc cf k := by
        rw [le_div_iff₀ hc0]; exact a
      calc ((A / ((2 * k - cf) * (2 * k - cf + 1)) : ℕ) : ℝ) ≤ (A : ℝ) / cc cf k := this
        _ ≤ 2 ^ 64 * (z * (1 - g)) / cc cf k := by gcongr
        _ = 2 ^ 64 * (z * (1 - g) / cc cf k) := by ring
    · -- the upper number
      simp only
      obtain ⟨a, _⟩ := fl_bounds (zu * L) (2 ^ 64) (by positivity)
      set B := zu - zu * L / 2 ^ 64 with hB
      have hB' : 2 ^ 64 * (z * (1 - g)) ≤ (B : ℝ) := by
        refine le_trans ?_ (le_cast_tsub _ _)
        push_cast at a ⊢
        have a' : ((zu * L / 2 ^ 64 : ℕ) : ℝ) ≤ (zu : ℝ) * L / 2 ^ 64 := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have hL1 : (L : ℝ) / 2 ^ 64 ≤ g := by rw [div_le_iff₀ (by positivity)]; linarith
        have hL2 : (L : ℝ) / 2 ^ 64 ≤ 1 := le_trans hL1 hg1
        have : 2 ^ 64 * z * (1 - L / 2 ^ 64) ≤ (zu : ℝ) * (1 - L / 2 ^ 64) :=
          mul_le_mul_of_nonneg_right hzu (by linarith)
        have : 2 ^ 64 * (z * (1 - g)) ≤ 2 ^ 64 * z * (1 - L / 2 ^ 64) := by nlinarith
        have e : (zu : ℝ) * (1 - L / 2 ^ 64) = zu - zu * L / 2 ^ 64 := by ring
        linarith
      obtain ⟨_, b⟩ := fl_bounds B ((2 * k - cf) * (2 * k - cf + 1)) hcn
      rw [hcc] at b
      have : (B : ℝ) / cc cf k < ((B / ((2 * k - cf) * (2 * k - cf + 1)) : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ hc0]; exact b
      push_cast
      calc 2 ^ 64 * (z * (1 - g) / cc cf k) = 2 ^ 64 * (z * (1 - g)) / cc cf k := by ring
        _ ≤ (B : ℝ) / cc cf k := by gcongr
        _ ≤ _ := this.le

/-- **the two whole numbers of `gch` around 2^64 (1 - T)** -/
theorem gch_encl (zl zu cf : ℕ) (hcf : cf ≤ 1) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hzl : (zl : ℝ) ≤ 2 ^ 64 * z) (hzu : 2 ^ 64 * z ≤ zu) :
    ((gch zl zu cf).1 : ℝ) ≤ 2 ^ 64 * (1 - ST cf z) ∧ 2 ^ 64 * (1 - ST cf z) ≤ (gch zl zu cf).2 := by
  have hl : ∀ k ∈ ks, 1 ≤ k := by decide
  obtain ⟨a, b, _, _⟩ := gchain zl zu cf hcf z hz0 hz1 hzl hzu ks hl 0 0 0 le_rfl zero_le_one (by simp) (by simp)
  have ht := abs_le.1 (horner_T cf hcf hz0 hz1)
  have hs0 := ST_le cf hcf hz0 hz1
  have e : (2 : ℝ) ^ 64 * (1 / 2 ^ 64) = 1 := by norm_num
  simp only [gch]
  constructor
  · apply cast_tsub_le _ _ _ (by nlinarith)
    push_cast; nlinarith
  · push_cast; nlinarith

end One.G.TR
