import One.G.Silu
import One.G.SiluK

/-!
# The plan `progNat` meets the definition, for every bf16 input

The enclosures of `Silu.lean` (proved for every x) and the checks of `SiluK.lean` (done for each of the 65,536 x by the kernel)
together: `ofNat (progNat x)` is `SiluDef` for every x; the flag 0x7fc1 is never the answer.
-/

set_option linter.all false
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

namespace One.G.SL
open One Real

theorem sz_le (n : ℕ) (h : exN n < 117) : szN n ≤ 2 ^ 123 := by
  unfold szN; split
  · have : frN n < 128 := Nat.mod_lt _ (by norm_num)
    omega
  · have a : frN n + 128 ≤ 2 ^ 8 := by have : frN n < 128 := Nat.mod_lt _ (by norm_num); omega
    have b : 2 ^ (exN n - 1) ≤ 2 ^ 115 := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc (frN n + 128) * 2 ^ (exN n - 1) ≤ 2 ^ 8 * 2 ^ 115 := Nat.mul_le_mul a b
      _ = 2 ^ 123 := by norm_num

theorem sz_ge (n : ℕ) (h : 133 < exN n) : 2 ^ 140 ≤ szN n := by
  unfold szN; rw [if_neg (by omega)]
  have b : 2 ^ 133 ≤ 2 ^ (exN n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 2 ^ 140 = 2 ^ 7 * 2 ^ 133 := by norm_num
    _ ≤ (frN n + 128) * 2 ^ (exN n - 1) := Nat.mul_le_mul (by omega) b

theorem T_nonneg (x : BitVec 16) : 0 ≤ |silu (sv x)| * 2 ^ 298 := by positivity

/-- **zl ≤ |silu x| 2^298 ≤ zu** on the three finite ways -/
theorem encl (x : BitVec 16) (hf : exN x.toNat < 255)
    (hm : exN x.toNat < 117 ∨ 133 < exN x.toNat ∨ (726 ≤ eoL x.toNat ∧ 726 ≤ eoU x.toNat)) :
    (zl x.toNat : ℝ) ≤ |silu (sv x)| * 2 ^ 298 ∧ |silu (sv x)| * 2 ^ 298 ≤ zu x.toNat := by
  have hS : (size x : ℝ) = av x * 2 ^ 133 := by unfold av; field_simp
  by_cases h1 : exN x.toNat < 117
  · have hs := sz_le _ h1
    have ha : av x ≤ 1 := by
      unfold av; rw [div_le_one (by positivity), size_eq]
      have : ((szN x.toNat : ℕ) : ℝ) ≤ 2 ^ 123 := by exact_mod_cast hs
      linarith [(by norm_num : (2 : ℝ) ^ 123 ≤ 2 ^ 133)]
    obtain ⟨a, b⟩ := tiny_encl x ha
    rw [neg_eq, size_eq] at a b
    unfold zl zu; rw [if_pos h1, if_pos h1]
    have k : szN x.toNat ^ 2 * 2 ^ 30 ≤ szN x.toNat * 2 ^ 164 := by
      rw [pow_two, mul_assoc]; apply Nat.mul_le_mul_left
      calc szN x.toNat * 2 ^ 30 ≤ 2 ^ 123 * 2 ^ 30 := Nat.mul_le_mul_right _ hs
        _ ≤ 2 ^ 164 := by norm_num
    have k2 : szN x.toNat ^ 2 * 2 ^ 29 ≤ szN x.toNat * 2 ^ 164 := le_trans (Nat.mul_le_mul_left _ (by norm_num)) k
    by_cases hg : sgN x.toNat = 0
    · simp only [hg, ne_eq, not_true_eq_false, decide_false, if_true, Bool.false_eq_true, if_false] at a b ⊢
      exact ⟨le_trans (le_of_eq (by push_cast; ring)) a, le_trans b (le_of_eq (by push_cast; ring))⟩
    · simp only [hg, ne_eq, not_false_eq_true, decide_true, if_true, if_false] at a b ⊢
      rw [Nat.cast_sub k, Nat.cast_sub k2]
      exact ⟨le_trans (le_of_eq (by push_cast; ring)) a, le_trans b (le_of_eq (by push_cast; ring))⟩
  by_cases h2 : 133 < exN x.toNat
  · have hs := sz_ge _ h2
    have ha : 128 ≤ av x := by
      unfold av; rw [le_div_iff₀ (by positivity), size_eq]
      have : (2 : ℝ) ^ 140 ≤ ((szN x.toNat : ℕ) : ℝ) := by exact_mod_cast hs
      linarith [(by norm_num : (128 : ℝ) * 2 ^ 133 = 2 ^ 140)]
    unfold zl zu; rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2]
    rw [abs_silu, neg_eq]
    have hS' : (szN x.toNat : ℝ) = av x * 2 ^ 133 := by rw [← size_eq]; exact hS
    by_cases hg : sgN x.toNat = 0
    · simp only [hg, ne_eq, not_true_eq_false, decide_false, if_true, Bool.false_eq_true, if_false]
      obtain ⟨a, b⟩ := large_pos _ ha
      push_cast; rw [hS']
      constructor
      · calc (_ : ℝ) = av x * (2047 / 2048) * 2 ^ 298 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right a (by positivity)
      · calc (_ : ℝ) ≤ av x * 2 ^ 298 := mul_le_mul_of_nonneg_right b (by positivity)
          _ = _ := by ring
    · simp only [hg, ne_eq, not_false_eq_true, decide_true, if_true]
      have b := large_neg _ ha
      have hp : 0 ≤ av x * exp (-av x) / (1 + exp (-av x)) := by have := av_nonneg x; positivity
      push_cast
      constructor
      · positivity
      · calc (_ : ℝ) ≤ 1 / 2 ^ 142 * 2 ^ 298 := mul_le_mul_of_nonneg_right b (by positivity)
          _ ≤ _ := by norm_num
  · have hm' : 726 ≤ eoL x.toNat ∧ 726 ≤ eoU x.toNat := by omega
    unfold zl zu; rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2]
    exact mid_encl x (by omega) (by omega) hm'.1 hm'.2

theorem ofNat_eq_pack (n m : ℕ) (hn : n < 2 ^ 16) (hm : m < 2 ^ 15) :
    BitVec.ofNat 16 (sgN n * 2 ^ 15 + m) = B16.pack (decide (sgN n ≠ 0)) m := by
  unfold B16.pack; congr 1
  have : sgN n < 2 := by unfold sgN; omega
  by_cases h : sgN n = 0 <;> simp [h] <;> omega

/-- **the plan meets the definition for every bf16 input** -/
theorem progNat_right (x : BitVec 16) : SiluDef x (BitVec.ofNat 16 (progNat x.toNat)) := by
  have hx := x.isLt
  have hg := good_all x.toNat hx
  have fr : frN x.toNat < 128 := Nat.mod_lt _ (by norm_num)
  by_cases h255 : exN x.toNat = 255
  · refine ⟨fun h => ?_, fun h hn => ?_, fun h hn => ?_, fun h => ?_⟩
    · have : frN x.toNat ≠ 0 := by rw [← frac_eq]; exact h.2
      unfold progNat; rw [if_pos h255, if_pos this]
    · have h0 : frN x.toNat = 0 := by rw [← frac_eq]; exact h.2
      have hs : sgN x.toNat = 0 := by rw [neg_eq] at hn; simpa using hn
      unfold progNat; rw [if_pos h255]; simp [h0, hs]
    · have h0 : frN x.toNat = 0 := by rw [← frac_eq]; exact h.2
      have hs : sgN x.toNat ≠ 0 := by rw [neg_eq] at hn; simpa using hn
      unfold progNat; rw [if_pos h255]; simp [h0, hs]
    · exfalso; unfold Finite at h; rw [expo_eq] at h; omega
  · have h256 : exN x.toNat < 256 := by unfold exN magN; omega
    have hf : exN x.toNat < 255 := by omega
    refine ⟨fun h => ?_, fun h _ => ?_, fun h _ => ?_, fun _ => ?_⟩
    · exfalso; have := h.1; rw [expo_eq] at this; exact h255 this
    · exfalso; have := h.1; rw [expo_eq] at this; exact h255 this
    · exfalso; have := h.1; rw [expo_eq] at this; exact h255 this
    unfold good at hg; rw [if_neg h255] at hg
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨hp, he⟩, hm⟩ := hg
    have hm' : exN x.toNat < 117 ∨ 133 < exN x.toNat ∨ (726 ≤ eoL x.toNat ∧ 726 ≤ eoU x.toNat) := by
      rcases hm with (a | a) | a
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr a.2)
    have hr : rb (zl x.toNat) < 2 ^ 15 := lt_of_le_of_lt (rb_le _) (by norm_num)
    rw [hp, ofNat_eq_pack _ _ hx hr, B16.neg_pack _ hr, B16.mag_pack _ hr, neg_eq]
    obtain ⟨a, b⟩ := encl x hf hm'
    exact ⟨rfl, rb_between a b he⟩

end One.G.SL
