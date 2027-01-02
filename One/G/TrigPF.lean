import One.G.TrigPE

/-!
# The sin/cos program: rounding m 2^c at its place (`round`), as whole numbers

`resF m c`: what `round` leaves in its result for m in a word and the exponent c; `rz_prog`: it is `rz (m 2^c)`.
`bsAll`: the binary search of the program gives ⌊log₂ m⌋.
-/

set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

namespace One.G.TRP
open One One.F32

/-! ## The binary search for ⌊log₂ m⌋ -/

def bsS (k : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := if 2 ^ k - 1 < p.2 then (p.1 + k, p.2 / 2 ^ k) else p
def bsAll (m : ℕ) : ℕ × ℕ := bsS 1 (bsS 2 (bsS 4 (bsS 8 (bsS 16 (bsS 32 (0, m))))))

theorem bs_step (m k : ℕ) (p : ℕ × ℕ) (h1 : p.2 = m / 2 ^ p.1) (h2 : p.2 < 2 ^ k * 2 ^ k) (h3 : 1 ≤ p.2) :
    (bsS k p).2 = m / 2 ^ (bsS k p).1 ∧ (bsS k p).2 < 2 ^ k ∧ 1 ≤ (bsS k p).2 ∧ (bsS k p).1 ≤ p.1 + k := by
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  unfold bsS; split_ifs with h
  · refine ⟨?_, Nat.div_lt_of_lt_mul h2, (Nat.le_div_iff_mul_le (by positivity)).2 (by omega), le_rfl⟩
    simp only; rw [h1, Nat.div_div_eq_div_mul, ← pow_add]
  · exact ⟨h1, by omega, h3, by omega⟩

theorem bs_zero : bsAll 0 = (0, 0) := by simp [bsAll, bsS]

theorem bsAll_log (m : ℕ) (hm : m < 2 ^ 64) : (bsAll m).1 = Nat.log 2 m ∧ (bsAll m).1 ≤ 63 := by
  by_cases h0 : m = 0
  · subst h0; rw [bs_zero]; simp
  have a := bs_step m 32 (0, m) (by simp) (by simpa using hm) (by simp; omega)
  have b := bs_step m 16 _ a.1 (lt_of_lt_of_eq a.2.1 (by norm_num)) a.2.2.1
  have c := bs_step m 8 _ b.1 (lt_of_lt_of_eq b.2.1 (by norm_num)) b.2.2.1
  have d := bs_step m 4 _ c.1 (lt_of_lt_of_eq c.2.1 (by norm_num)) c.2.2.1
  have e := bs_step m 2 _ d.1 (lt_of_lt_of_eq d.2.1 (by norm_num)) d.2.2.1
  have f := bs_step m 1 _ e.1 (lt_of_lt_of_eq e.2.1 (by norm_num)) e.2.2.1
  unfold bsAll
  generalize bsS 1 (bsS 2 (bsS 4 (bsS 8 (bsS 16 (bsS 32 (0, m)))))) = q at *
  have hq : q.2 = 1 := by have := f.2.1; have := f.2.2.1; norm_num at *; omega
  refine ⟨?_, by simp at a; omega⟩
  have h1 : 1 ≤ m / 2 ^ q.1 := by omega
  have h2 : m / 2 ^ q.1 < 2 := by omega
  rw [Nat.le_div_iff_mul_le (by positivity), one_mul] at h1
  rw [Nat.div_lt_iff_lt_mul (by positivity)] at h2
  exact (Nat.log_eq_of_pow_le_of_lt_pow h1 (by rw [pow_succ]; omega)).symm

/-! ## The place and the rounding -/

def t3F (m c : ℕ) : ℕ := max 149 (Nat.log 2 m + c - 23)
def w4F (m c : ℕ) : ℕ := (t3F m c + (2 ^ 64 - c)) % 2 ^ 64
def w5F (m c : ℕ) : ℕ := if t3F m c < c then m * 2 ^ (c - t3F m c) else m / 2 ^ w4F m c
def w6F (m c : ℕ) : ℕ := if t3F m c < c then 0 else m % 2 ^ w4F m c
def w7F (m c : ℕ) : ℕ := 1 * 2 ^ ((w4F m c + (2 ^ 64 - 1)) % 2 ^ 64) % 2 ^ 64
def w8F (m c : ℕ) : ℕ := (if t3F m c < c + 65 then 1 else 0) * (if c < t3F m c then 1 else 0) *
  max (if w7F m c < w6F m c then 1 else 0) ((if w6F m c = w7F m c then 1 else 0) * (w5F m c % 2))
def w9F (m c : ℕ) : ℕ := (t3F m c - 149) * 8388608 + w5F m c + w8F m c
def resF (m c : ℕ) : ℕ := if m = 0 then 0 else if w9F m c < 2139095041 then w9F m c else 2139095040

theorem max01 (a b : ℕ) : max a b = if a ≤ b then b else a := max_def a b

theorem up_scale (P C r q : ℕ) (hC : 0 < C) :
    (if P * C < 2 * (r * C) ∨ 2 * (r * C) = P * C ∧ q % 2 = 1 then 1 else 0) =
    (if P < 2 * r ∨ 2 * r = P ∧ q % 2 = 1 then 1 else 0) := by
  have e1 : 2 * (r * C) = (2 * r) * C := by ring
  have iff1 : (P * C < 2 * (r * C) ∨ 2 * (r * C) = P * C ∧ q % 2 = 1) ↔ (P < 2 * r ∨ 2 * r = P ∧ q % 2 = 1) := by
    rw [e1, Nat.mul_lt_mul_right hC, mul_left_inj' (ne_of_gt hC)]
  exact if_congr iff1 rfl rfl

theorem rz_zero : F32.rz 0 = 0 := by
  unfold F32.rz F32.place; simp

theorem rz_prog (m c : ℕ) (hm : m < 2 ^ 64) (hc1 : 23 ≤ c) (hc2 : c ≤ 400) : resF m c = F32.rz (m * 2 ^ c) := by
  by_cases h0 : m = 0
  · subst h0; unfold resF; simp [rz_zero]
  have hL1 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 h0
  have hL2 : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hL3 : Nat.log 2 m ≤ 63 := by
    by_contra hc
    have : 2 ^ 64 ≤ 2 ^ Nat.log 2 m := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hlog : Nat.log 2 (m * 2 ^ c) = Nat.log 2 m + c := by
    refine Nat.log_eq_of_pow_le_of_lt_pow (by rw [pow_add]; exact Nat.mul_le_mul_right _ hL1) ?_
    rw [show Nat.log 2 m + c + 1 = (Nat.log 2 m + 1) + c by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hL2 (by positivity)
  unfold resF w9F w8F w7F w6F w5F w4F
  unfold F32.rz F32.place
  rw [hlog, if_neg h0]
  rw [show max 149 (Nat.log 2 m + c - 23) = t3F m c from rfl]
  generalize hL : Nat.log 2 m = L at *
  have ht3a : 149 ≤ t3F m c := le_max_left _ _
  have ht3b : L + c - 23 ≤ t3F m c := by rw [← hL]; exact le_max_right _ _
  have ht3c : t3F m c ≤ 149 ∨ t3F m c = L + c - 23 := by unfold t3F; rw [hL]; rw [max01]; split_ifs <;> omega
  generalize t3F m c = t3 at *
  by_cases hA : t3 < c
  · rw [if_pos hA, if_pos hA, if_neg (show ¬ c < t3 by omega)]
    have hz : m * 2 ^ c = m * 2 ^ (c - t3) * 2 ^ t3 := by rw [mul_assoc, ← pow_add]; congr 2; omega
    rw [hz, Nat.mul_div_cancel _ (by positivity), Nat.mul_mod_left]
    have hp : 0 < 2 ^ t3 := by positivity
    rw [min_def]; split_ifs <;> omega
  · rw [if_neg hA, if_neg hA]
    have hK : (t3 + (2 ^ 64 - c)) % 2 ^ 64 = t3 - c := by omega
    rw [hK]
    generalize hKd : t3 - c = K at *
    have hz : 2 ^ t3 = 2 ^ K * 2 ^ c := by rw [← pow_add]; congr 1; omega
    rw [hz, Nat.mul_div_mul_right _ _ (by positivity), Nat.mul_mod_mul_right, up_scale _ _ _ _ (by positivity)]
    -- the rounding bit
    have hup : (if t3 < c + 65 then 1 else 0) * (if c < t3 then 1 else 0) *
        max (if 1 * 2 ^ ((K + (2 ^ 64 - 1)) % 2 ^ 64) % 2 ^ 64 < m % 2 ^ K then 1 else 0)
          ((if m % 2 ^ K = 1 * 2 ^ ((K + (2 ^ 64 - 1)) % 2 ^ 64) % 2 ^ 64 then 1 else 0) * (m / 2 ^ K % 2)) =
        (if 2 ^ K < 2 * (m % 2 ^ K) ∨ 2 * (m % 2 ^ K) = 2 ^ K ∧ m / 2 ^ K % 2 = 1 then 1 else 0) := by
      rcases Nat.eq_zero_or_pos K with k0 | k1
      · subst k0
        rw [if_neg (show ¬ c < t3 by omega), mul_zero, zero_mul]
        split_ifs with h
        · rw [pow_zero, Nat.mod_one] at h; omega
        · rfl
      by_cases kb : K ≤ 64
      · obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
        have e1 : (j + 1 + (2 ^ 64 - 1)) % 2 ^ 64 = j := by omega
        have e3 : 2 ^ j < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
        rw [e1, one_mul, Nat.mod_eq_of_lt e3, pow_succ', if_pos (show t3 < c + 65 by omega), if_pos (show c < t3 by omega)]
        have hr : m % (2 * 2 ^ j) < 2 * 2 ^ j := Nat.mod_lt _ (by positivity)
        have hq2 : m / (2 * 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        generalize m % (2 * 2 ^ j) = r at *
        generalize m / (2 * 2 ^ j) % 2 = b at *
        generalize 2 ^ j = H at *
        rw [max01]; split_ifs <;> omega
      · rw [if_neg (show ¬ t3 < c + 65 by omega)]
        have e4 : 2 ^ 65 ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
        have e5 : m % 2 ^ K = m := Nat.mod_eq_of_lt (by omega)
        rw [e5, zero_mul, zero_mul, if_neg]
        intro h; omega
    rw [hup]
    generalize (if 2 ^ K < 2 * (m % 2 ^ K) ∨ 2 * (m % 2 ^ K) = 2 ^ K ∧ m / 2 ^ K % 2 = 1 then 1 else 0) = u
    rw [min_def]; split_ifs <;> omega

/-- a lower-level form of the selection in the program: the place is at least 149 -/
theorem sel149 (X : ℕ) : (if (if X < 149 then 1 else 0) ≠ 0 then 149 else X) = max 149 X := by
  rw [max01]; split_ifs <;> omega

/-! ## The two ends for cos r: 2^63 minus half of g, rounded down and up -/

theorem half_lo (G : ℕ) (h : G ≤ 2 ^ 64) : 2 ^ 63 - (G + 1) / 2 = (2 ^ 64 - G) / 2 := by omega
theorem half_hi (G : ℕ) (h : G ≤ 2 ^ 64) : 2 ^ 63 - G / 2 = (2 ^ 64 - G + 1) / 2 := by omega

end One.G.TRP
