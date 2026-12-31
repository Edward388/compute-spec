import One.Round

/-! # From the two highest digits to the rounded number: arithmetic of natural numbers only -/

set_option linter.all false
set_option exponentiation.threshold 1000
set_option maxRecDepth 8000

namespace One

/-- what the program knows of the size `n`: the bits `V` at place `at_`, and whether anything is left below (`st`).
`B` is a common shift, so that the place is never negative. -/
structure Seen (n B V at_ st : ℕ) : Prop where
  rest : ∃ r, n * 2 ^ B = V * 2 ^ at_ + r ∧ r < 2 ^ at_ ∧ (st = 0 ↔ r = 0)
  enough : at_ = 0 ∨ 2 ^ 8 ≤ V

theorem mod_split (V p : ℕ) (hp : 1 ≤ p) : V % 2 ^ p = V / 2 ^ (p - 1) % 2 * 2 ^ (p - 1) + V % 2 ^ (p - 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mod_mul]; ring

theorem cut_right {n B V at_ st l p up : ℕ} (h : Seen n B V at_ st) (l1 : l = 0 ∨ 2 ^ l ≤ V) (l2 : V < 2 ^ (l + 1))
    (hp : p = if l + 1 < (133 + B - at_) + 8 then 133 + B - at_ else l - 7)
    (hup : up = if V / 2 ^ (p - 1) % 2 = 1 ∧ (V / 2 ^ p % 2 = 1 ∨ V % 2 ^ (p - 1) ≠ 0 ∨ st ≠ 0) then 1 else 0) :
    1 ≤ p ∧ 133 + B ≤ p + at_ ∧ ∀ z : ℤ, z.natAbs = n →
      Rounded z (pack (decide (z < 0)) (min ((p + at_ - (133 + B)) * 128 + V / 2 ^ p + up) 32640)) := by
  obtain ⟨⟨r, hr, hr1, hr2⟩, he⟩ := h
  have hl : at_ = 0 ∨ 8 ≤ l := by
    rcases he with h | h
    · exact Or.inl h
    · right; by_contra hc
      have : 2 ^ (l + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have p1 : 1 ≤ p := by split at hp <;> omega
  have p2 : 133 + B ≤ p + at_ := by split at hp <;> omega
  have p3 : l + 1 ≤ p + 8 := by split at hp <;> omega
  have p4 : p + at_ = 133 + B ∨ (p + 7 = l ∧ l ≠ 0) := by split at hp <;> omega
  refine ⟨p1, p2, fun z hz => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, p + at_ = k + B ∧ 133 ≤ k := ⟨p + at_ - B, by omega, by omega⟩
  have hB : 0 < 2 ^ B := by positivity
  have hA : 0 < 2 ^ at_ := by positivity
  have hQ : 2 ^ p * 2 ^ at_ = 2 ^ k * 2 ^ B := by rw [← pow_add, ← pow_add, hk.1]
  have q1 : n / 2 ^ k = V / 2 ^ p := by
    rw [← Nat.mul_div_mul_right n (2 ^ k) hB, ← hQ, hr, mul_comm (2 ^ p), ← Nat.div_div_eq_div_mul]
    congr 1; rw [mul_comm, Nat.mul_add_div hA, Nat.div_eq_of_lt hr1, add_zero]
  have q2 : n % 2 ^ k * 2 ^ B = V % 2 ^ p * 2 ^ at_ + r := by
    have a1 := Nat.div_add_mod n (2 ^ k); have a2 := Nat.div_add_mod V (2 ^ p)
    have a3 : 2 ^ k * (n / 2 ^ k) * 2 ^ B + n % 2 ^ k * 2 ^ B = 2 ^ p * (V / 2 ^ p) * 2 ^ at_ + V % 2 ^ p * 2 ^ at_ + r := by
      rw [← add_mul, a1, ← add_mul, a2, hr]
    have a4 : 2 ^ k * (n / 2 ^ k) * 2 ^ B = 2 ^ p * (V / 2 ^ p) * 2 ^ at_ := by
      rw [q1]; calc _ = 2 ^ k * 2 ^ B * (V / 2 ^ p) := by ring
        _ = _ := by rw [← hQ]; ring
    omega
  have hsize : n < 2 ^ (k + 8) := by
    have b1 : V + 1 ≤ 2 ^ (p + 8) := le_trans l2 (Nat.pow_le_pow_right (by norm_num) p3)
    have b2 : n * 2 ^ B < 2 ^ (k + 8) * 2 ^ B := by
      calc n * 2 ^ B < (V + 1) * 2 ^ at_ := by rw [hr, add_mul]; omega
        _ ≤ 2 ^ (p + 8) * 2 ^ at_ := Nat.mul_le_mul_right _ b1
        _ = 2 ^ (k + 8) * 2 ^ B := by rw [← pow_add, ← pow_add]; congr 1; omega
    exact Nat.lt_of_mul_lt_mul_right b2
  have hlow : k = 133 ∨ 2 ^ (k + 7) ≤ n := by
    rcases p4 with h | ⟨h, h0⟩
    · left; omega
    · right
      have b1 : 2 ^ l ≤ V := l1.resolve_left h0
      have b2 : 2 ^ (k + 7) * 2 ^ B ≤ n * 2 ^ B := by
        calc 2 ^ (k + 7) * 2 ^ B = 2 ^ l * 2 ^ at_ := by rw [← pow_add, ← pow_add]; congr 1; omega
          _ ≤ V * 2 ^ at_ := Nat.mul_le_mul_right _ b1
          _ ≤ n * 2 ^ B := by omega
      exact Nat.le_of_mul_le_mul_right b2 hB
  have key := rounded_steps (z := z) (p := k) (up := up) hk.2 (by rw [hz]; exact hsize) (by rw [hz]; exact hlow) (by
    rw [hz, q1, hup]
    have m1 := mod_split V p p1
    have c0 : V / 2 ^ (p - 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have c1 : V % 2 ^ (p - 1) < 2 ^ (p - 1) := Nat.mod_lt _ (by positivity)
    have hP : 2 ^ p = 2 * 2 ^ (p - 1) := by rw [← pow_succ']; congr 1; omega
    -- everything times 2^B
    have s1 : (2 ^ k < 2 * (n % 2 ^ k)) ↔ (2 ^ k * 2 ^ B < 2 * (n % 2 ^ k * 2 ^ B)) := by
      rw [← mul_assoc]; exact (Nat.mul_lt_mul_right hB).symm
    have s2 : (2 * (n % 2 ^ k) = 2 ^ k) ↔ (2 * (n % 2 ^ k * 2 ^ B) = 2 ^ k * 2 ^ B) := by
      rw [← mul_assoc]; exact (Nat.mul_left_inj hB.ne').symm
    rw [q2, ← hQ, m1, hP] at s1 s2
    refine if_congr ?_ rfl rfl
    rw [s1, s2]
    generalize hx : V % 2 ^ (p - 1) = low at *
    have t1 : low * 2 ^ at_ = 0 ↔ low = 0 := by
      constructor
      · intro h; exact (Nat.mul_eq_zero.1 h).resolve_right hA.ne'
      · rintro rfl; simp
    have t0 : low * 2 ^ at_ + r < 2 ^ (p - 1) * 2 ^ at_ := by
      calc low * 2 ^ at_ + r < (low + 1) * 2 ^ at_ := by rw [add_mul]; omega
        _ ≤ _ := Nat.mul_le_mul_right _ c1
    generalize V / 2 ^ (p - 1) % 2 = half at *
    generalize V / 2 ^ p % 2 = v at *
    clear s1 s2 q1 q2 hsize hlow m1 hP hQ hr l1 l2 he hp hup hk p4
    have hh : half = 0 ∨ half = 1 := by omega
    rcases hh with rfl | rfl
    · simp only [zero_mul, zero_add, mul_assoc]
      generalize low * 2 ^ at_ = L at *; generalize 2 ^ (p - 1) * 2 ^ at_ = M at *
      clear hB hA c1 p1 p2 p3 hl
      constructor <;> intro h' <;> omega
    · simp only [one_mul, add_mul, mul_assoc]
      generalize low * 2 ^ at_ = L at *; generalize 2 ^ (p - 1) * 2 ^ at_ = M at *
      clear hB hA c1 p1 p2 p3 hl
      have e : 1 = 1 ∧ (v = 1 ∨ low ≠ 0 ∨ st ≠ 0) ↔ (v = 1 ∨ L + r ≠ 0) := by
        constructor
        · rintro ⟨-, h | h | h⟩
          · exact Or.inl h
          · right; intro h2; exact h (t1.1 (by omega))
          · right; intro h2; exact h (hr2.2 (by omega))
        · rintro (h | h)
          · exact ⟨rfl, Or.inl h⟩
          · refine ⟨rfl, Or.inr ?_⟩
            by_cases h3 : st = 0
            · left; intro h4; exact h (by rw [t1.2 h4, hr2.1 h3])
            · exact Or.inr h3
      have e' : (True ∧ (v = 1 ∨ low ≠ 0 ∨ st ≠ 0)) ↔ (v = 1 ∨ L + r ≠ 0) := by simpa using e
      rw [e']; omega)
  rw [hz, q1] at key
  rw [show p + at_ - (133 + B) = k - 133 by omega]
  exact key

/-! ## The walk through the digits, lowest first -/

/-- After the digits below box `i` with value `D`: the previous digit, whether anything is below it, and the two highest. -/
structure Keep (B i D hi lo st at_ pr bl : ℕ) : Prop where
  prev : ∃ r, D * 2 ^ B = pr * 2 ^ (B * i) + r ∧ r < 2 ^ (B * i) ∧ (bl = 0 ↔ r = 0)
  top : ∃ r, D * 2 ^ B = (hi * 2 ^ B + lo) * 2 ^ (B * at_) + r ∧ r < 2 ^ (B * at_) ∧ (st = 0 ↔ r = 0)
  hi0 : hi = 0 → D = 0 ∧ at_ = 0
  hpr : pr < 2 ^ B
  hhi : hi < 2 ^ B
  hlo : lo < 2 ^ B
  hat : at_ ≤ i

theorem keep_start (B : ℕ) : Keep B 0 0 0 0 0 0 0 0 := by
  constructor <;> first | exact ⟨0, by simp⟩ | simp

theorem keep_step {B i D hi lo st at_ pr bl d : ℕ} (h : Keep B i D hi lo st at_ pr bl) (hd : d < 2 ^ B) :
    Keep B (i + 1) (D + d * 2 ^ (B * i)) (if d ≠ 0 then d else hi) (if d ≠ 0 then pr else lo) (if d ≠ 0 then bl else st) (if d ≠ 0 then i else at_) d (bl ||| pr) := by
  obtain ⟨⟨r, e, r1, r2⟩, htop, h0, h1, h2, h3, h4⟩ := h
  have hp : 2 ^ (B * (i + 1)) = 2 ^ B * 2 ^ (B * i) := by rw [← pow_add]; congr 1; ring
  have e' : (D + d * 2 ^ (B * i)) * 2 ^ B = d * 2 ^ (B * (i + 1)) + D * 2 ^ B := by rw [hp]; ring
  refine ⟨⟨D * 2 ^ B, e', ?_, ?_⟩, ?_, ?_, hd, ?_, ?_, ?_⟩
  · rw [e, hp]
    calc pr * 2 ^ (B * i) + r < (pr + 1) * 2 ^ (B * i) := by rw [add_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ h1
  · rw [Nat.or_eq_zero_iff, r2, e]
    constructor
    · rintro ⟨rfl, rfl⟩; simp
    · intro h; have a := Nat.eq_zero_of_add_eq_zero h
      exact ⟨a.2, (Nat.mul_eq_zero.1 a.1).resolve_right (by positivity)⟩
  · by_cases hz : d = 0
    · subst hz; simpa using htop
    · simp only [ne_eq, hz, not_false_eq_true, if_true]
      exact ⟨r, by rw [e', e, hp]; ring, r1, r2⟩
  · by_cases hz : d = 0
    · subst hz; simpa using h0
    · simp [hz]
  all_goals split <;> omega

theorem seen_of_keep {B N D hi lo st at_ pr bl : ℕ} (hB : 8 ≤ B) (h : Keep B N D hi lo st at_ pr bl) : Seen D B (hi * 2 ^ B + lo) (at_ * B) st := by
  refine ⟨by rw [mul_comm at_ B]; exact h.top, ?_⟩
  by_cases h0 : hi = 0
  · left; rw [(h.hi0 h0).2]; simp
  · right
    have : 2 ^ 8 ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
    calc 2 ^ 8 ≤ 1 * 2 ^ B := by omega
      _ ≤ hi * 2 ^ B := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by omega

end One
