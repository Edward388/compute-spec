import One.Cut

/-! # From the two highest digits to the place of the cut, for a format with `f` bits of fraction whose smallest number is 2^E units
(as `One.cut_right`, which is the case f = 7, E = 133); the rounding itself is left to the format. -/

set_option linter.all false
set_option exponentiation.threshold 1000
set_option maxRecDepth 8000

namespace One

/-- as `Seen`, with enough bits for `f + 1` -/
structure SeenF (f n B V at_ st : ℕ) : Prop where
  rest : ∃ r, n * 2 ^ B = V * 2 ^ at_ + r ∧ r < 2 ^ at_ ∧ (st = 0 ↔ r = 0)
  enough : at_ = 0 ∨ 2 ^ (f + 1) ≤ V

theorem cut_facts {f E n B V at_ st l p up : ℕ} (hE : 1 ≤ E) (h : SeenF f n B V at_ st) (l1 : l = 0 ∨ 2 ^ l ≤ V) (l2 : V < 2 ^ (l + 1))
    (hp : p = if l + 1 < (E + B - at_) + (f + 1) then E + B - at_ else l - f)
    (hup : up = if V / 2 ^ (p - 1) % 2 = 1 ∧ (V / 2 ^ p % 2 = 1 ∨ V % 2 ^ (p - 1) ≠ 0 ∨ st ≠ 0) then 1 else 0) :
    1 ≤ p ∧ E + B ≤ p + at_ ∧ ∃ k, p + at_ = k + B ∧ E ≤ k ∧ n < 2 ^ (k + (f + 1)) ∧ (k = E ∨ 2 ^ (k + f) ≤ n) ∧ n / 2 ^ k = V / 2 ^ p ∧
      up = if 2 ^ k < 2 * (n % 2 ^ k) ∨ 2 * (n % 2 ^ k) = 2 ^ k ∧ n / 2 ^ k % 2 = 1 then 1 else 0 := by
  obtain ⟨⟨r, hr, hr1, hr2⟩, he⟩ := h
  have hl : at_ = 0 ∨ f + 1 ≤ l := by
    rcases he with h | h
    · exact Or.inl h
    · right; by_contra hc
      have : 2 ^ (l + 1) ≤ 2 ^ (f + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have p1 : 1 ≤ p := by split at hp <;> omega
  have p2 : E + B ≤ p + at_ := by split at hp <;> omega
  have p3 : l + 1 ≤ p + (f + 1) := by split at hp <;> omega
  have p4 : p + at_ = E + B ∨ (p + f = l ∧ l ≠ 0) := by split at hp <;> omega
  refine ⟨p1, p2, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, p + at_ = k + B ∧ E ≤ k := ⟨p + at_ - B, by omega, by omega⟩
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
  have hsize : n < 2 ^ (k + (f + 1)) := by
    have b1 : V + 1 ≤ 2 ^ (p + (f + 1)) := le_trans l2 (Nat.pow_le_pow_right (by norm_num) p3)
    have b2 : n * 2 ^ B < 2 ^ (k + (f + 1)) * 2 ^ B := by
      calc n * 2 ^ B < (V + 1) * 2 ^ at_ := by rw [hr, add_mul]; omega
        _ ≤ 2 ^ (p + (f + 1)) * 2 ^ at_ := Nat.mul_le_mul_right _ b1
        _ = 2 ^ (k + (f + 1)) * 2 ^ B := by rw [← pow_add, ← pow_add]; congr 1; omega
    exact Nat.lt_of_mul_lt_mul_right b2
  have hlow : k = E ∨ 2 ^ (k + f) ≤ n := by
    rcases p4 with h | ⟨h, h0⟩
    · left; omega
    · right
      have b1 : 2 ^ l ≤ V := l1.resolve_left h0
      have b2 : 2 ^ (k + f) * 2 ^ B ≤ n * 2 ^ B := by
        calc 2 ^ (k + f) * 2 ^ B = 2 ^ l * 2 ^ at_ := by rw [← pow_add, ← pow_add]; congr 1; omega
          _ ≤ V * 2 ^ at_ := Nat.mul_le_mul_right _ b1
          _ ≤ n * 2 ^ B := by omega
      exact Nat.le_of_mul_le_mul_right b2 hB
  refine ⟨k, hk.1, hk.2, hsize, hlow, q1, ?_⟩
  rw [q1, hup]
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
    rw [e']; omega

theorem seenF_of_keep {f B N D hi lo st at_ pr bl : ℕ} (hB : f + 1 ≤ B) (h : Keep B N D hi lo st at_ pr bl) : SeenF f D B (hi * 2 ^ B + lo) (at_ * B) st := by
  refine ⟨by rw [mul_comm at_ B]; exact h.top, ?_⟩
  by_cases h0 : hi = 0
  · left; rw [(h.hi0 h0).2]; simp
  · right
    have : 2 ^ (f + 1) ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
    calc 2 ^ (f + 1) ≤ 1 * 2 ^ B := by omega
      _ ≤ hi * 2 ^ B := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by omega

end One
