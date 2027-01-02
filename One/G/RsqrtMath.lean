import One.G.Rsqrt

/-!
# The whole-number facts the printed rsqrt uses

`rsqrt_norm`: with size x · 4^t = S · 4^j and 2^23 ≤ S < 2^25 the method runs with T = 71 for every x.
`enc_ok`: the bits (d+1) 2^23 + (n - 2^23) of n 2^d.  `div_two_steps`: 2^71 / S from 2^39 / S in 64-bit pieces.
`up_by_rest`: the comparison (2q+1)^2 S < 4 2^71 from numbers below 2^64.
-/

set_option linter.all false

namespace One.F32

theorem rsqrt_norm (x r : BitVec 32) (hx : neg x = false) (S t j : ℕ) (hsz : size x * 4 ^ t = S * 4 ^ j)
    (hS1 : 2 ^ 23 ≤ S) (hS2 : S < 2 ^ 25) (ht : t ≤ 35) (hj : j ≤ 188) (up : ℕ)
    (hup : up = if (2 * Nat.sqrt (2 ^ 71 / S) + 1) * (2 * Nat.sqrt (2 ^ 71 / S) + 1) * S < 4 * 2 ^ 71 then 1 else 0)
    (hr : Finite r) (hru : units r = ((Nat.sqrt (2 ^ 71 / S) + up) * 2 ^ (188 + t - j) : ℕ)) :
    NearestR (1 / √(val x)) r := by
  set T := 71 + 2 * j - 2 * t with hT
  have h4t : (0 : ℕ) < 4 ^ t := by positivity
  have h4j : (0 : ℕ) < 4 ^ j := by positivity
  have key : 2 ^ T * 4 ^ t = 2 ^ 71 * 4 ^ j := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  have hpos : 0 < size x := by
    rcases Nat.eq_zero_or_pos (size x) with h | h
    · rw [h] at hsz; simp at hsz; omega
    · exact h
  have hdiv : 2 ^ T / size x = 2 ^ 71 / S := by
    rw [← Nat.mul_div_mul_right _ _ h4t, key, hsz, Nat.mul_div_mul_right _ _ h4j]
  have hcmp : ∀ c : ℕ, (c * size x < 4 * 2 ^ T ↔ c * S < 4 * 2 ^ 71) := fun c => by
    have e1 : c * size x * 4 ^ t = c * S * 4 ^ j := by rw [mul_assoc, hsz]; ring
    have e2 : 4 * 2 ^ T * 4 ^ t = 4 * 2 ^ 71 * 4 ^ j := by rw [mul_assoc, key]; ring
    rw [← Nat.mul_lt_mul_right h4t, e1, e2, Nat.mul_lt_mul_right h4j]
  refine rsqrt_nearest x r hx (size x) T rfl hpos (by omega) (by omega) ?_ up ?_ hr ?_
  · apply Nat.le_of_mul_le_mul_right _ h4t
    rw [show size x * 2 ^ 46 * 4 ^ t = S * 2 ^ 46 * 4 ^ j by rw [mul_right_comm, hsz]; ring, key]
    apply Nat.mul_le_mul_right; calc S * 2 ^ 46 ≤ 2 ^ 25 * 2 ^ 46 := Nat.mul_le_mul_right _ hS2.le
      _ = 2 ^ 71 := by norm_num
  · rw [hdiv, hup]; simp only [hcmp]
  · rw [hru, hdiv]; congr 3; omega

/-- the bits of n 2^d for 2^23 ≤ n ≤ 2^24 (n = 2^24 carries into the exponent) -/
def enc (n d : ℕ) : ℕ := (d + 1) * 8388608 + (n - 8388608)

theorem enc_ok (n d : ℕ) (h1 : 8388608 ≤ n) (h2 : n ≤ 16777216) (hd : d ≤ 252) :
    Finite (BitVec.ofNat 32 (enc n d)) ∧ neg (BitVec.ofNat 32 (enc n d)) = false ∧
      units (BitVec.ofNat 32 (enc n d)) = ((n * 2 ^ d : ℕ) : ℤ) := by
  have hlt : enc n d < 2 ^ 32 := by unfold enc; omega
  have ht : (BitVec.ofNat 32 (enc n d)).toNat = enc n d := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hneg : neg (BitVec.ofNat 32 (enc n d)) = false := by
    unfold neg; rw [ht]; unfold enc; simp; omega
  refine ⟨?_, hneg, ?_⟩
  · unfold Finite expo; rw [ht]; unfold enc; omega
  · have hsize : size (BitVec.ofNat 32 (enc n d)) = n * 2 ^ d := by
      unfold size expo frac; rw [ht]; unfold enc
      rcases lt_or_eq_of_le h2 with h | h
      · have e1 : ((d + 1) * 8388608 + (n - 8388608)) / 2 ^ 23 % 2 ^ 8 = d + 1 := by norm_num; omega
        have e2 : ((d + 1) * 8388608 + (n - 8388608)) % 2 ^ 23 = n - 8388608 := by norm_num; omega
        rw [e1, e2, if_neg (by omega), show d + 1 - 1 = d by omega, show (2:ℕ) ^ 23 + (n - 8388608) = n by norm_num; omega]
      · subst h
        have e1 : ((d + 1) * 8388608 + (16777216 - 8388608)) / 2 ^ 23 % 2 ^ 8 = d + 2 := by norm_num; omega
        have e2 : ((d + 1) * 8388608 + (16777216 - 8388608)) % 2 ^ 23 = 0 := by norm_num
        rw [e1, e2, if_neg (by omega), show d + 2 - 1 = d + 1 by omega]; rw [pow_succ]; ring
    unfold units; rw [hneg, hsize]; simp

/-- 2^71 / S and 2^71 % S from 2^39 / S and 2^39 % S -/
theorem div_two_steps (S : ℕ) (hS : 0 < S) :
    2 ^ 71 / S = 2 ^ 39 / S * 2 ^ 32 + 2 ^ 39 % S * 2 ^ 32 / S ∧ 2 ^ 71 % S = 2 ^ 39 % S * 2 ^ 32 % S := by
  have e : 2 ^ 71 = 2 ^ 39 % S * 2 ^ 32 + (2 ^ 39 / S * 2 ^ 32) * S := by
    have := Nat.mod_add_div (2 ^ 39) S
    calc (2 : ℕ) ^ 71 = 2 ^ 39 * 2 ^ 32 := by norm_num
      _ = (2 ^ 39 % S + S * (2 ^ 39 / S)) * 2 ^ 32 := by rw [this]
      _ = _ := by ring
  constructor
  · rw [e, Nat.add_mul_div_right _ _ hS]; ring
  · rw [e, Nat.add_mul_mod_self_right]

/-- the comparison from numbers below 2^64: N = 2^71 / S, R = 2^71 % S, q^2 ≤ N < (q+1)^2 -/
theorem up_by_rest (S q : ℕ) (hS : 0 < S) (h0 : q * q ≤ 2 ^ 71 / S) (h1 : 2 ^ 71 / S < (q + 1) * (q + 1)) :
    ((2 * q + 1) * (2 * q + 1) * S < 4 * 2 ^ 71) ↔
      (q * q + q < 2 ^ 71 / S ∨ (4 * (q * q + q - 2 ^ 71 / S) + 1) * S < 4 * (2 ^ 71 % S)) := by
  set N := 2 ^ 71 / S; set R := 2 ^ 71 % S
  have hNR : 2 ^ 71 = N * S + R := by rw [mul_comm]; exact (Nat.div_add_mod _ _).symm
  have hR : R < S := Nat.mod_lt _ hS
  rw [hNR]
  by_cases hc : q * q + q < N
  · simp only [hc, true_or, iff_true]
    have : 4 * (q * q + q) + 4 ≤ 4 * N := by omega
    nlinarith
  · simp only [hc, false_or]
    push_neg at hc
    obtain ⟨D, hD⟩ : ∃ D, q * q + q = N + D := ⟨q * q + q - N, by omega⟩
    rw [hD, show N + D - N = D by omega]
    have : (2 * q + 1) * (2 * q + 1) = 4 * (q * q + q) + 1 := by ring
    rw [this, hD]
    constructor <;> intro h <;> nlinarith

end One.F32
