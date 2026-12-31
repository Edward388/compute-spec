import One.Core

/-! # Values of expressions as natural numbers and as integers -/

set_option linter.all false

namespace One

variable {W : ℕ}

theorem tn_lit (n : ℕ) (h : n < 2 ^ W) : (BitVec.ofNat W n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem tn_shr (a b : BitVec W) : (a >>> b.toNat).toNat = a.toNat / 2 ^ b.toNat := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem tn_shl (a b : BitVec W) : (a <<< b.toNat).toNat = a.toNat * 2 ^ b.toNat % 2 ^ W := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem tn_sub {a b : BitVec W} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := by
  rw [BitVec.toNat_sub]
  have h1 := a.isLt; have h2 := b.isLt
  rw [show 2 ^ W - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ W by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem tn_bit (hW : 1 ≤ W) (b : Bool) : (bit W b).toNat = b.toNat := by
  unfold bit; apply tn_lit
  have : 2 ^ 1 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  cases b <;> simp <;> omega

/-- `x & (2^n - 1)`, also when the mask does not fit into a word -/
theorem tn_mask (x : BitVec W) (n : ℕ) : (x &&& BitVec.ofNat W (2 ^ n - 1)).toNat = x.toNat % 2 ^ n := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases h : i < W
  · simp [h, Bool.and_comm]
  · have : x.toNat.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [this]

/-- the mask made at run time: `(1 << s) - 1` is all ones if `s` is a word or more -/
theorem run_mask (hW : 1 ≤ W) (s : ℕ) : (BitVec.ofNat W 1 <<< s) - BitVec.ofNat W 1 = BitVec.ofNat W (2 ^ s - 1) := by
  have h1 : BitVec.ofNat W 1 <<< s = BitVec.ofNat W (2 ^ s) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mul_mod, one_mul]
  rw [h1]
  have h2 : BitVec.ofNat W (2 ^ s) = BitVec.ofNat W (2 ^ s - 1) + BitVec.ofNat W 1 := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel Nat.one_le_two_pow]
  rw [h2, BitVec.add_sub_cancel]

theorem ne_zero_iff (x : BitVec W) : x ≠ 0 ↔ x.toNat ≠ 0 := by
  rw [ne_eq, ne_eq, ← BitVec.toNat_inj]; simp

theorem ofInt_sub' (a b : ℤ) : BitVec.ofInt W (a - b) = BitVec.ofInt W a - BitVec.ofInt W b := by
  rw [sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg]

theorem tn_ite (c a b : BitVec W) : (if c ≠ 0 then a else b).toNat = if c.toNat ≠ 0 then a.toNat else b.toNat := by
  by_cases h : c = 0
  · subst h; simp
  · have h' := (ne_zero_iff c).1 h; rw [if_pos h, if_pos h']

theorem setV_same (s : State W) (i : ℕ) (x : BitVec W) : (s.setV i x).v i = x := by simp [State.setV]
theorem setV_ne (s : State W) {i j : ℕ} (x : BitVec W) (h : j ≠ i) : (s.setV i x).v j = s.v j := by simp [State.setV, Function.update_of_ne h]
theorem setV_w (s : State W) (i : ℕ) (x : BitVec W) : (s.setV i x).w = s.w := rfl

/-- one assignment -/
theorem run_set (N i : ℕ) (e : Exp) (s : State W) : ∃ s' : State W, (Stm.set i e).run N s = s' ∧ s'.v i = e.run N s ∧ (∀ j, j ≠ i → s'.v j = s.v j) ∧ s'.w = s.w :=
  ⟨s.setV i (e.run N s), rfl, setV_same _ _ _, fun j h => setV_ne _ _ h, rfl⟩

/-! ## signed words -/

/-- shift of a signed number, made from the shift of one that is not negative -/
theorem sshift {B : ℕ} (hB : B + 1 ≤ W) {t : ℤ} (h1 : -2 ^ (W - 1) ≤ t) (h2 : t < 2 ^ (W - 1)) :
    ((BitVec.ofInt W t + BitVec.ofNat W (2 ^ (W - 1))) >>> B) - BitVec.ofNat W (2 ^ (W - 1 - B)) = BitVec.ofInt W (t / 2 ^ B) := by
  have hp : (2:ℤ) ^ W = 2 ^ (W - 1) + 2 ^ (W - 1) := by rw [← two_mul, ← pow_succ']; congr 1; omega
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ t + 2 ^ (W - 1) by linarith)
  have hlt : n < 2 ^ W := by zify; rw [← hn, hp]; linarith
  have e1 : BitVec.ofInt W t + BitVec.ofNat W (2 ^ (W - 1)) = BitVec.ofNat W n := by
    have h3 : ((n : ℕ) : ℤ) = t + ((2 ^ (W - 1) : ℕ) : ℤ) := by push_cast; linarith
    rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add, h3]
  have e2 : BitVec.ofNat W n >>> B = BitVec.ofNat W (n / 2 ^ B) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, tn_lit _ hlt, Nat.shiftRight_eq_div_pow, tn_lit _ (lt_of_le_of_lt (Nat.div_le_self _ _) hlt)]
  have e3 : (2:ℤ) ^ (W - 1) = 2 ^ (W - 1 - B) * 2 ^ B := by rw [← pow_add]; congr 1; omega
  have e4 : ((n / 2 ^ B : ℕ) : ℤ) = t / 2 ^ B + 2 ^ (W - 1 - B) := by
    push_cast; rw [← hn, e3, Int.add_mul_ediv_right _ _ (by positivity)]
  rw [e1, e2, ← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast, e4, BitVec.sub_eq_iff_eq_add, ← BitVec.ofInt_add]
  push_cast; rfl

theorem smask (t : ℤ) {B : ℕ} (hB : B ≤ W) : ((BitVec.ofInt W t &&& BitVec.ofNat W (2 ^ B - 1)).toNat : ℤ) = t % 2 ^ B := by
  rw [tn_mask]; push_cast
  rw [BitVec.toNat_ofInt]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  push_cast
  exact Int.emod_emod_of_dvd _ (pow_dvd_pow 2 hB)

theorem tn_ofInt {t : ℤ} (h0 : 0 ≤ t) (h1 : t < 2 ^ W) : ((BitVec.ofInt W t).toNat : ℤ) = t := by
  rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]; push_cast
  exact Int.emod_eq_of_lt h0 h1

/-- all ones for a negative number, else 0 -/
def ones (W : ℕ) (b : Bool) : BitVec W := BitVec.ofInt W (if b then -1 else 0)

theorem flip_sign (t : ℤ) (b : Bool) : (BitVec.ofInt W t ^^^ ones W b) - ones W b = BitVec.ofInt W (if b then -t else t) := by
  cases b
  · simp [ones]
  · have : ones W true = BitVec.allOnes W := by simp [ones, BitVec.ofInt_neg, BitVec.neg_one_eq_allOnes]
    rw [this, BitVec.xor_allOnes]
    have h : -BitVec.ofInt W t = ~~~ BitVec.ofInt W t - BitVec.allOnes W := by
      rw [BitVec.neg_eq_not_add, ← BitVec.neg_one_eq_allOnes, BitVec.sub_eq_add_neg, BitVec.neg_neg]
    rw [← h]; simp [BitVec.ofInt_neg]

end One
