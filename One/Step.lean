import One.Whole
import One.Eval
import One.Round

/-! # One product into the boxes -/

set_option linter.all false
set_option exponentiation.threshold 1000
set_option maxRecDepth 8000

namespace One

variable {W : ℕ}

theorem run_num (N : ℕ) (s : State W) (n : ℕ) : (@OfNat.ofNat Exp n (instOfNatExp n)).run N s = BitVec.ofNat W n := rfl

/-- fraction with the leading one, and exponent, of a stored number: size = mant * 2^(ex1 - 1) -/
def mant (a : BitVec 16) : ℕ := frac a + if expo a ≠ 0 then 128 else 0
def ex1 (a : BitVec 16) : ℕ := if expo a ≠ 0 then expo a else 1

theorem size_eq (a : BitVec 16) : size a = mant a * 2 ^ (ex1 a - 1) := by
  unfold size mant ex1; by_cases h : expo a = 0
  · simp [h]
  · simp only [h, if_false, ne_eq, not_false_eq_true, if_true]; norm_num [add_comm]

theorem expo_lt (a : BitVec 16) : expo a < 256 := Nat.mod_lt _ (by norm_num)
theorem mant_lt (a : BitVec 16) : mant a < 256 := by
  have : frac a < 128 := Nat.mod_lt _ (by norm_num)
  unfold mant; split <;> omega
theorem ex1_range (a : BitVec 16) : 1 ≤ ex1 a ∧ ex1 a ≤ 255 := by have := expo_lt a; unfold ex1; split <;> omega

/-- the sign bit of a product -/
def sgn (a b : BitVec 16) : Bool := neg a != neg b

theorem neg_nat (a : BitVec 16) : a.toNat / 2 ^ 15 = (neg a).toNat := by
  have := a.isLt; unfold neg
  by_cases h : 2 ^ 15 ≤ a.toNat
  · rw [decide_eq_true h]; show _ = 1; omega
  · rw [decide_eq_false h]; show _ = 0; omega

theorem sgn_nat (a b : BitVec 16) : (a.toNat ^^^ b.toNat) / 2 ^ 15 = (sgn a b).toNat := by
  rw [Nat.xor_div_two_pow, neg_nat, neg_nat]; unfold sgn; cases neg a <;> cases neg b <;> rfl

def specB (a b : BitVec 16) : Bool := decide (expo a = 255) || decide (expo b = 255)

theorem units_mul (a b : BitVec 16) : units a * units b = (if sgn a b then -1 else 1) * ((mant a * mant b * 2 ^ (ex1 a + ex1 b - 2) : ℕ) : ℤ) := by
  have h1 := (ex1_range a).1; have h2 := (ex1_range b).1
  have e : (2:ℕ) ^ (ex1 a + ex1 b - 2) = 2 ^ (ex1 a - 1) * 2 ^ (ex1 b - 1) := by rw [← pow_add]; congr 1; omega
  unfold units sgn; rw [size_eq, size_eq, e]
  cases neg a <;> cases neg b <;> simp <;> ring

theorem run_seq (N : ℕ) (p q : Stm) (s : State W) : (Stm.seq p q).run N s = q.run N (p.run N s) := rfl

theorem fields_run (hW : 32 ≤ W) (N : ℕ) (s : State W) (a b : BitVec 16) (h0 : (s.v 0).toNat = a.toNat) (h1 : (s.v 1).toNat = b.toNat) :
    ∃ s' : State W, Whole.fields.run N s = s' ∧ s'.w = s.w ∧ (∀ j, 8 < j → s'.v j = s.v j) ∧
      (s'.v 2).toNat = expo a ∧ (s'.v 3).toNat = expo b ∧ (s'.v 4).toNat = mant a ∧ (s'.v 5).toNat = mant b ∧
      (s'.v 6).toNat = ex1 a + ex1 b - 2 ∧ (s'.v 7).toNat = (sgn a b).toNat ∧ (s'.v 8).toNat = (specB a b).toNat := by
  have hM : 2 ^ 32 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  have m255 : ∀ x : BitVec W, (x &&& BitVec.ofNat W 255).toNat = x.toNat % 2 ^ 8 := fun x => tn_mask x 8
  have m127 : ∀ x : BitVec W, (x &&& BitVec.ofNat W 127).toNat = x.toNat % 2 ^ 7 := fun x => tn_mask x 7
  have lit : ∀ n, n < 2 ^ 32 → (BitVec.ofNat W n).toNat = n := fun n h => tn_lit n (by omega)
  have la := a.isLt; have lb := b.isLt
  have x1 := expo_lt a; have x2 := expo_lt b; have x3 := mant_lt a; have x4 := mant_lt b; have x5 := ex1_range a; have x6 := ex1_range b
  unfold Whole.fields; simp only [run_seq]
  obtain ⟨s2, e2, v2, o2, w2⟩ := run_set N 2 ((Whole.a >>' 7) &' 255) s
  have v2' : (s2.v 2).toNat = expo a := by
    rw [v2]; simp only [Exp.run, Op.run, run_num, m255, tn_shr, h0]; rw [lit 7 (by norm_num)]; rfl
  rw [e2]
  obtain ⟨s3, e3, v3, o3, w3⟩ := run_set N 3 ((Whole.b >>' 7) &' 255) s2
  have v3' : (s3.v 3).toNat = expo b := by
    rw [v3]; simp only [Exp.run, Op.run, run_num, m255, tn_shr, o2 1 (by decide), h1]; rw [lit 7 (by norm_num)]; rfl
  rw [e3]
  obtain ⟨s4, e4, v4, o4, w4⟩ := run_set N 4 ((Whole.a &' 127) +' .sel Whole.ea 128 0) s3
  have v4' : (s4.v 4).toNat = mant a := by
    rw [v4]; simp only [Exp.run, Op.run, run_num, BitVec.toNat_add, m127, tn_ite, o3 0 (by decide), o2 0 (by decide), o3 2 (by decide), v2', h0]
    rw [lit 128 (by norm_num), lit 0 (by norm_num)]; exact Nat.mod_eq_of_lt (by show mant a < _; omega)
  rw [e4]
  obtain ⟨s5, e5, v5, o5, w5⟩ := run_set N 5 ((Whole.b &' 127) +' .sel Whole.eb 128 0) s4
  have v5' : (s5.v 5).toNat = mant b := by
    rw [v5]; simp only [Exp.run, Op.run, run_num, BitVec.toNat_add, m127, tn_ite, o4 1 (by decide), o3 1 (by decide), o2 1 (by decide), o4 3 (by decide), v3', h1]
    rw [lit 128 (by norm_num), lit 0 (by norm_num)]; exact Nat.mod_eq_of_lt (by show mant b < _; omega)
  rw [e5]
  have f2 : (s5.v 2).toNat = expo a := by rw [o5 2 (by decide), o4 2 (by decide), o3 2 (by decide), v2']
  have f3 : (s5.v 3).toNat = expo b := by rw [o5 3 (by decide), o4 3 (by decide), v3']
  have f4 : (s5.v 4).toNat = mant a := by rw [o5 4 (by decide), v4']
  have f0 : (s5.v 0).toNat = a.toNat := by rw [o5 0 (by decide), o4 0 (by decide), o3 0 (by decide), o2 0 (by decide), h0]
  have f1 : (s5.v 1).toNat = b.toNat := by rw [o5 1 (by decide), o4 1 (by decide), o3 1 (by decide), o2 1 (by decide), h1]
  obtain ⟨s6, e6, v6, o6, w6⟩ := run_set N 6 ((.sel Whole.ea Whole.ea 1 +' .sel Whole.eb Whole.eb 1) -' 2) s5
  have v6' : (s6.v 6).toNat = ex1 a + ex1 b - 2 := by
    have hs : ((.sel Whole.ea Whole.ea 1 +' .sel Whole.eb Whole.eb 1 : Exp).run N s5).toNat = ex1 a + ex1 b := by
      show ((if s5.v 2 ≠ 0 then s5.v 2 else BitVec.ofNat W 1) + (if s5.v 3 ≠ 0 then s5.v 3 else BitVec.ofNat W 1)).toNat = _
      rw [BitVec.toNat_add, tn_ite, tn_ite, f2, f3, lit 1 (by norm_num)]
      exact Nat.mod_eq_of_lt (by show ex1 a + ex1 b < _; omega)
    have hl : ((2 : Exp).run N s5).toNat = 2 := lit 2 (by norm_num)
    rw [v6]; show (Exp.run N s5 _ - Exp.run N s5 _).toNat = _
    rw [tn_sub (by rw [hs, hl]; omega), hs, hl]
  rw [e6]
  obtain ⟨s7, e7, v7, o7, w7⟩ := run_set N 7 ((Whole.a ^' Whole.b) >>' 15) s6
  have v7' : (s7.v 7).toNat = (sgn a b).toNat := by
    rw [v7]; simp only [Exp.run, Op.run, run_num, tn_shr, BitVec.toNat_xor, o6 0 (by decide), o6 1 (by decide), f0, f1]
    rw [lit 15 (by norm_num), sgn_nat]
  rw [e7]
  obtain ⟨s8, e8, v8, o8, w8⟩ := run_set N 8 ((Whole.ea =' 255) |' (Whole.eb =' 255)) s7
  have v8' : (s8.v 8).toNat = (specB a b).toNat := by
    have q : ∀ (x : BitVec W) (n : ℕ) (_ : Decidable (x = BitVec.ofNat W 255)), x.toNat = n → n < 256 → (decide (x = BitVec.ofNat W 255)) = decide (n = 255) := by
      intro x n _ hx hn; rw [decide_eq_decide]; rw [← BitVec.toNat_inj, lit 255 (by norm_num), hx]
    have a1 : (bit W (decide (s7.v 2 = BitVec.ofNat W 255))).toNat = (decide (expo a = 255)).toNat := by
      rw [tn_bit (by omega), q _ (expo a) _ (by rw [o7 2 (by decide), o6 2 (by decide), f2]) x1]
    have a2 : (bit W (decide (s7.v 3 = BitVec.ofNat W 255))).toNat = (decide (expo b = 255)).toNat := by
      rw [tn_bit (by omega), q _ (expo b) _ (by rw [o7 3 (by decide), o6 3 (by decide), f3]) x2]
    rw [v8]; show (bit W (decide (s7.v 2 = BitVec.ofNat W 255)) ||| bit W (decide (s7.v 3 = BitVec.ofNat W 255))).toNat = _
    rw [BitVec.toNat_or, a1, a2]
    unfold specB; cases decide (expo a = 255) <;> cases decide (expo b = 255) <;> rfl
  rw [e8]
  refine ⟨s8, rfl, by rw [w8, w7, w6, w5, w4, w3, w2], fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, v8'⟩
  · rw [o8 j (by omega), o7 j (by omega), o6 j (by omega), o5 j (by omega), o4 j (by omega), o3 j (by omega), o2 j (by omega)]
  · rw [o8 2 (by decide), o7 2 (by decide), o6 2 (by decide), f2]
  · rw [o8 3 (by decide), o7 3 (by decide), o6 3 (by decide), f3]
  · rw [o8 4 (by decide), o7 4 (by decide), o6 4 (by decide), f4]
  · rw [o8 5 (by decide), o7 5 (by decide), o6 5 (by decide), v5']
  · rw [o8 6 (by decide), o7 6 (by decide), v6']
  · rw [o8 7 (by decide), v7']

def nanB (a b : BitVec 16) : Bool :=
  specB a b && (decide (expo a = 255) && decide (128 < mant a) || decide (expo b = 255) && decide (128 < mant b) || decide (mant a = 0) || decide (mant b = 0))

theorem flags_run (hW : 32 ≤ W) (N : ℕ) (s : State W) (a b : BitVec 16) (n p m : Bool)
    (h2 : (s.v 2).toNat = expo a) (h3 : (s.v 3).toNat = expo b) (h4 : (s.v 4).toNat = mant a) (h5 : (s.v 5).toNat = mant b)
    (h7 : (s.v 7).toNat = (sgn a b).toNat) (h8 : (s.v 8).toNat = (specB a b).toNat)
    (hn : (s.v 10).toNat = n.toNat) (hp : (s.v 11).toNat = p.toNat) (hm : (s.v 12).toNat = m.toNat) :
    ∃ s' : State W, Whole.flags.run N s = s' ∧ s'.w = s.w ∧ (∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → s'.v j = s.v j) ∧
      (s'.v 10).toNat = (n || nanB a b).toNat ∧ (s'.v 11).toNat = (p || specB a b && !sgn a b).toNat ∧ (s'.v 12).toNat = (m || specB a b && sgn a b).toNat := by
  have hM : 2 ^ 32 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  have lit : ∀ n, n < 2 ^ 32 → (BitVec.ofNat W n).toNat = n := fun n h => tn_lit n (by omega)
  have q : ∀ (x : BitVec W) (n c : ℕ) (_ : Decidable (x = BitVec.ofNat W c)), x.toNat = n → c < 2 ^ 32 → (decide (x = BitVec.ofNat W c)) = decide (n = c) := by
    intro x n c _ hx hc; rw [decide_eq_decide]; rw [← BitVec.toNat_inj, lit c hc, hx]
  unfold Whole.flags; simp only [run_seq]
  obtain ⟨s1, e1, v1, o1, w1⟩ := run_set N 10 (Whole.nan |' (Whole.sp &' (((Whole.ea =' 255) &' ((128 : Exp) <' Whole.ma)) |' ((Whole.eb =' 255) &' ((128 : Exp) <' Whole.mb)) |' (Whole.ma =' 0) |' (Whole.mb =' 0)))) s
  have v1' : (s1.v 10).toNat = (n || nanB a b).toNat := by
    have one : 1 ≤ W := by omega
    have a1 : (bit W (decide (s.v 2 = BitVec.ofNat W 255))).toNat = (decide (expo a = 255)).toNat := by rw [tn_bit one, q _ _ 255 _ h2 (by norm_num)]
    have a2 : (bit W (decide (s.v 3 = BitVec.ofNat W 255))).toNat = (decide (expo b = 255)).toNat := by rw [tn_bit one, q _ _ 255 _ h3 (by norm_num)]
    have a3 : (bit W (decide (s.v 4 = BitVec.ofNat W 0))).toNat = (decide (mant a = 0)).toNat := by rw [tn_bit one, q _ _ 0 _ h4 (by norm_num)]
    have a4 : (bit W (decide (s.v 5 = BitVec.ofNat W 0))).toNat = (decide (mant b = 0)).toNat := by rw [tn_bit one, q _ _ 0 _ h5 (by norm_num)]
    have a5 : (bit W (decide ((BitVec.ofNat W 128).toNat < (s.v 4).toNat))).toNat = (decide (128 < mant a)).toNat := by rw [tn_bit one, h4, lit 128 (by norm_num)]
    have a6 : (bit W (decide ((BitVec.ofNat W 128).toNat < (s.v 5).toNat))).toNat = (decide (128 < mant b)).toNat := by rw [tn_bit one, h5, lit 128 (by norm_num)]
    rw [v1]
    show (s.v 10 ||| (s.v 8 &&& ((((bit W (decide (s.v 2 = BitVec.ofNat W 255)) &&& bit W (decide ((BitVec.ofNat W 128).toNat < (s.v 4).toNat))) ||| (bit W (decide (s.v 3 = BitVec.ofNat W 255)) &&& bit W (decide ((BitVec.ofNat W 128).toNat < (s.v 5).toNat)))) ||| bit W (decide (s.v 4 = BitVec.ofNat W 0))) ||| bit W (decide (s.v 5 = BitVec.ofNat W 0))))).toNat = _
    simp only [BitVec.toNat_or, BitVec.toNat_and]; rw [a1, a2, a3, a4, a5, a6, hn, h8]
    unfold nanB
    generalize decide (expo a = 255) = u1; generalize decide (expo b = 255) = u2; generalize decide (128 < mant a) = u3; generalize decide (128 < mant b) = u4
    generalize decide (mant a = 0) = u5; generalize decide (mant b = 0) = u6; generalize specB a b = u7
    cases n <;> cases u1 <;> cases u2 <;> cases u3 <;> cases u4 <;> cases u5 <;> cases u6 <;> cases u7 <;> rfl
  rw [e1]
  obtain ⟨s2, e2, v2, o2, w2⟩ := run_set N 11 (Whole.pinf |' (Whole.sp &' (Whole.s ^' 1))) s1
  have v2' : (s2.v 11).toNat = (p || specB a b && !sgn a b).toNat := by
    rw [v2]; simp only [Exp.run, Op.run, run_num, BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_xor, o1 11 (by decide), o1 8 (by decide), o1 7 (by decide), hp, h8, h7]
    rw [lit 1 (by norm_num)]; generalize specB a b = u1; generalize sgn a b = u2; cases p <;> cases u1 <;> cases u2 <;> rfl
  rw [e2]
  obtain ⟨s3, e3, v3, o3, w3⟩ := run_set N 12 (Whole.ninf |' (Whole.sp &' Whole.s)) s2
  have v3' : (s3.v 12).toNat = (m || specB a b && sgn a b).toNat := by
    rw [v3]; simp only [Exp.run, Op.run, run_num, BitVec.toNat_or, BitVec.toNat_and, o2 12 (by decide), o1 12 (by decide), o2 8 (by decide), o1 8 (by decide), o2 7 (by decide), o1 7 (by decide), hm, h8, h7]
    generalize specB a b = u1; generalize sgn a b = u2; cases m <;> cases u1 <;> cases u2 <;> rfl
  rw [e3]
  exact ⟨s3, rfl, by rw [w3, w2, w1], fun j h h' h'' => by rw [o3 j h'', o2 j h', o1 j h], by rw [o3 10 (by decide), o2 10 (by decide), v1'], by rw [o3 11 (by decide), v2'], v3'⟩

end One
