import One.G.RsqrtProg

/-! # The rsqrt program gives the nearest fp32 to 1/√x (`rsqrt_prog_right`) -/

set_option linter.all false
set_option maxRecDepth 200000

namespace One.G.RS
open One One.F32

variable {W : ℕ}

@[simp] theorem setV_v (s : State W) (i : ℕ) (x : BitVec W) (j : ℕ) : (s.setV i x).v j = if j = i then x else s.v j := by
  simp [State.setV, Function.update_apply]

/-- the variables a statement may write -/
def wr : Stm → ℕ → Bool
  | .skip, _ => false
  | .set i _, j => i == j
  | .put _ _, _ => false
  | .seq a b, j => wr a j || wr b j
  | .loop i _ b, j => i == j || wr b j

theorem times_succ {α : Type*} (n : ℕ) (f : ℕ → α → α) (a : α) : times (n + 1) f a = f n (times n f a) := rfl
theorem times_zero {α : Type*} (f : ℕ → α → α) (a : α) : times 0 f a = a := rfl

theorem run_other (b : Stm) (N j : ℕ) (h : wr b j = false) (s : State W) : (b.run N s).v j = s.v j := by
  induction b generalizing s with
  | skip => rfl
  | set i e => simp [wr] at h; simp [Stm.run]; intro h'; exact absurd h'.symm h
  | put a e => simp only [Stm.run]; split <;> rfl
  | seq a b iha ihb => simp [wr] at h; simp only [Stm.run]; rw [ihb h.2, iha h.1]
  | loop i n b ih =>
    simp [wr] at h; simp only [Stm.run]
    induction n with
    | zero => rfl
    | succ n ihn => rw [times_succ, ih h.2]; simp; rw [if_neg (fun e => h.1 e.symm)]; exact ihn

theorem loop_inv (i n N : ℕ) (b : Stm) (P : ℕ → State W → Prop) (s : State W) (h0 : P 0 s)
    (hs : ∀ k < n, ∀ s, P k s → P (k + 1) (b.run N (s.setV i (BitVec.ofNat W k)))) : P n ((Stm.loop i n b).run N s) := by
  simp only [Stm.run]
  suffices ∀ m ≤ n, P m (times m (fun k s => b.run N (s.setV i (BitVec.ofNat W k))) s) from this n le_rfl
  intro m hm; induction m with
  | zero => exact h0
  | succ m ih => rw [times_succ]; exact hs m (by omega) _ (ih (by omega))

/-! ## BitVec 64 to whole numbers -/

theorem tn_add {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
theorem tn_mul {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) : (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]
theorem tn_shl {a : BitVec 64} {n : ℕ} (h : a.toNat * 2 ^ n < 2 ^ 64) : (a <<< n).toNat = a.toNat * 2 ^ n := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]
theorem tn_shr (a : BitVec 64) (n : ℕ) : (a >>> n).toNat = a.toNat / 2 ^ n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
theorem tn_sub {a b : BitVec 64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := BitVec.toNat_sub_of_le h
theorem tn_lit {n : ℕ} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
theorem tn_mask (a : BitVec 64) (k : ℕ) (hk : k ≤ 64) : (a &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = a.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, tn_lit (by have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hk; omega), Nat.and_two_pow_sub_one_eq_mod]
theorem tn_bit (c : Bool) : (bit 64 c).toNat = if c then 1 else 0 := by cases c <;> simp [bit]
theorem bit_ne (c : Bool) : (bit 64 c ≠ 0) = (c = true) := by cases c <;> simp [bit]

/-! ## The first part: the fields of x -/

def mN (x : BitVec 32) : ℕ := if F32.expo x = 0 then F32.frac x else 2 ^ 23 + F32.frac x
def kN (x : BitVec 32) : ℕ := F32.expo x - 1

theorem x_lt (x : BitVec 32) : x.toNat < 2 ^ 32 := x.isLt

theorem pre1_vals (x : BitVec 32) (s : State 64) (h0 : s.v 0 = x.setWidth 64) :
    let s' := pre1.run 1 s
    (s'.v 2).toNat = F32.expo x ∧ (s'.v 3).toNat = F32.frac x ∧ (s'.v 4).toNat = (if F32.neg x then 1 else 0) ∧ (s'.v 5).toNat = mN x ∧
      (s'.v 7).toNat = mN x * 2 ^ (kN x % 2) ∧ (s'.v 8).toNat = kN x / 2 ∧ (s'.v 9).toNat = 0 := by
  intro s'
  have hx : (s.v 0).toNat = x.toNat := by rw [h0, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x_lt x; omega)]
  have hxl := x_lt x
  have e2 : (s'.v 2).toNat = F32.expo x := by
    simp only [s', pre1, sq, Stm.run, Exp.run, Op.run, v, l, B, setV_v]; simp
    rw [hx, Nat.shiftRight_eq_div_pow, show (255:ℕ) = 2 ^ 8 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]; rfl
  have hA : (BitVec.setWidth 64 x >>> 23 &&& 255#64).toNat = F32.expo x := by
    simp; rw [Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow, show (255:ℕ) = 2 ^ 8 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]; rfl
  have hB : (BitVec.setWidth 64 x &&& 8388607#64).toNat = F32.frac x := by
    simp; rw [Nat.mod_eq_of_lt (by omega), show (8388607:ℕ) = 2 ^ 23 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]; rfl
  have hc : (BitVec.setWidth 64 x >>> 23 &&& 255#64 = 0#64) ↔ F32.expo x = 0 := by rw [← BitVec.toNat_inj, hA]; simp
  have hfl : F32.frac x < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
  have hX : x.toNat % 18446744073709551616 = x.toNat := Nat.mod_eq_of_lt (by omega)
  have hF : x.toNat &&& 8388607 = F32.frac x := by rw [show (8388607:ℕ) = 2 ^ 23 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]; rfl
  have hE : x.toNat >>> 23 &&& 255 = F32.expo x := by
    rw [Nat.shiftRight_eq_div_pow, show (255:ℕ) = 2 ^ 8 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]; rfl
  have hE' : x.toNat / 8388608 &&& 255 = F32.expo x := by rw [← hE, Nat.shiftRight_eq_div_pow]
  have hel : F32.expo x < 2 ^ 8 := Nat.mod_lt _ (by norm_num)
  have e5 : (s'.v 5).toNat = mN x := by
    have h5 : s'.v 5 = if s.v 0 >>> 23 &&& 255#64 = 0#64 then s.v 0 &&& 8388607#64 else (s.v 0 &&& 8388607#64) + 8388608#64 := by
      simp only [s', pre1, sq, Stm.run, Exp.run, Op.run, v, l, B, setV_v]; simp
    rw [h5, h0]; unfold mN
    split_ifs with h1 h2 h2
    · exact hB
    · exact absurd (hc.1 h1) h2
    · exact absurd (hc.2 h2) h1
    · rw [tn_add (by rw [hB, tn_lit (by norm_num)]; omega), hB, tn_lit (by norm_num)]; omega
  have e6 : (s'.v 6).toNat = kN x := by
    have h6 : s'.v 6 = if s.v 0 >>> 23 &&& 255#64 = 0#64 then 0#64 else (s.v 0 >>> 23 &&& 255#64) - 1#64 := by
      simp only [s', pre1, sq, Stm.run, Exp.run, Op.run, v, l, B, setV_v]; simp
    rw [h6, h0]; unfold kN
    split_ifs with h1
    · rw [hc.1 h1]; rfl
    · have h2 := (not_congr hc).1 h1
      rw [tn_sub (by rw [hA, tn_lit (by norm_num)]; omega), hA, tn_lit (by norm_num)]
  have e7 : (s'.v 7).toNat = mN x * 2 ^ (kN x % 2) := by
    have h7 : s'.v 7 = s'.v 5 <<< ((s'.v 6 &&& 1#64).toNat) := by
      simp only [s', pre1, sq, Stm.run, Exp.run, Op.run, v, l, B, setV_v]; simp
    have hm : mN x < 2 ^ 24 := by unfold mN; split_ifs <;> omega
    have h61 : (s'.v 6 &&& 1#64).toNat = kN x % 2 := by
      rw [show (1#64) = BitVec.ofNat 64 (2 ^ 1 - 1) by rfl, tn_mask _ 1 (by norm_num), e6]; norm_num
    rw [h7, h61, tn_shl, e5]
    rw [e5]; rcases Nat.mod_two_eq_zero_or_one (kN x) with h | h <;> rw [h] <;> omega
  have e8 : (s'.v 8).toNat = kN x / 2 := by
    simp only [s', pre1, sq, Stm.run, Exp.run, Op.run, v, l, B, setV_v]; simp only [h0]; simp
    by_cases he : F32.expo x = 0
    · simp only [hc.2 he]; simp [hX, hF, hE, mN, kN, he, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      all_goals (first | omega | (rcases Nat.mod_two_eq_zero_or_one (F32.expo x - 1) with h | h <;> simp [h] <;> omega))
    · simp only [(not_congr hc).2 he]; simp [hX, hF, hE, mN, kN, he, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      have hs : (18446744073709551615 + F32.expo x) % 18446744073709551616 = F32.expo x - 1 := by omega
      simp only [hE', hs, kN]
  have e3 : (s'.v 3).toNat = F32.frac x := by
    simp only [s', pre1, sq, Stm.run, Exp.run, Op.run, v, l, B, setV_v]; simp
    rw [hx, hF]
  have e4 : (s'.v 4).toNat = (if F32.neg x then 1 else 0) := by
    simp only [s', pre1, sq, Stm.run, Exp.run, Op.run, v, l, B, setV_v]; simp
    rw [hx, Nat.shiftRight_eq_div_pow]; unfold F32.neg; split_ifs with h <;> simp at h <;> omega
  have e9 : (s'.v 9).toNat = 0 := by
    simp only [s', pre1, sq, Stm.run, Exp.run, Op.run, v, l, B, setV_v]; simp
  exact ⟨e2, e3, e4, e5, e7, e8, e9⟩

theorem body1_shape (s : State 64) (k : ℕ) :
    let s' := body1.run 1 (s.setV 20 (BitVec.ofNat 64 k))
    s'.v 7 = (if Op.lt.run (s.v 7) (BitVec.ofNat 64 8388608) ≠ 0 then Op.shl.run (s.v 7) (BitVec.ofNat 64 2) else s.v 7) ∧
    s'.v 9 = (if Op.lt.run (s.v 7) (BitVec.ofNat 64 8388608) ≠ 0 then Op.add.run (s.v 9) (BitVec.ofNat 64 1) else s.v 9) := by
  intro s'; constructor <;> rfl

theorem body2_shape (s : State 64) (k : ℕ) :
    let s' := body2.run 1 (s.setV 21 (BitVec.ofNat 64 k))
    let c := Op.add.run (s.v 16) (Op.shl.run (BitVec.ofNat 64 1) (Op.sub.run (BitVec.ofNat 64 24) (BitVec.ofNat 64 k)))
    s'.v 16 = (if Op.lt.run (Op.mul.run c c) (Op.add.run (s.v 13) (BitVec.ofNat 64 1)) ≠ 0 then c else s.v 16) := by
  intro s' c; rfl

theorem lt_run (a b : BitVec 64) : (Op.lt.run a b ≠ 0) ↔ a.toNat < b.toNat := by
  simp only [Op.run]; rw [bit_ne]; simp

/-- the twelve rounds that bring S to [2^23, 2^25) -/
theorem loop1_right (s : State 64) (S0 : ℕ) (h7 : (s.v 7).toNat = S0) (h9 : (s.v 9).toNat = 0) (hS0 : 0 < S0) (hS1 : S0 < 2 ^ 25) :
    let s' := (Stm.loop 20 12 body1).run 1 s
    (s'.v 7).toNat = S0 * 4 ^ (s'.v 9).toNat ∧ (s'.v 9).toNat ≤ 12 ∧ 2 ^ 23 ≤ (s'.v 7).toNat ∧ (s'.v 7).toNat < 2 ^ 25 := by
  intro s'
  have key := loop_inv 20 12 1 body1 (fun k (s : State 64) => (s.v 7).toNat = S0 * 4 ^ (s.v 9).toNat ∧ (s.v 9).toNat ≤ k ∧
      (s.v 7).toNat < 2 ^ 25 ∧ (2 ^ 23 ≤ (s.v 7).toNat ∨ (s.v 9).toNat = k)) s
    ⟨by rw [h7, h9]; simp, by rw [h9], by rw [h7]; exact hS1, Or.inr h9⟩ (by
      intro k hk s ⟨a1, a2, a3, a4⟩
      obtain ⟨b7, b9⟩ := body1_shape s k
      rw [b7, b9]
      have l8 : (BitVec.ofNat 64 8388608).toNat = 8388608 := tn_lit (by norm_num)
      by_cases hc : (s.v 7).toNat < 8388608
      · have hc' : Op.lt.run (s.v 7) (BitVec.ofNat 64 8388608) ≠ 0 := (lt_run _ _).2 (by rw [l8]; exact hc)
        rw [if_pos hc', if_pos hc']
        have e7 : (Op.shl.run (s.v 7) (BitVec.ofNat 64 2)).toNat = (s.v 7).toNat * 4 := by
          simp only [Op.run]; rw [tn_lit (by norm_num), tn_shl (by norm_num; omega)]; norm_num
        have e9 : (Op.add.run (s.v 9) (BitVec.ofNat 64 1)).toNat = (s.v 9).toNat + 1 := by
          simp only [Op.run]; rw [tn_add (by rw [tn_lit (by norm_num)]; omega), tn_lit (by norm_num)]
        rw [e7, e9]
        have : (s.v 9).toNat = k := by omega
        refine ⟨by rw [a1, pow_succ]; ring, by omega, by omega, Or.inr (by omega)⟩
      · have hc' : ¬ Op.lt.run (s.v 7) (BitVec.ofNat 64 8388608) ≠ 0 := fun h => hc (by rw [← l8]; exact (lt_run _ _).1 h)
        rw [if_neg hc', if_neg hc']
        exact ⟨a1, by omega, a3, Or.inl (by omega)⟩)
  obtain ⟨a1, a2, a3, a4⟩ := key
  refine ⟨a1, a2, ?_, a3⟩
  rcases a4 with h | h
  · exact h
  · rw [a1, h]; calc 2 ^ 23 ≤ 1 * 4 ^ 12 := by norm_num
      _ ≤ S0 * 4 ^ 12 := Nat.mul_le_mul_right _ hS0

/-- the twenty-five rounds of the integer square root, bits 24 .. 0 -/
theorem loop2_right (s : State 64) (N : ℕ) (h13 : (s.v 13).toNat = N) (h16 : (s.v 16).toNat = 0) (hN : N < 2 ^ 50) :
    (((Stm.loop 21 25 body2).run 1 s).v 16).toNat = Nat.sqrt N := by
  have key := loop_inv 21 25 1 body2 (fun k (s : State 64) => (s.v 13).toNat = N ∧ (s.v 16).toNat * (s.v 16).toNat ≤ N ∧
      N < ((s.v 16).toNat + 2 ^ (25 - k)) * ((s.v 16).toNat + 2 ^ (25 - k)) ∧ 2 ^ (25 - k) ∣ (s.v 16).toNat) s
    ⟨h13, by rw [h16]; simp, by rw [h16]; norm_num; omega, by rw [h16]; exact dvd_zero _⟩ (by
      intro k hk s ⟨a0, a1, a2, a3⟩
      have b16 := body2_shape s k
      have f13 : (s.setV 21 (BitVec.ofNat 64 k)).v 13 = s.v 13 := by simp
      have w13 : wr body2 13 = false := by decide
      refine ⟨by rw [run_other _ _ _ w13, f13, a0], ?_⟩
      rw [b16]
      set q := (s.v 16).toNat with hq
      have hb : (Op.sub.run (BitVec.ofNat 64 24) (BitVec.ofNat 64 k)).toNat = 24 - k := by
        have hk64 : k < 2 ^ 64 := by omega
        simp only [Op.run]; rw [tn_sub (by rw [tn_lit (n := 24) (by norm_num), tn_lit hk64]; omega), tn_lit (n := 24) (by norm_num), tn_lit hk64]
      have hp : 2 ^ (24 - k) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hq25 : q < 2 ^ 25 := by
        by_contra h; push_neg at h; have : 2 ^ 25 * 2 ^ 25 ≤ q * q := Nat.mul_le_mul h h; omega
      have hsh : (Op.shl.run (BitVec.ofNat 64 1) (Op.sub.run (BitVec.ofNat 64 24) (BitVec.ofNat 64 k))).toNat = 2 ^ (24 - k) := by
        simp only [Op.run] at hb ⊢; rw [hb, tn_shl (by rw [tn_lit (by norm_num)]; omega), tn_lit (by norm_num)]; ring
      set c := Op.add.run (s.v 16) (Op.shl.run (BitVec.ofNat 64 1) (Op.sub.run (BitVec.ofNat 64 24) (BitVec.ofNat 64 k))) with hcd
      have hc : c.toNat = q + 2 ^ (24 - k) := by
        rw [hcd]; simp only [Op.run] at hsh ⊢; rw [tn_add (by rw [hsh]; omega), hsh]
      have hbig : (q + 2 ^ (24 - k)) * (q + 2 ^ (24 - k)) < 2 ^ 64 := by
        have : q + 2 ^ (24 - k) < 2 ^ 26 := by omega
        calc _ ≤ 2 ^ 26 * 2 ^ 26 := Nat.mul_le_mul this.le this.le
          _ < 2 ^ 64 := by norm_num
      have hcc : (Op.mul.run c c).toNat = (q + 2 ^ (24 - k)) * (q + 2 ^ (24 - k)) := by
        simp only [Op.run]; rw [tn_mul (by rw [hc]; exact hbig), hc]
      have hn1 : (Op.add.run (s.v 13) (BitVec.ofNat 64 1)).toNat = N + 1 := by
        simp only [Op.run]; rw [tn_add (by rw [a0, tn_lit (by norm_num)]; omega), a0, tn_lit (by norm_num)]
      have e25 : 2 ^ (25 - k) = 2 * 2 ^ (24 - k) := by rw [show 25 - k = 24 - k + 1 by omega, pow_succ]; ring
      rw [e25] at a2 a3
      rw [show 25 - (k + 1) = 24 - k by omega]
      by_cases hl : (q + 2 ^ (24 - k)) * (q + 2 ^ (24 - k)) < N + 1
      · rw [if_pos ((lt_run _ _).2 (by rw [hcc, hn1]; exact hl)), hc]
        refine ⟨by omega, by nlinarith, ?_⟩
        exact Nat.dvd_add (Nat.dvd_trans (Dvd.intro_left 2 rfl) a3) dvd_rfl
      · rw [if_neg (fun h => hl (by rw [← hcc, ← hn1]; exact (lt_run _ _).1 h))]
        exact ⟨a1, by push_neg at hl; linarith, Nat.dvd_trans (Dvd.intro_left 2 rfl) a3⟩)
  obtain ⟨a0, a1, a2, a3⟩ := key
  simp only [show 25 - 25 = 0 by rfl, pow_zero] at a2
  exact (Nat.eq_sqrt.2 ⟨a1, a2⟩)

theorem mid_right (s : State 64) (S : ℕ) (h7 : (s.v 7).toNat = S) (hS1 : 2 ^ 23 ≤ S) (hS2 : S < 2 ^ 25) :
    let s' := mid.run 1 s
    (s'.v 13).toNat = 2 ^ 71 / S ∧ (s'.v 14).toNat = 2 ^ 71 % S ∧ (s'.v 16).toNat = 0 := by
  intro s'
  set c11 := Op.div.run (BitVec.ofNat 64 (2 ^ 39)) (s.v 7)
  set c12 := Op.mod.run (BitVec.ofNat 64 (2 ^ 39)) (s.v 7)
  have h13 : s'.v 13 = Op.add.run (Op.shl.run c11 (BitVec.ofNat 64 32)) (Op.div.run (Op.shl.run c12 (BitVec.ofNat 64 32)) (s.v 7)) := rfl
  have h14 : s'.v 14 = Op.mod.run (Op.shl.run c12 (BitVec.ofNat 64 32)) (s.v 7) := rfl
  have h16 : s'.v 16 = BitVec.ofNat 64 0 := rfl
  have hSp : 0 < S := by omega
  have l39 : (BitVec.ofNat 64 (2 ^ 39)).toNat = 2 ^ 39 := tn_lit (by norm_num)
  have l32 : (BitVec.ofNat 64 32).toNat = 32 := tn_lit (by norm_num)
  have e11 : c11.toNat = 2 ^ 39 / S := by simp only [c11, Op.run]; rw [BitVec.toNat_udiv, l39, h7]
  have e12 : c12.toNat = 2 ^ 39 % S := by simp only [c12, Op.run]; rw [BitVec.toNat_umod, l39, h7]
  have b11 : 2 ^ 39 / S ≤ 2 ^ 16 := by
    apply Nat.div_le_of_le_mul
    calc 2 ^ 39 = 2 ^ 23 * 2 ^ 16 := by norm_num
      _ ≤ S * 2 ^ 16 := Nat.mul_le_mul_right _ hS1
  have b12 : 2 ^ 39 % S < 2 ^ 25 := lt_trans (Nat.mod_lt _ hSp) hS2
  have s11 : (Op.shl.run c11 (BitVec.ofNat 64 32)).toNat = 2 ^ 39 / S * 2 ^ 32 := by
    have hb : 2 ^ 39 / S * 2 ^ 32 < 2 ^ 64 := lt_of_le_of_lt (Nat.mul_le_mul_right _ b11) (by norm_num)
    simp only [Op.run]; rw [l32, tn_shl (by rw [e11]; exact hb), e11]
  have s12 : (Op.shl.run c12 (BitVec.ofNat 64 32)).toNat = 2 ^ 39 % S * 2 ^ 32 := by
    have hb : 2 ^ 39 % S * 2 ^ 32 < 2 ^ 64 := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right b12 (by norm_num)) (by norm_num)
    simp only [Op.run]; rw [l32, tn_shl (by rw [e12]; exact hb), e12]
  obtain ⟨d1, d2⟩ := div_two_steps S hSp
  have bq : 2 ^ 39 % S * 2 ^ 32 / S < 2 ^ 32 := by
    rw [Nat.div_lt_iff_lt_mul hSp, mul_comm (2 ^ 32) S]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hSp) (by norm_num)
  refine ⟨?_, ?_, by rw [h16]; rfl⟩
  · rw [h13]; simp only [Op.run] at s11 s12 ⊢
    have hb : 2 ^ 39 / S * 2 ^ 32 + 2 ^ 39 % S * 2 ^ 32 / S < 2 ^ 64 :=
      lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right (2 ^ 32) b11) bq) (by norm_num)
    rw [tn_add (by rw [BitVec.toNat_udiv, s11, s12, h7]; exact hb), BitVec.toNat_udiv, s11, s12, h7, d1]
  · rw [h14]; simp only [Op.run] at s12 ⊢; rw [BitVec.toNat_umod, s12, h7, d2]

theorem post_shape (s : State 64) : (post.run 1 s).v 23 =
    Op.add.run (Op.shl.run (Op.add.run (Op.sub.run (Op.add.run (BitVec.ofNat 64 188) (s.v 9)) (s.v 8)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 23)) (Op.sub.run (Op.add.run (s.v 16) (if Op.lt.run (Op.add.run (Op.mul.run (s.v 16) (s.v 16)) (s.v 16)) (s.v 13) ≠ 0 then BitVec.ofNat 64 1 else Op.lt.run (Op.mul.run (Op.add.run (Op.mul.run (BitVec.ofNat 64 4) (Op.sub.run (Op.add.run (Op.mul.run (s.v 16) (s.v 16)) (s.v 16)) (s.v 13))) (BitVec.ofNat 64 1)) (s.v 7)) (Op.mul.run (BitVec.ofNat 64 4) (s.v 14)))) (BitVec.ofNat 64 8388608)) := rfl

theorem post_right (s : State 64) (q N R S t j : ℕ) (h16 : (s.v 16).toNat = q) (h13 : (s.v 13).toNat = N)
    (h14 : (s.v 14).toNat = R) (h7 : (s.v 7).toNat = S) (h9 : (s.v 9).toNat = t) (h8 : (s.v 8).toNat = j)
    (hq1 : 2 ^ 23 ≤ q) (hq2 : q ≤ 2 ^ 24) (hqN : q * q ≤ N) (hR : R < S) (hS : S < 2 ^ 25) (ht : t ≤ 12) (hj : j ≤ 188) :
    ((post.run 1 s).v 23).toNat =
      F32.enc (q + if (q * q + q < N ∨ (4 * (q * q + q - N) + 1) * S < 4 * R) then 1 else 0) (188 + t - j) := by
  rw [post_shape]
  have l1 : (BitVec.ofNat 64 1).toNat = 1 := tn_lit (by norm_num)
  have l4 : (BitVec.ofNat 64 4).toNat = 4 := tn_lit (by norm_num)
  have l23 : (BitVec.ofNat 64 23).toNat = 23 := tn_lit (by norm_num)
  have l188 : (BitVec.ofNat 64 188).toNat = 188 := tn_lit (by norm_num)
  have l8 : (BitVec.ofNat 64 8388608).toNat = 8388608 := tn_lit (by norm_num)
  have hqq : q * q ≤ 2 ^ 24 * 2 ^ 24 := Nat.mul_le_mul hq2 hq2
  have a16 : (Op.mul.run (s.v 16) (s.v 16)).toNat = q * q := by
    simp only [Op.run]; rw [tn_mul (by rw [h16]; exact lt_of_le_of_lt hqq (by norm_num)), h16]
  have a17 : (Op.add.run (Op.mul.run (s.v 16) (s.v 16)) (s.v 16)).toNat = q * q + q := by
    simp only [Op.run] at a16 ⊢; rw [tn_add (by rw [a16, h16]; norm_num at hqq hq2 ⊢; omega), a16, h16]
  have a18 : (if Op.lt.run (Op.add.run (Op.mul.run (s.v 16) (s.v 16)) (s.v 16)) (s.v 13) ≠ 0 then BitVec.ofNat 64 1 else Op.lt.run (Op.mul.run (Op.add.run (Op.mul.run (BitVec.ofNat 64 4) (Op.sub.run (Op.add.run (Op.mul.run (s.v 16) (s.v 16)) (s.v 16)) (s.v 13))) (BitVec.ofNat 64 1)) (s.v 7)) (Op.mul.run (BitVec.ofNat 64 4) (s.v 14))).toNat = if (q * q + q < N ∨ (4 * (q * q + q - N) + 1) * S < 4 * R) then 1 else 0 := by
    by_cases c1 : q * q + q < N
    · rw [if_pos ((lt_run _ _).2 (by rw [a17, h13]; exact c1)), if_pos (Or.inl c1), l1]
    · rw [if_neg (fun h => c1 (by rw [← a17, ← h13]; exact (lt_run _ _).1 h))]
      have d1 : q * q + q - N ≤ q := by omega
      have b1 : (Op.sub.run (Op.add.run (Op.mul.run (s.v 16) (s.v 16)) (s.v 16)) (s.v 13)).toNat = q * q + q - N := by
        simp only [Op.run] at a17 ⊢; rw [tn_sub (by rw [a17, h13]; omega), a17, h13]
      have b2 : (Op.mul.run (BitVec.ofNat 64 4) (Op.sub.run (Op.add.run (Op.mul.run (s.v 16) (s.v 16)) (s.v 16)) (s.v 13))).toNat = 4 * (q * q + q - N) := by
        simp only [Op.run] at b1 ⊢; rw [tn_mul (by rw [l4, b1]; norm_num at hq2; omega), l4, b1]
      have b3 : (Op.add.run (Op.mul.run (BitVec.ofNat 64 4) (Op.sub.run (Op.add.run (Op.mul.run (s.v 16) (s.v 16)) (s.v 16)) (s.v 13))) (BitVec.ofNat 64 1)).toNat = 4 * (q * q + q - N) + 1 := by
        simp only [Op.run] at b2 ⊢; rw [tn_add (by rw [b2, l1]; norm_num at hq2; omega), b2, l1]
      have hb4 : (4 * (q * q + q - N) + 1) * S < 2 ^ 64 := by
        have e1 : 4 * (q * q + q - N) + 1 ≤ 4 * 2 ^ 24 + 1 := by omega
        exact lt_of_le_of_lt (Nat.mul_le_mul e1 hS.le) (by norm_num)
      have b4 : (Op.mul.run (Op.add.run (Op.mul.run (BitVec.ofNat 64 4) (Op.sub.run (Op.add.run (Op.mul.run (s.v 16) (s.v 16)) (s.v 16)) (s.v 13))) (BitVec.ofNat 64 1)) (s.v 7)).toNat = (4 * (q * q + q - N) + 1) * S := by
        simp only [Op.run] at b3 ⊢; rw [tn_mul (by rw [b3, h7]; exact hb4), b3, h7]
      have b5 : (Op.mul.run (BitVec.ofNat 64 4) (s.v 14)).toNat = 4 * R := by
        simp only [Op.run]; rw [tn_mul (by rw [l4, h14]; omega), l4, h14]
      simp only [Op.run] at b4 b5 ⊢
      simp only [tn_bit, b4, b5]
      by_cases c2 : (4 * (q * q + q - N) + 1) * S < 4 * R
      · simp [c1, c2]
      · simp [c1, c2]
  set u := (if (q * q + q < N ∨ (4 * (q * q + q - N) + 1) * S < 4 * R) then 1 else 0) with hu
  have hu1 : u ≤ 1 := by rw [hu]; split_ifs <;> omega
  have a19 : (Op.add.run (s.v 16) (if Op.lt.run (Op.add.run (Op.mul.run (s.v 16) (s.v 16)) (s.v 16)) (s.v 13) ≠ 0 then BitVec.ofNat 64 1 else Op.lt.run (Op.mul.run (Op.add.run (Op.mul.run (BitVec.ofNat 64 4) (Op.sub.run (Op.add.run (Op.mul.run (s.v 16) (s.v 16)) (s.v 16)) (s.v 13))) (BitVec.ofNat 64 1)) (s.v 7)) (Op.mul.run (BitVec.ofNat 64 4) (s.v 14)))).toNat = q + u := by
    simp only [Op.run] at a18 ⊢; rw [tn_add (by rw [h16, a18]; norm_num at hq2; omega), h16, a18]
  have a22 : (Op.sub.run (Op.add.run (BitVec.ofNat 64 188) (s.v 9)) (s.v 8)).toNat = 188 + t - j := by
    simp only [Op.run]; rw [tn_sub (by rw [tn_add (by rw [l188, h9]; omega), l188, h9, h8]; omega), tn_add (by rw [l188, h9]; omega), l188, h9, h8]
  have a22' : (Op.add.run (Op.sub.run (Op.add.run (BitVec.ofNat 64 188) (s.v 9)) (s.v 8)) (BitVec.ofNat 64 1)).toNat = 188 + t - j + 1 := by
    simp only [Op.run] at a22 ⊢; rw [tn_add (by rw [a22, l1]; omega), a22, l1]
  have a23 : (Op.shl.run (Op.add.run (Op.sub.run (Op.add.run (BitVec.ofNat 64 188) (s.v 9)) (s.v 8)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 23)).toNat = (188 + t - j + 1) * 8388608 := by
    simp only [Op.run] at a22' ⊢; rw [l23, tn_shl (by rw [a22']; norm_num; omega), a22']; norm_num
  have a24 : (Op.sub.run (Op.add.run (s.v 16) (if Op.lt.run (Op.add.run (Op.mul.run (s.v 16) (s.v 16)) (s.v 16)) (s.v 13) ≠ 0 then BitVec.ofNat 64 1 else Op.lt.run (Op.mul.run (Op.add.run (Op.mul.run (BitVec.ofNat 64 4) (Op.sub.run (Op.add.run (Op.mul.run (s.v 16) (s.v 16)) (s.v 16)) (s.v 13))) (BitVec.ofNat 64 1)) (s.v 7)) (Op.mul.run (BitVec.ofNat 64 4) (s.v 14)))) (BitVec.ofNat 64 8388608)).toNat = q + u - 8388608 := by
    simp only [Op.run] at a19 ⊢; rw [tn_sub (by rw [a19, l8]; norm_num at hq1; omega), a19, l8]
  simp only [Op.run] at a23 a24 ⊢
  rw [tn_add (by rw [a23, a24]; norm_num at hq2; omega), a23, a24]; rfl

theorem size_eq (x : BitVec 32) : F32.size x = mN x * 2 ^ kN x := by
  unfold F32.size mN kN; split_ifs with h <;> simp [h]

theorem mN_lt (x : BitVec 32) : mN x < 2 ^ 24 := by
  have : F32.frac x < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
  unfold mN; split_ifs <;> omega

theorem kN_le (x : BitVec 32) : kN x ≤ 254 := by
  have : F32.expo x < 2 ^ 8 := Nat.mod_lt _ (by norm_num); unfold kN; omega

theorem two_pow_split (k : ℕ) : 2 ^ k = 2 ^ (k % 2) * 4 ^ (k / 2) := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega

theorem body_eq (s : State 64) : prog.body.run 1 s =
    post.run 1 ((Stm.loop 21 25 body2).run 1 (mid.run 1 ((Stm.loop 20 12 body1).run 1 (pre1.run 1 s)))) := rfl

/-- what the body leaves: the fields, and for a number above zero the bits of the answer -/
theorem body_vals (x : BitVec 32) (s : State 64) (h0 : s.v 0 = x.setWidth 64) :
    let s' := prog.body.run 1 s
    (s'.v 2).toNat = F32.expo x ∧ (s'.v 3).toNat = F32.frac x ∧ (s'.v 4).toNat = (if F32.neg x then 1 else 0) ∧
      (s'.v 5).toNat = mN x ∧
      (0 < mN x → ∃ S t, F32.size x * 4 ^ t = S * 4 ^ (kN x / 2) ∧ 2 ^ 23 ≤ S ∧ S < 2 ^ 25 ∧ t ≤ 12 ∧
        (s'.v 23).toNat = F32.enc (Nat.sqrt (2 ^ 71 / S) + if (2 * Nat.sqrt (2 ^ 71 / S) + 1) * (2 * Nat.sqrt (2 ^ 71 / S) + 1) * S < 4 * 2 ^ 71 then 1 else 0)
          (188 + t - kN x / 2)) := by
  intro s'
  obtain ⟨e2, e3, e4, e5, e7, e8, e9⟩ := pre1_vals x s h0
  set s1 := pre1.run 1 s with hs1
  set s2 := (Stm.loop 20 12 body1).run 1 s1 with hs2
  set s3 := mid.run 1 s2 with hs3
  set s4 := (Stm.loop 21 25 body2).run 1 s3 with hs4
  have hs' : s' = post.run 1 s4 := body_eq s
  have keep : ∀ j, wr (Stm.loop 20 12 body1) j = false → wr mid j = false → wr (Stm.loop 21 25 body2) j = false →
      wr post j = false → (s'.v j) = s1.v j := by
    intro j a b c d
    rw [hs', run_other _ _ _ d, hs4, run_other _ _ _ c, hs3, run_other _ _ _ b, hs2, run_other _ _ _ a]
  refine ⟨by rw [keep 2 (by decide) (by decide) (by decide) (by decide)]; exact e2,
    by rw [keep 3 (by decide) (by decide) (by decide) (by decide)]; exact e3,
    by rw [keep 4 (by decide) (by decide) (by decide) (by decide)]; exact e4,
    by rw [keep 5 (by decide) (by decide) (by decide) (by decide)]; exact e5, ?_⟩
  intro hm
  have hS0p : 0 < mN x * 2 ^ (kN x % 2) := Nat.mul_pos hm (by positivity)
  have hS0l : mN x * 2 ^ (kN x % 2) < 2 ^ 25 := by
    have := mN_lt x
    rcases Nat.mod_two_eq_zero_or_one (kN x) with h | h <;> rw [h] <;> omega
  obtain ⟨l7, l9, l23, l25⟩ := loop1_right s1 _ e7 e9 hS0p hS0l
  set S := (s2.v 7).toNat with hS
  set tt := (s2.v 9).toNat with htt
  have hSp : 0 < S := by omega
  obtain ⟨m13, m14, m16⟩ := mid_right s2 S rfl l23 l25
  have w3_7 : s3.v 7 = s2.v 7 := run_other _ _ _ (by decide) _
  have w3_8 : s3.v 8 = s2.v 8 := run_other _ _ _ (by decide) _
  have w3_9 : s3.v 9 = s2.v 9 := run_other _ _ _ (by decide) _
  have w2_8 : s2.v 8 = s1.v 8 := run_other _ _ _ (by decide) _
  have hN48 : 2 ^ 71 / S ≤ 2 ^ 48 := Nat.div_le_of_le_mul (by
    calc 2 ^ 71 = 2 ^ 23 * 2 ^ 48 := by norm_num
      _ ≤ S * 2 ^ 48 := Nat.mul_le_mul_right _ l23)
  have hN46 : 2 ^ 46 ≤ 2 ^ 71 / S := (Nat.le_div_iff_mul_le hSp).2 (by
    calc 2 ^ 46 * S ≤ 2 ^ 46 * 2 ^ 25 := Nat.mul_le_mul_left _ l25.le
      _ = 2 ^ 71 := by norm_num)
  have q4 := loop2_right s3 (2 ^ 71 / S) m13 m16 (lt_of_le_of_lt hN48 (by norm_num))
  set q := Nat.sqrt (2 ^ 71 / S) with hq
  have w4 : ∀ j, wr (Stm.loop 21 25 body2) j = false → s4.v j = s3.v j := fun j h => run_other _ _ _ h _
  have hq0 : q * q ≤ 2 ^ 71 / S := Nat.sqrt_le _
  have hq1 : 2 ^ 71 / S < (q + 1) * (q + 1) := Nat.lt_succ_sqrt _
  have hqa : 2 ^ 23 ≤ q := Nat.le_sqrt.2 (le_trans (by norm_num) hN46)
  have hqb : q ≤ 2 ^ 24 := by
    have := Nat.sqrt_le_sqrt hN48
    rwa [show (2 : ℕ) ^ 48 = 2 ^ 24 * 2 ^ 24 by norm_num, Nat.sqrt_eq] at this
  have hj : kN x / 2 ≤ 188 := by have := kN_le x; omega
  have p := post_right s4 q (2 ^ 71 / S) (2 ^ 71 % S) S tt (kN x / 2) q4
    (by rw [w4 13 (by decide)]; exact m13) (by rw [w4 14 (by decide)]; exact m14)
    (by rw [w4 7 (by decide), w3_7])
    (by rw [w4 9 (by decide), w3_9])
    (by rw [w4 8 (by decide), w3_8, w2_8]; exact e8)
    hqa hqb hq0 (Nat.mod_lt _ hSp) l25 l9 hj
  refine ⟨S, tt, ?_, l23, l25, l9, ?_⟩
  · rw [size_eq, two_pow_split (kN x), l7]; ring
  · rw [hs', p]
    have hiff := up_by_rest S q hSp hq0 hq1
    by_cases hc : (2 * q + 1) * (2 * q + 1) * S < 4 * 2 ^ 71
    · rw [if_pos hc, if_pos (hiff.1 hc)]
    · rw [if_neg hc, if_neg (fun h => hc (hiff.2 h))]

theorem eq_run (a : BitVec 64) (n : ℕ) (hn : n < 2 ^ 64) : (Op.eq.run a (BitVec.ofNat 64 n) ≠ 0) ↔ a.toNat = n := by
  simp only [Op.run]; rw [bit_ne, decide_eq_true_iff, ← BitVec.toNat_inj, tn_lit hn]

theorem ne0 (a : BitVec 64) : (a ≠ 0) ↔ a.toNat ≠ 0 := by
  rw [Ne, Ne, ← BitVec.toNat_inj]; simp

theorem answer_gen (p : Prog) (x y : ℕ → BitVec 32) : p.answerW 64 32 x y 1 =
    (p.res.run p.boxes (p.fin.run p.boxes (p.body.run p.boxes ((State.start.setV 0 ((x 0).setWidth 64)).setV 1 ((y 0).setWidth 64))))).setWidth 32 := rfl

theorem answer_eq (x y : ℕ → BitVec 32) : prog.answerW 64 32 x y 1 =
    (res.run 1 (prog.body.run 1 ((State.start.setV 0 ((x 0).setWidth 64)).setV 1 ((y 0).setWidth 64)))).setWidth 32 := by
  rw [answer_gen]
  have hb : prog.boxes = 1 := rfl
  have hr : prog.res = res := rfl
  have hf : prog.fin = .skip := rfl
  have hk : ∀ s : State 64, Stm.run 1 Stm.skip s = s := fun _ => rfl
  rw [hb, hr, hf, hk]

theorem res_eq (s : State 64) : res.run 1 s =
    if Op.eq.run (s.v 2) (BitVec.ofNat 64 255) ≠ 0 then
      (if Op.eq.run (s.v 3) (BitVec.ofNat 64 0) ≠ 0 then (if s.v 4 ≠ 0 then BitVec.ofNat 64 2143289344 else BitVec.ofNat 64 0)
        else BitVec.ofNat 64 2143289344)
    else (if Op.eq.run (s.v 5) (BitVec.ofNat 64 0) ≠ 0 then (if s.v 4 ≠ 0 then BitVec.ofNat 64 4286578688 else BitVec.ofNat 64 2139095040)
      else (if s.v 4 ≠ 0 then BitVec.ofNat 64 2143289344 else s.v 23)) := rfl

theorem sw (n : ℕ) (h : n < 2 ^ 32) : (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, tn_lit (by omega), BitVec.toNat_ofNat]

theorem case_pos (x : BitVec 32) (s' : State 64) (e2 : (s'.v 2).toNat = F32.expo x) (e3 : (s'.v 3).toNat = F32.frac x)
    (e4 : (s'.v 4).toNat = (if F32.neg x then 1 else 0)) (e5 : (s'.v 5).toNat = mN x)
    (hpos : 0 < mN x → ∃ S t, F32.size x * 4 ^ t = S * 4 ^ (kN x / 2) ∧ 2 ^ 23 ≤ S ∧ S < 2 ^ 25 ∧ t ≤ 12 ∧
        (s'.v 23).toNat = F32.enc (Nat.sqrt (2 ^ 71 / S) + if (2 * Nat.sqrt (2 ^ 71 / S) + 1) * (2 * Nat.sqrt (2 ^ 71 / S) + 1) * S < 4 * 2 ^ 71 then 1 else 0)
          (188 + t - kN x / 2))
    (hf : F32.Finite x) (hn : F32.neg x = false) (hp : 0 < F32.size x) :
    NearestR (1 / √(F32.val x)) ((res.run 1 s').setWidth 32) ∧ F32.neg ((res.run 1 s').setWidth 32) = false := by
  have c255 : (Op.eq.run (s'.v 2) (BitVec.ofNat 64 255) ≠ 0) ↔ F32.expo x = 255 := by rw [eq_run _ _ (by norm_num), e2]
  have c3 : (Op.eq.run (s'.v 3) (BitVec.ofNat 64 0) ≠ 0) ↔ F32.frac x = 0 := by rw [eq_run _ _ (by norm_num), e3]
  have c5 : (Op.eq.run (s'.v 5) (BitVec.ofNat 64 0) ≠ 0) ↔ mN x = 0 := by rw [eq_run _ _ (by norm_num), e5]
  have c4 : (s'.v 4 ≠ 0) ↔ F32.neg x = true := by rw [ne0, e4]; split_ifs with h <;> simp [h]
  have hsz : (0 < F32.size x) ↔ 0 < mN x := by
    rw [size_eq]; constructor <;> intro h
    · exact Nat.pos_of_ne_zero (fun e => by simp [e] at h)
    · positivity
  rw [res_eq]
  have hm := hsz.1 hp
  have n255 : ¬ F32.expo x = 255 := by unfold F32.Finite at hf; omega
  rw [if_neg (fun h => n255 (c255.1 h)), if_neg (fun h => (Nat.pos_iff_ne_zero.1 hm) (c5.1 h)),
    if_neg (fun h => by rw [c4.1 h] at hn; exact Bool.noConfusion hn)]
  obtain ⟨S, tt, h1, h2, h3, h4, h5⟩ := hpos hm
  set q := Nat.sqrt (2 ^ 71 / S)
  set up := if (2 * q + 1) * (2 * q + 1) * S < 4 * 2 ^ 71 then 1 else 0 with hup
  have hN46 : 2 ^ 46 ≤ 2 ^ 71 / S := (Nat.le_div_iff_mul_le (by omega)).2 (by
    calc 2 ^ 46 * S ≤ 2 ^ 46 * 2 ^ 25 := Nat.mul_le_mul_left _ h3.le
      _ = 2 ^ 71 := by norm_num)
  have hN48 : 2 ^ 71 / S ≤ 2 ^ 48 := Nat.div_le_of_le_mul (by
    calc 2 ^ 71 = 2 ^ 23 * 2 ^ 48 := by norm_num
      _ ≤ S * 2 ^ 48 := Nat.mul_le_mul_right _ h2)
  have hqa : 2 ^ 23 ≤ q := Nat.le_sqrt.2 (le_trans (by norm_num) hN46)
  have hqb : q ≤ 2 ^ 24 := by
    have := Nat.sqrt_le_sqrt hN48
    rwa [show (2 : ℕ) ^ 48 = 2 ^ 24 * 2 ^ 24 by norm_num, Nat.sqrt_eq] at this
  have hn2 : q + up ≤ 2 ^ 24 := by
    rw [hup]; split_ifs with hc
    · by_contra hh
      have hq24 : 2 ^ 24 ≤ q := by omega
      have : (2 * 2 ^ 24 + 1) * (2 * 2 ^ 24 + 1) * 2 ^ 23 ≤ (2 * q + 1) * (2 * q + 1) * S :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) h2
      have : (4 : ℕ) * 2 ^ 71 < (2 * 2 ^ 24 + 1) * (2 * 2 ^ 24 + 1) * 2 ^ 23 := by norm_num
      omega
    · omega
  have hd : 188 + tt - kN x / 2 ≤ 252 := by omega
  obtain ⟨f1, f2, f3⟩ := F32.enc_ok (q + up) (188 + tt - kN x / 2) (by norm_num at hqa ⊢; omega) (by norm_num at hn2 ⊢; omega) hd
  have hr : (s'.v 23).setWidth 32 = BitVec.ofNat 32 (F32.enc (q + up) (188 + tt - kN x / 2)) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, h5, BitVec.toNat_ofNat]
  rw [hr]
  exact ⟨F32.rsqrt_norm x _ hn S tt (kN x / 2) h1 h2 h3 (by omega) (by have := kN_le x; omega) up hup f1 f3, f2⟩

theorem case_zero (x : BitVec 32) (s' : State 64) (e2 : (s'.v 2).toNat = F32.expo x) (e3 : (s'.v 3).toNat = F32.frac x)
    (e4 : (s'.v 4).toNat = (if F32.neg x then 1 else 0)) (e5 : (s'.v 5).toNat = mN x)
    (hf : F32.Finite x) (hz : F32.size x = 0) : ((res.run 1 s').setWidth 32) = if F32.neg x then 0xff800000#32 else 0x7f800000#32 := by
  have c255 : (Op.eq.run (s'.v 2) (BitVec.ofNat 64 255) ≠ 0) ↔ F32.expo x = 255 := by rw [eq_run _ _ (by norm_num), e2]
  have c3 : (Op.eq.run (s'.v 3) (BitVec.ofNat 64 0) ≠ 0) ↔ F32.frac x = 0 := by rw [eq_run _ _ (by norm_num), e3]
  have c5 : (Op.eq.run (s'.v 5) (BitVec.ofNat 64 0) ≠ 0) ↔ mN x = 0 := by rw [eq_run _ _ (by norm_num), e5]
  have c4 : (s'.v 4 ≠ 0) ↔ F32.neg x = true := by rw [ne0, e4]; split_ifs with h <;> simp [h]
  have hsz : (0 < F32.size x) ↔ 0 < mN x := by
    rw [size_eq]; constructor <;> intro h
    · exact Nat.pos_of_ne_zero (fun e => by simp [e] at h)
    · positivity
  rw [res_eq]
  have hm : mN x = 0 := by
    rcases Nat.eq_zero_or_pos (mN x) with h | h
    · exact h
    · exact absurd (hsz.2 h) (by omega)
  have n255 : ¬ F32.expo x = 255 := by unfold F32.Finite at hf; omega
  rw [if_neg (fun h => n255 (c255.1 h)), if_pos (c5.2 hm)]
  cases hn : F32.neg x
  · rw [if_neg (fun h => by rw [c4.1 h] at hn; exact Bool.noConfusion hn), sw _ (by norm_num)]; rfl
  · rw [if_pos (c4.2 hn), sw _ (by norm_num)]; rfl

theorem case_inf (x : BitVec 32) (s' : State 64) (e2 : (s'.v 2).toNat = F32.expo x) (e3 : (s'.v 3).toNat = F32.frac x)
    (e4 : (s'.v 4).toNat = (if F32.neg x then 1 else 0)) (e5 : (s'.v 5).toNat = mN x)
    (hi : F32.isInf x) (hn : F32.neg x = false) : ((res.run 1 s').setWidth 32) = 0#32 := by
  have c255 : (Op.eq.run (s'.v 2) (BitVec.ofNat 64 255) ≠ 0) ↔ F32.expo x = 255 := by rw [eq_run _ _ (by norm_num), e2]
  have c3 : (Op.eq.run (s'.v 3) (BitVec.ofNat 64 0) ≠ 0) ↔ F32.frac x = 0 := by rw [eq_run _ _ (by norm_num), e3]
  have c5 : (Op.eq.run (s'.v 5) (BitVec.ofNat 64 0) ≠ 0) ↔ mN x = 0 := by rw [eq_run _ _ (by norm_num), e5]
  have c4 : (s'.v 4 ≠ 0) ↔ F32.neg x = true := by rw [ne0, e4]; split_ifs with h <;> simp [h]
  have hsz : (0 < F32.size x) ↔ 0 < mN x := by
    rw [size_eq]; constructor <;> intro h
    · exact Nat.pos_of_ne_zero (fun e => by simp [e] at h)
    · positivity
  rw [res_eq]
  obtain ⟨hi1, hi2⟩ := hi
  rw [if_pos (c255.2 hi1), if_pos (c3.2 hi2), if_neg (fun h => by rw [c4.1 h] at hn; exact Bool.noConfusion hn), sw _ (by norm_num)]

theorem case_nan (x : BitVec 32) (s' : State 64) (e2 : (s'.v 2).toNat = F32.expo x) (e3 : (s'.v 3).toNat = F32.frac x)
    (e4 : (s'.v 4).toNat = (if F32.neg x then 1 else 0)) (e5 : (s'.v 5).toNat = mN x)
    (h : F32.isNaN x ∨ (F32.neg x = true ∧ 0 < F32.size x ∧ ¬ F32.isNaN x)) : ((res.run 1 s').setWidth 32) = 0x7fc00000#32 := by
  have c255 : (Op.eq.run (s'.v 2) (BitVec.ofNat 64 255) ≠ 0) ↔ F32.expo x = 255 := by rw [eq_run _ _ (by norm_num), e2]
  have c3 : (Op.eq.run (s'.v 3) (BitVec.ofNat 64 0) ≠ 0) ↔ F32.frac x = 0 := by rw [eq_run _ _ (by norm_num), e3]
  have c5 : (Op.eq.run (s'.v 5) (BitVec.ofNat 64 0) ≠ 0) ↔ mN x = 0 := by rw [eq_run _ _ (by norm_num), e5]
  have c4 : (s'.v 4 ≠ 0) ↔ F32.neg x = true := by rw [ne0, e4]; split_ifs with h <;> simp [h]
  have hsz : (0 < F32.size x) ↔ 0 < mN x := by
    rw [size_eq]; constructor <;> intro h
    · exact Nat.pos_of_ne_zero (fun e => by simp [e] at h)
    · positivity
  rw [res_eq]
  rcases h with ⟨hi1, hi2⟩ | ⟨hn, hp, hnn⟩
  · rw [if_pos (c255.2 hi1), if_neg (fun h => hi2 (c3.1 h)), sw _ (by norm_num)]
  · by_cases h255 : F32.expo x = 255
    · have hf0 : F32.frac x = 0 := by by_contra h; exact hnn ⟨h255, h⟩
      rw [if_pos (c255.2 h255), if_pos (c3.2 hf0), if_pos (c4.2 hn), sw _ (by norm_num)]
    · rw [if_neg (fun h => h255 (c255.1 h)), if_neg (fun h => (Nat.pos_iff_ne_zero.1 (hsz.1 hp)) (c5.1 h)),
        if_pos (c4.2 hn), sw _ (by norm_num)]

/-- **The printed program is right.** For every fp32 `x`, its answer is `Rsqrt x`. -/
theorem rsqrt_prog_right (x y : ℕ → BitVec 32) : Rsqrt (x 0) (prog.answerW 64 32 x y 1) := by
  rw [answer_eq]
  have h0 : ((State.start.setV 0 ((x 0).setWidth 64)).setV 1 ((y 0).setWidth 64) : State 64).v 0 = (x 0).setWidth 64 := by simp
  obtain ⟨e2, e3, e4, e5, hpos⟩ := body_vals (x 0) _ h0
  exact ⟨case_pos _ _ e2 e3 e4 e5 hpos, case_zero _ _ e2 e3 e4 e5, case_inf _ _ e2 e3 e4 e5, case_nan _ _ e2 e3 e4 e5⟩

end One.G.RS
