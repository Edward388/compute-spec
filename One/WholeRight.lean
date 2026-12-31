import One.Top

/-! # The plan "whole sum" gives the answer of the definition -/

set_option linter.all false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000

namespace One

variable {W : ℕ}

theorem ones_low (hW : 1 ≤ W) (b : Bool) : (ones W b &&& BitVec.ofNat W 1).toNat = b.toNat := by
  rw [show (1:ℕ) = 2 ^ 1 - 1 from rfl, tn_mask]
  cases b
  · simp [ones]
  · have : ones W true = BitVec.allOnes W := by simp [ones, BitVec.ofInt_neg, BitVec.neg_one_eq_allOnes]
    rw [this, BitVec.toNat_allOnes]
    have : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
    have : 0 < 2 ^ (W - 1) := by positivity
    show (2 ^ W - 1) % 2 = 1; omega

theorem or_low {m : ℕ} (h : m < 2 ^ 15) (b : Bool) : m ||| b.toNat * 2 ^ 15 = m + if b then 2 ^ 15 else 0 := by
  have := Nat.two_pow_add_eq_or_of_lt h b.toNat
  rw [Nat.or_comm, mul_comm, ← this]; cases b <;> simp; omega

/-- the last part of the program, in numbers -/
theorem round_run (hW : 32 ≤ W) (N P : ℕ) (s : State W) {V l g at_ st p up : ℕ} {b n i j : Bool}
    (h24 : (s.v 24).toNat = V) (h25 : (s.v 25).toNat = l) (h26 : (s.v 26).toNat = g) (h21 : (s.v 21).toNat = at_) (h20 : (s.v 20).toNat = st)
    (h15 : s.v 15 = ones W b) (h10 : (s.v 10).toNat = n.toNat) (h11 : (s.v 11).toNat = i.toNat) (h12 : (s.v 12).toNat = j.toNat)
    (bl : l ≤ 2 ^ 12) (bg : g ≤ 2 ^ 12) (ba : at_ ≤ 2 ^ 12) (bP : P ≤ 2 ^ 12) (hV : V < 2 ^ (l + 1))
    (hp : p = if l + 1 < g + 8 then g else l - 7) (p1 : 1 ≤ p) (p2 : P ≤ p + at_)
    (hup : up = if V / 2 ^ (p - 1) % 2 = 1 ∧ (V / 2 ^ p % 2 = 1 ∨ V % 2 ^ (p - 1) ≠ 0 ∨ st ≠ 0) then 1 else 0) :
    (Whole.r.run N ((Whole.round P).run N s)).toNat =
      if n || i && j then 32704 else if i then 32640 else if j then 65408 else min ((p + at_ - P) * 128 + V / 2 ^ p + up) 32640 + if b then 2 ^ 15 else 0 := by
  have hM : 2 ^ 32 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  have lit : ∀ n, n < 2 ^ 32 → (BitVec.ofNat W n).toNat = n := fun n h => tn_lit n (by omega)
  have pb : p ≤ 2 ^ 12 := by split at hp <;> omega
  have p3 : l + 1 ≤ p + 8 := by split at hp <;> omega
  have qb : V / 2 ^ p < 2 ^ 8 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact lt_of_lt_of_le hV (Nat.pow_le_pow_right (by norm_num) (by omega))
  have ub : up ≤ 1 := by split at hup <;> omega
  unfold Whole.round; simp only [run_seq]
  obtain ⟨s1, r1, v1, o1, w1⟩ := run_set N 27 (.sel ((Whole.lg +' 1) <' (Whole.g +' 8)) Whole.g (Whole.lg -' 7)) s
  have v1' : (s1.v 27).toNat = p := by
    have a1 : (s.v 25 + BitVec.ofNat W 1).toNat = l + 1 := by rw [BitVec.toNat_add, h25, lit 1 (by norm_num)]; exact Nat.mod_eq_of_lt (by omega)
    have a2 : (s.v 26 + BitVec.ofNat W 8).toNat = g + 8 := by rw [BitVec.toNat_add, h26, lit 8 (by norm_num)]; exact Nat.mod_eq_of_lt (by omega)
    have c0 : (((Whole.lg +' 1) <' (Whole.g +' 8) : Exp).run N s).toNat = (decide (l + 1 < g + 8)).toNat := by
      show (bit W (decide ((s.v 25 + BitVec.ofNat W 1).toNat < (s.v 26 + BitVec.ofNat W 8).toNat))).toNat = _
      rw [tn_bit (by omega), a1, a2]
    rw [v1, sel_num c0 (show (Exp.run N s Whole.g).toNat = g from h26) rfl, hp]
    by_cases h : l + 1 < g + 8
    · simp [h]
    · rw [if_neg (by simp [h]), if_neg h]
      show (s.v 25 - BitVec.ofNat W 7).toNat = _
      rw [tn_sub (by rw [h25, lit 7 (by norm_num)]; omega), h25, lit 7 (by norm_num)]
  rw [r1]
  obtain ⟨s2, r2, v2, o2, w2⟩ := run_set N 28 (Whole.v >>' Whole.p) s1
  have v2' : (s2.v 28).toNat = V / 2 ^ p := by
    rw [v2]; simp only [Exp.run, Op.run, tn_shr]; rw [v1', o1 24 (by decide), h24]
  rw [r2]
  obtain ⟨s3, r3, v3, o3, w3⟩ := run_set N 29 (((Whole.v >>' (Whole.p -' 1)) &' 1) &' ((Whole.q &' 1) |' ((0 : Exp) <' ((Whole.v &' (((1 : Exp) <<' (Whole.p -' 1)) -' 1)) |' Whole.st)))) s2
  have v3' : (s3.v 29).toNat = up := by
    have c27 : (s2.v 27 - BitVec.ofNat W 1).toNat = p - 1 := by rw [tn_sub (by rw [o2 27 (by decide), v1', lit 1 (by norm_num)]; omega), o2 27 (by decide), v1', lit 1 (by norm_num)]
    have m1 : ∀ x : BitVec W, (x &&& BitVec.ofNat W 1).toNat = x.toNat % 2 := fun x => tn_mask x 1
    have cL : (((0 : Exp) <' ((Whole.v &' (((1 : Exp) <<' (Whole.p -' 1)) -' 1)) |' Whole.st)).run N s2).toNat = (decide (0 < V % 2 ^ (p - 1) ||| st)).toNat := by
      show (bit W (decide ((BitVec.ofNat W 0).toNat < ((s2.v 24 &&& ((BitVec.ofNat W 1 <<< (s2.v 27 - BitVec.ofNat W 1).toNat) - BitVec.ofNat W 1)) ||| s2.v 20).toNat))).toNat = _
      rw [tn_bit (by omega), c27, BitVec.toNat_or]
      have a1 : (s2.v 24 &&& ((BitVec.ofNat W 1 <<< (p - 1)) - BitVec.ofNat W 1)).toNat = V % 2 ^ (p - 1) := by
        rw [show (BitVec.ofNat W 1 <<< (p - 1)) - BitVec.ofNat W 1 = BitVec.ofNat W (2 ^ (p - 1) - 1) from run_mask (by omega) _, tn_mask, o2 24 (by decide), o1 24 (by decide), h24]
      rw [a1, o2 20 (by decide), o1 20 (by decide), h20, lit 0 (by norm_num)]
    rw [v3]
    show (((s2.v 24 >>> (s2.v 27 - BitVec.ofNat W 1).toNat) &&& BitVec.ofNat W 1) &&& ((s2.v 28 &&& BitVec.ofNat W 1) ||| Exp.run N s2 ((0 : Exp) <' ((Whole.v &' (((1 : Exp) <<' (Whole.p -' 1)) -' 1)) |' Whole.st)))).toNat = _
    rw [BitVec.toNat_and, m1, tn_shr, c27, BitVec.toNat_or, m1, v2', cL, o2 24 (by decide), o1 24 (by decide), h24, hup]
    have e1 : (0 < V % 2 ^ (p - 1) ||| st) ↔ (V % 2 ^ (p - 1) ≠ 0 ∨ st ≠ 0) := by
      rw [Nat.pos_iff_ne_zero, ne_eq, Nat.or_eq_zero_iff]; tauto
    have e0 : decide (0 < V % 2 ^ (p - 1) ||| st) = decide (V % 2 ^ (p - 1) ≠ 0 ∨ st ≠ 0) := decide_eq_decide.2 e1
    rw [e0]
    have e2 := Nat.mod_two_eq_zero_or_one (V / 2 ^ (p - 1)); have e3 := Nat.mod_two_eq_zero_or_one (V / 2 ^ p)
    by_cases e4 : V % 2 ^ (p - 1) ≠ 0 ∨ st ≠ 0 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3 <;> simp [e2, e3, e4]
  rw [r3]
  obtain ⟨s4, r4, v4, o4, w4⟩ := run_set N 30 (((((Whole.p +' Whole.at') -' (P : Exp)) <<' 7) +' Whole.q) +' Whole.u) s3
  set M := (p + at_ - P) * 128 + V / 2 ^ p + up with hMdef
  have v4' : (s4.v 30).toNat = M := by
    have c1 : (s3.v 27 + s3.v 21).toNat = p + at_ := by
      rw [BitVec.toNat_add, o3 27 (by decide), o2 27 (by decide), v1', o3 21 (by decide), o2 21 (by decide), o1 21 (by decide), h21]; exact Nat.mod_eq_of_lt (by omega)
    have c2 : (s3.v 27 + s3.v 21 - BitVec.ofNat W P).toNat = p + at_ - P := by rw [tn_sub (by rw [c1, lit P (by omega)]; exact p2), c1, lit P (by omega)]
    rw [v4]; simp only [Exp.run, Op.run, run_num]
    rw [BitVec.toNat_add, BitVec.toNat_add, tn_shl, c2, lit 7 (by norm_num), o3 28 (by decide), v2', v3']
    rw [Nat.mod_eq_of_lt (show (p + at_ - P) * 2 ^ 7 < 2 ^ W by omega), Nat.mod_eq_of_lt (show (p + at_ - P) * 2 ^ 7 + V / 2 ^ p < 2 ^ W by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [r4]
  obtain ⟨s5, r5, v5, o5, w5⟩ := run_set N 30 ((.sel (Whole.r <' 32640) Whole.r 32640) |' ((Whole.ng &' 1) <<' 15)) s4
  have v5' : (s5.v 30).toNat = min M 32640 + if b then 2 ^ 15 else 0 := by
    have c0 : ((Whole.r <' 32640 : Exp).run N s4).toNat = (decide (M < 32640)).toNat := by
      show (bit W (decide ((s4.v 30).toNat < (BitVec.ofNat W 32640).toNat))).toNat = _
      rw [tn_bit (by omega), v4', lit 32640 (by norm_num)]
    rw [v5]; show (Exp.run N s4 (.sel (Whole.r <' 32640) Whole.r 32640) ||| ((s4.v 15 &&& BitVec.ofNat W 1) <<< (BitVec.ofNat W 15).toNat)).toNat = _
    rw [BitVec.toNat_or, sel_num c0 (show (Exp.run N s4 Whole.r).toNat = M from v4') (show (Exp.run N s4 32640).toNat = 32640 from lit 32640 (by norm_num)), tn_shl, o4 15 (by decide), o3 15 (by decide), o2 15 (by decide), o1 15 (by decide), h15, ones_low (by omega), lit 15 (by norm_num)]
    rw [Nat.mod_eq_of_lt (show b.toNat * 2 ^ 15 < 2 ^ W by cases b <;> simp <;> omega)]
    have : (if (decide (M < 32640)).toNat ≠ 0 then M else 32640) = min M 32640 := by
      by_cases h : M < 32640
      · simp [h, min_eq_left h.le]
      · simp [h, min_eq_right (not_lt.1 h)]
    rw [this]; exact or_low (by omega) b
  rw [r5]
  obtain ⟨s6, r6, v6, o6, w6⟩ := run_set N 30 (.sel (Whole.nan |' (Whole.pinf &' Whole.ninf)) 32704 (.sel Whole.pinf 32640 (.sel Whole.ninf 65408 Whole.r))) s5
  rw [r6]; show (s6.v 30).toNat = _
  have f : ∀ k, k < 15 → s5.v k = s.v k := fun k hk => by rw [o5 k (by omega), o4 k (by omega), o3 k (by omega), o2 k (by omega), o1 k (by omega)]
  have c0 : ((Whole.nan |' (Whole.pinf &' Whole.ninf) : Exp).run N s5).toNat = n.toNat ||| (i.toNat &&& j.toNat) := by
    show (s5.v 10 ||| (s5.v 11 &&& s5.v 12)).toNat = _
    rw [BitVec.toNat_or, BitVec.toNat_and, f 10 (by decide), f 11 (by decide), f 12 (by decide), h10, h11, h12]
  have c1 : (Exp.run N s5 Whole.pinf).toNat = i.toNat := by show (s5.v 11).toNat = _; rw [f 11 (by decide), h11]
  have c2 : (Exp.run N s5 Whole.ninf).toNat = j.toNat := by show (s5.v 12).toNat = _; rw [f 12 (by decide), h12]
  have c3 : (Exp.run N s5 Whole.r).toNat = min M 32640 + if b then 2 ^ 15 else 0 := v5'
  have n1 : (Exp.run N s5 32704).toNat = 32704 := lit 32704 (by norm_num)
  have n2 : (Exp.run N s5 32640).toNat = 32640 := lit 32640 (by norm_num)
  have n3 : (Exp.run N s5 65408).toNat = 65408 := lit 65408 (by norm_num)
  rw [v6, sel_num c0 n1 (sel_num c1 n2 (sel_num c2 n3 c3))]
  cases n <;> cases i <;> cases j <;> simp

/-- the end of the program: the rounded sum, or the special answers -/
def ending (T : ℤ) (n p m : Bool) (r : BitVec 16) : Prop :=
  if n || p && m then r = 0x7fc0#16 else if p then r = 0x7f80#16 else if m then r = 0xff80#16 else Rounded T r

theorem ending_of (hW : 32 ≤ W) {T : ℤ} {n p m : Bool} {x : BitVec W} {M : ℕ} (hr : Rounded T (pack (decide (T < 0)) (min M 32640)))
    (h : x.toNat = if n || p && m then 32704 else if p then 32640 else if m then 65408 else min M 32640 + if decide (T < 0) then 2 ^ 15 else 0) :
    ending T n p m (x.setWidth 16) := by
  have e : x.setWidth 16 = BitVec.ofNat 16 x.toNat := by apply BitVec.eq_of_toNat_eq; simp
  rw [e, h]; unfold ending
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · exact hr

theorem fin_one {z : Sizes} (ok : Ok z) (h1 : z.N = 1) (hw : z.W ≤ 1024) {K : ℕ} (hK : (K : ℤ) * 2 ^ 522 < 2 ^ (z.W - 1)) {s : State z.W} {T : ℤ} (hT : |T| ≤ K * 2 ^ 522)
    {n p m : Bool} {g : ℕ → ℤ} (h : Holds z s K T n p m g) : ending T n p m ((Whole.r.run z.N ((Whole.fin z).run z.N s)).setWidth 16) := by
  have hW := ok.word
  have hM : 2 ^ 32 ≤ 2 ^ z.W := Nat.pow_le_pow_right (by norm_num) ok.word
  have lit : ∀ n, n < 2 ^ 32 → (BitVec.ofNat z.W n).toNat = n := fun n h => tn_lit n (by omega)
  have hT' := lt_of_le_of_lt hT hK
  have hT2 := abs_lt.1 hT'
  have b0 : s.w 0 = BitVec.ofInt z.W T := by
    rw [h.boxes 0 (by omega), ← h.sum, h1]; simp
  have hp : (2:ℤ) ^ z.W = 2 ^ (z.W - 1) + 2 ^ (z.W - 1) := by rw [← two_mul, ← pow_succ']; congr 1; omega
  have hbox : ∀ s' : State z.W, s'.w = s.w → (Exp.box 0).run z.N s' = BitVec.ofInt z.W T := by
    intro s' hs
    show (if (BitVec.ofNat z.W 0).toNat < z.N then s'.w (BitVec.ofNat z.W 0).toNat else 0) = _
    rw [lit 0 (by norm_num), if_pos (by omega), hs, b0]
  unfold Whole.fin; rw [if_pos h1]; simp only [run_seq]; unfold Whole.topOne; simp only [run_seq]
  obtain ⟨s1, r1, v1, o1, w1⟩ := run_set z.N 15 ((0 : Exp) -' (.box 0 >>' ((z.W - 1 : ℕ) : Exp))) s
  have v1' : s1.v 15 = ones z.W (decide (T < 0)) := by
    rw [v1]; show BitVec.ofNat z.W 0 - (Exp.box 0).run z.N s >>> (BitVec.ofNat z.W (z.W - 1)).toNat = _
    rw [hbox s rfl, lit _ (by omega)]
    have e : (BitVec.ofInt z.W T) >>> (z.W - 1) = BitVec.ofInt z.W (if T < 0 then 1 else 0) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      zify
      by_cases h0 : T < 0
      · have h2 : (1:ℤ) < 2 ^ z.W := by
          have h3 : ((2 ^ 32 : ℕ) : ℤ) ≤ ((2 ^ z.W : ℕ) : ℤ) := by exact_mod_cast hM
          push_cast at h3; linarith
        rw [if_pos h0, tn_ofInt (t := 1) (by norm_num) h2]
        have e2 : BitVec.ofInt z.W T = BitVec.ofInt z.W (T + 2 ^ z.W) := by
          have e4 : BitVec.ofInt z.W (2 ^ z.W) = 0#z.W := by
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]; push_cast; simp
          rw [BitVec.ofInt_add, e4]; simp
        rw [e2, tn_ofInt (by linarith) (by linarith)]
        rw [hp]
        have e3 : (T + (2 ^ (z.W - 1) + 2 ^ (z.W - 1))) = (T + 2 ^ (z.W - 1)) + 1 * 2 ^ (z.W - 1) := by ring
        push_cast
        rw [e3, Int.add_mul_ediv_right _ _ (by positivity), Int.ediv_eq_zero_of_lt (by linarith) (by linarith)]; norm_num
      · rw [if_neg h0, tn_ofInt (t := 0) (by norm_num) (by positivity), tn_ofInt (t := T) (by omega) (by linarith)]
        exact Int.ediv_eq_zero_of_lt (by omega) hT2.2
    rw [e]
    have e0 : BitVec.ofNat z.W 0 = BitVec.ofInt z.W 0 := by simp
    rw [e0, ← ofInt_sub']; unfold ones; congr 1; by_cases h0 : T < 0 <;> simp [h0]
  rw [r1]
  obtain ⟨s2, r2, v2, o2, w2⟩ := run_set z.N 24 ((.box 0 ^' Whole.ng) -' Whole.ng) s1
  have v2' : (s2.v 24).toNat = T.natAbs := by
    rw [v2]; show (((Exp.box 0).run z.N s1 ^^^ s1.v 15) - s1.v 15).toNat = _
    rw [hbox s1 w1, v1', flip_sign]; zify
    rw [tn_ofInt]
    · by_cases h0 : T < 0
      · simp [h0, abs_of_neg h0]
      · simp [h0, abs_of_nonneg (not_lt.1 h0)]
    · by_cases h0 : T < 0 <;> simp [h0] <;> omega
    · by_cases h0 : T < 0 <;> simp [h0] <;> linarith
  rw [r2]
  obtain ⟨s3, r3, v3, o3, w3⟩ := run_set z.N 26 133 s2
  have v3' : (s3.v 26).toNat = 133 := by rw [v3]; exact lit 133 (by norm_num)
  rw [r3]
  have o : ∀ j, j ≠ 15 → j ≠ 24 → j ≠ 26 → s3.v j = s.v j := fun j a1 a2 a3 => by rw [o3 j a3, o2 j a2, o1 j a1]
  have hV : T.natAbs < 2 ^ (0 + 2 ^ 10) := by
    have : T.natAbs < 2 ^ (z.W - 1) := by zify; exact hT'
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨s4, l, r4, w4, o4, l1, l2, l3, l4⟩ := highest_run hW z.N T.natAbs 10 s3 0 (by norm_num) (by rw [o3 24 (by decide), v2'])
    (by rw [o 25 (by decide) (by decide) (by decide), h.later 25 (by decide)]; rfl) (by norm_num) (Or.inl rfl) hV
  rw [r4]
  have hs : Seen T.natAbs 0 T.natAbs 0 0 := ⟨⟨0, by simp⟩, Or.inl rfl⟩
  obtain ⟨p1, p2, hr⟩ := cut_right hs l2 l3 rfl rfl
  refine ending_of hW (hr T rfl) ?_
  refine round_run hW z.N 133 s4 (by rw [o4 24 (by decide), o3 24 (by decide), v2']) l1 (by rw [o4 26 (by decide), v3'])
    (at_ := 0) (by rw [o4 21 (by decide), o 21 (by decide) (by decide) (by decide), h.later 21 (by decide)]; rfl)
    (st := 0) (by rw [o4 20 (by decide), o 20 (by decide) (by decide) (by decide), h.later 20 (by decide)]; rfl)
    (by rw [o4 15 (by decide), o3 15 (by decide), o2 15 (by decide), v1'])
    (by rw [o4 10 (by decide), o 10 (by decide) (by decide) (by decide), h.fn]) (by rw [o4 11 (by decide), o 11 (by decide) (by decide) (by decide), h.fp]) (by rw [o4 12 (by decide), o 12 (by decide) (by decide) (by decide), h.fm])
    (by omega) (by norm_num) (by norm_num) (by norm_num) l3 rfl p1 p2 rfl

theorem fin_many {z : Sizes} {G : ℤ} (ok : OkMany z G) (h1 : z.N ≠ 1) (hB32 : z.B ≤ 32) {K : ℕ} (hG : (K : ℤ) * (z.J * 2 ^ (min z.B z.W)) ≤ G) (hK : (K : ℤ) * 2 ^ 522 < 2 ^ (z.B * z.N)) (hN : z.B * z.N ≤ 1000)
    {s : State z.W} {T : ℤ} (hT : |T| ≤ K * 2 ^ 522) {n p m : Bool} {g : ℕ → ℤ} (h : Holds z s K T n p m g) :
    ending T n p m ((Whole.r.run z.N ((Whole.fin z).run z.N s)).setWidth 16) := by
  have hW := ok.ok.word
  have hB := ok.ok.box; have h2B := ok.two
  have hM : 2 ^ 32 ≤ 2 ^ z.W := Nat.pow_le_pow_right (by norm_num) hW
  have lit : ∀ n, n < 2 ^ 32 → (BitVec.ofNat z.W n).toNat = n := fun n h => tn_lit n (by omega)
  have zero : BitVec.ofNat z.W 0 = BitVec.ofInt z.W 0 := by simp
  have hg : ∀ i, |g i| ≤ G := fun i => (h.small i).trans hG
  have hT2 := abs_lt.1 (lt_of_le_of_lt hT hK)
  unfold Whole.fin; rw [if_neg h1]; simp only [run_seq]; unfold Whole.topMany; simp only [run_seq]
  obtain ⟨s1, r1, v1, o1, w1⟩ := run_set z.N 14 0 s
  rw [r1]
  obtain ⟨s2, r2, v2, o2, w2⟩ := run_set z.N 15 0 s1
  rw [r2]
  obtain ⟨s3, D, c, r3, w3, o3, k3, b3⟩ := walk_sign ok hg s2 (by rw [w2, w1]; exact h.boxes) (by rw [v2]; exact zero) (by rw [o2 14 (by decide), v1]; exact zero) z.N le_rfl
  have hc : c = if decide (T < 0) then -1 else 0 := by
    have e := k3.sum; simp only [Bool.false_eq_true, if_false] at e; rw [h.sum] at e
    have hl : (D : ℤ) < 2 ^ (z.B * z.N) := by exact_mod_cast k3.low
    have h0 : (0:ℤ) ≤ D := by positivity
    generalize (2:ℤ) ^ (z.B * z.N) = Q at *
    by_cases hneg : T < 0
    · simp only [hneg, decide_true, if_true]
      have a1 : c < 0 := by by_contra hc; have := mul_nonneg (not_lt.1 hc) (by linarith : (0:ℤ) ≤ Q); linarith
      have a2 : -2 < c := by by_contra hc; nlinarith
      omega
    · simp only [hneg, decide_false, Bool.false_eq_true, if_false]
      have a1 : -1 < c := by by_contra hc; nlinarith
      have a2 : c < 1 := by by_contra hc; nlinarith
      omega
  have r3' : (Stm.loop 13 z.N (Whole.digit z)).run z.N s2 = s3 := r3
  rw [r3']
  obtain ⟨s4, r4, v4, o4, w4⟩ := run_set z.N 15 Whole.c s3
  have v4' : s4.v 15 = ones z.W (decide (T < 0)) := by rw [v4]; show s3.v 14 = _; rw [k3.carry, hc]; rfl
  rw [r4]
  obtain ⟨s5, r5, v5, o5, w5⟩ := run_set z.N 14 0 s4
  rw [r5]
  have old : ∀ j, j ≠ 13 → j ≠ 14 → j ≠ 15 → j ≠ 16 → j ≠ 17 → s5.v j = s.v j := fun j a1 a2 a3 a4 a5 => by
    rw [o5 j a2, o4 j a3, o3 j a1 a2 a4 a5, o2 j a3, o1 j a2]
  obtain ⟨s6, D', c', r6, w6, o6, k6, b6, q6⟩ := walk_keep ok hg (decide (T < 0)) s5 (by rw [w5, w4, w3, w2, w1]; exact h.boxes) (by rw [o5 15 (by decide), v4']) (by rw [v5]; exact zero)
    (fun j a1 a2 => by rw [old j (by omega) (by omega) (by omega) (by omega) (by omega), h.later j (by omega)]; rfl) z.N le_rfl
  have r6' : (Stm.loop 13 z.N (Whole.digit z ;; Whole.keep)).run z.N s5 = s6 := r6
  rw [r6']
  have hD : D' = T.natAbs := by
    have e := k6.sum
    have e1 : ∑ j ∈ Finset.range z.N, (if decide (T < 0) then -g j else g j) * 2 ^ (z.B * j) = |T| := by
      by_cases hneg : T < 0
      · simp only [hneg, decide_true, if_true, neg_mul, Finset.sum_neg_distrib, h.sum, abs_of_neg hneg]
      · simp only [hneg, decide_false, Bool.false_eq_true, if_false, h.sum, abs_of_nonneg (not_lt.1 hneg)]
    rw [e1] at e
    have hl : (D' : ℤ) < 2 ^ (z.B * z.N) := by exact_mod_cast k6.low
    have h0 : (0:ℤ) ≤ D' := by positivity
    have h3 : |T| < 2 ^ (z.B * z.N) := lt_of_le_of_lt hT hK
    have h4 := abs_nonneg T
    have hc' : c' = 0 := by
      generalize (2:ℤ) ^ (z.B * z.N) = Q at *
      have a1 : -1 < c' := by by_contra hc; nlinarith
      have a2 : c' < 1 := by by_contra hc; nlinarith
      omega
    rw [hc', zero_mul, add_zero] at e; zify; exact e.symm
  rw [hD] at q6
  have sn := seen_of_keep hB.1 q6
  have hat : (s6.v 21).toNat ≤ z.N := q6.hat
  have hhi := q6.hhi; have hlo := q6.hlo
  generalize eh : (s6.v 18).toNat = hi at *; generalize el : (s6.v 19).toNat = lo at *; generalize es : (s6.v 20).toNat = st at *; generalize ea : (s6.v 21).toNat = at_ at *
  have hVb : hi * 2 ^ z.B + lo < 2 ^ (2 * z.B) := by
    calc hi * 2 ^ z.B + lo < (hi + 1) * 2 ^ z.B := by rw [add_mul]; omega
      _ ≤ 2 ^ z.B * 2 ^ z.B := Nat.mul_le_mul_right _ hhi
      _ = _ := by rw [← pow_add]; congr 1; ring
  obtain ⟨s7, r7, v7, o7, w7⟩ := run_set z.N 24 ((Whole.hi <<' (z.B : Exp)) |' Whole.lo) s6
  have v7' : (s7.v 24).toNat = hi * 2 ^ z.B + lo := by
    rw [v7]; simp only [Exp.run, Op.run, BitVec.toNat_or]
    rw [tn_shl, lit z.B (by omega), eh, el, Nat.mod_eq_of_lt (lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by norm_num) h2B)), mul_comm, ← Nat.two_pow_add_eq_or_of_lt hlo]
  rw [r7]
  obtain ⟨s8, r8, v8, o8, w8⟩ := run_set z.N 21 (Whole.at' *' (z.B : Exp)) s7
  have hatB : at_ * z.B ≤ 1000 := by calc at_ * z.B ≤ z.N * z.B := Nat.mul_le_mul_right _ hat
                                         _ = z.B * z.N := mul_comm _ _
                                         _ ≤ _ := hN
  have v8' : (s8.v 21).toNat = at_ * z.B := by
    rw [v8]; simp only [Exp.run, Op.run, BitVec.toNat_mul]; rw [o7 21 (by decide), ea, lit z.B (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  rw [r8]
  obtain ⟨s9, r9, v9, o9, w9⟩ := run_set z.N 26 (.sel (Whole.at' <' ((133 + z.B : ℕ) : Exp)) (((133 + z.B : ℕ) : Exp) -' Whole.at') 0) s8
  have v9' : (s9.v 26).toNat = 133 + z.B - at_ * z.B := by
    have c0 : ((Whole.at' <' ((133 + z.B : ℕ) : Exp) : Exp).run z.N s8).toNat = (decide (at_ * z.B < 133 + z.B)).toNat := by
      show (bit z.W (decide ((s8.v 21).toNat < (BitVec.ofNat z.W (133 + z.B)).toNat))).toNat = _
      rw [tn_bit (by omega), v8', lit (133 + z.B) (by omega)]
    rw [v9, sel_num c0 rfl (show (Exp.run z.N s8 0).toNat = 0 from lit 0 (by norm_num))]
    by_cases hc : at_ * z.B < 133 + z.B
    · rw [if_pos (by simp [hc])]
      show (BitVec.ofNat z.W (133 + z.B) - s8.v 21).toNat = _
      rw [tn_sub (by rw [v8', lit (133 + z.B) (by omega)]; omega), v8', lit (133 + z.B) (by omega)]
    · rw [if_neg (by simp [hc])]; omega
  rw [r9]
  have o' : ∀ j, j ≠ 21 → j ≠ 24 → j ≠ 26 → s9.v j = s6.v j := fun j a1 a2 a3 => by rw [o9 j a3, o8 j a1, o7 j a2]
  obtain ⟨sa, l, ra, wa, oa, l1, l2, l3, l4⟩ := highest_run hW z.N (hi * 2 ^ z.B + lo) 6 s9 0 (by norm_num) (by rw [o9 24 (by decide), o8 24 (by decide), v7'])
    (by rw [o' 25 (by decide) (by decide) (by decide), o6 25 (by decide), old 25 (by decide) (by decide) (by decide) (by decide) (by decide), h.later 25 (by decide)]; rfl) (by norm_num) (Or.inl rfl)
    (lt_of_lt_of_le hVb (Nat.pow_le_pow_right (by norm_num) (by omega)))
  rw [ra]
  obtain ⟨p1, p2, hr⟩ := cut_right sn l2 l3 rfl rfl
  have fl : ∀ j, j < 13 → sa.v j = s.v j := fun j hj => by
    rw [oa j (by omega), o' j (by omega) (by omega) (by omega), o6 j (by omega), old j (by omega) (by omega) (by omega) (by omega) (by omega)]
  refine ending_of hW (hr T rfl) ?_
  exact round_run hW z.N (133 + z.B) sa (by rw [oa 24 (by decide), o9 24 (by decide), o8 24 (by decide), v7']) l1 (by rw [oa 26 (by decide), v9'])
    (by rw [oa 21 (by decide), o9 21 (by decide), v8']) (by rw [oa 20 (by decide), o' 20 (by decide) (by decide) (by decide), es])
    (by rw [oa 15 (by decide), o' 15 (by decide) (by decide) (by decide), o6 15 (by decide), o5 15 (by decide), v4'])
    (by rw [fl 10 (by decide), h.fn]) (by rw [fl 11 (by decide), h.fp]) (by rw [fl 12 (by decide), h.fm])
    (by omega) (by omega) (by omega) (by omega) l3 rfl p1 p2 rfl

/-! ## The special answers are those of the definition -/

theorem specB_iff (a b : BitVec 16) : specB a b = true ↔ special a b := by
  have := expo_lt a; have := expo_lt b
  unfold specB special Finite; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega

theorem nanB_iff (a b : BitVec 16) : nanB a b = true ↔ prodNaN a b := by
  have h1 := expo_lt a; have h2 := expo_lt b
  have h3 : frac a < 128 := Nat.mod_lt _ (by norm_num)
  have h4 : frac b < 128 := Nat.mod_lt _ (by norm_num)
  have s0 : ∀ c, size c = 0 ↔ mant c = 0 := by
    intro c; rw [size_eq, Nat.mul_eq_zero]
    constructor
    · intro h; exact h.resolve_right (by positivity)
    · intro h; exact Or.inl h
  unfold nanB prodNaN specB isNaN isInf; rw [s0, s0]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  unfold mant; split <;> split <;> omega

theorem sgn_iff (a b : BitVec 16) : sgn a b = true ↔ neg a ≠ neg b := by unfold sgn; simp

theorem answer_of_ending (x y : ℕ → BitVec 16) (K : ℕ) (r : BitVec 16)
    (h : ending (sumTo x y K) (seen nanB x y K) (seen (fun a b => specB a b && !sgn a b) x y K) (seen (fun a b => specB a b && sgn a b) x y K) r) :
    Answer (fun k : Fin K => x k) (fun k : Fin K => y k) r := by
  have en : seen nanB x y K = true ↔ ∃ k : Fin K, prodNaN (x k) (y k) := by
    rw [seen_iff]; constructor
    · rintro ⟨k, h1, h2⟩; exact ⟨⟨k, h1⟩, (nanB_iff _ _).1 h2⟩
    · rintro ⟨k, h2⟩; exact ⟨k, k.2, (nanB_iff _ _).2 h2⟩
  have ep : seen (fun a b => specB a b && !sgn a b) x y K = true ↔ ∃ k : Fin K, special (x k) (y k) ∧ neg (x k) = neg (y k) := by
    rw [seen_iff]
    have q : ∀ a b, (specB a b && !sgn a b) = true ↔ special a b ∧ neg a = neg b := fun a b => by
      rw [Bool.and_eq_true, specB_iff, Bool.not_eq_true', ← Bool.not_eq_true, sgn_iff, not_ne_iff]
    constructor
    · rintro ⟨k, h1, h2⟩; exact ⟨⟨k, h1⟩, (q _ _).1 h2⟩
    · rintro ⟨k, h2⟩; exact ⟨k, k.2, (q _ _).2 h2⟩
  have em : seen (fun a b => specB a b && sgn a b) x y K = true ↔ ∃ k : Fin K, special (x k) (y k) ∧ neg (x k) ≠ neg (y k) := by
    rw [seen_iff]
    have q : ∀ a b, (specB a b && sgn a b) = true ↔ special a b ∧ neg a ≠ neg b := fun a b => by rw [Bool.and_eq_true, specB_iff, sgn_iff]
    constructor
    · rintro ⟨k, h1, h2⟩; exact ⟨⟨k, h1⟩, (q _ _).1 h2⟩
    · rintro ⟨k, h2⟩; exact ⟨k, k.2, (q _ _).2 h2⟩
  unfold ending at h
  generalize seen nanB x y K = n at *; generalize seen (fun a b => specB a b && !sgn a b) x y K = p at *; generalize seen (fun a b => specB a b && sgn a b) x y K = m at *
  refine ⟨fun hs => ?_, fun hn => ?_, fun nn ex all => ?_, fun nn ex all => ?_⟩
  · have n0 : n = false := by
      rw [← Bool.not_eq_true, en]; rintro ⟨k, hk⟩
      exact hs k ((specB_iff _ _).1 (by have := (nanB_iff _ _).2 hk; unfold nanB at this; exact (Bool.and_eq_true _ _ ▸ this).1))
    have p0 : p = false := by rw [← Bool.not_eq_true, ep]; rintro ⟨k, hk, _⟩; exact hs k hk
    have m0 : m = false := by rw [← Bool.not_eq_true, em]; rintro ⟨k, hk, _⟩; exact hs k hk
    rw [n0, p0, m0] at h; simp only [Bool.or_false, Bool.and_false, Bool.false_eq_true, if_false] at h
    have e : total (fun k : Fin K => x k) (fun k : Fin K => y k) = sumTo x y K := by
      unfold total sumTo; rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold prodZ; rw [if_neg (by rw [specB_iff]; exact hs k)]
    rw [e]; exact h
  · have : (n || p && m) = true := by
      rw [Bool.or_eq_true, Bool.and_eq_true, en, ep, em]; exact hn
    rw [if_pos this] at h; exact h
  · have n0 : n = false := by rw [← Bool.not_eq_true, en]; rintro ⟨k, hk⟩; exact nn k hk
    have m0 : m = false := by rw [← Bool.not_eq_true, em]; rintro ⟨k, hk, hc⟩; exact hc (all k hk)
    have p1 : p = true := by rw [ep]; obtain ⟨k, hk⟩ := ex; exact ⟨k, hk, all k hk⟩
    rw [n0, p1, m0] at h; simpa using h
  · have n0 : n = false := by rw [← Bool.not_eq_true, en]; rintro ⟨k, hk⟩; exact nn k hk
    have p0 : p = false := by rw [← Bool.not_eq_true, ep]; rintro ⟨k, hk, hc⟩; exact all k hk hc
    have m1 : m = true := by rw [em]; obtain ⟨k, hk⟩ := ex; exact ⟨k, hk, all k hk⟩
    rw [n0, p0, m1] at h; simpa using h

/-! ## The three sizes -/

/-- **C, CUDA, HIP**: 18 boxes of 32 bits in words of 64 bits. -/
theorem wholeSum_onC (x y : ℕ → BitVec 16) (K : ℕ) (hK : K ≤ 2 ^ 20) :
    Answer (fun k : Fin K => x k) (fun k : Fin K => y k) ((wholeSum onC).answer 64 x y K) := by
  have ok : OkMany onC (2 ^ 53) := ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide, by norm_num, by norm_num [onC]⟩
  obtain ⟨g, h⟩ := steps_hold ok.ok x y K
  have hK' : (K : ℤ) ≤ 2 ^ 20 := by exact_mod_cast hK
  exact answer_of_ending x y K _ (fin_many ok (by decide) (by decide)
    (by have : ((onC.J : ℤ) * 2 ^ (min onC.B onC.W)) = 2 ^ 33 := by norm_num [onC, Sizes.B]
        rw [this]; linarith)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hK' (by positivity)) (by rw [← pow_add]; exact pow_lt_pow_right₀ (by norm_num) (by decide)))
    (by decide) (sumTo_le x y K) h)

/-- **Whole numbers of 32 bits (TPU)**: 68 boxes of 8 bits. -/
theorem wholeSum_onTPU (x y : ℕ → BitVec 16) (K : ℕ) (hK : K ≤ 2 ^ 20) :
    Answer (fun k : Fin K => x k) (fun k : Fin K => y k) ((wholeSum onTPU).answer 32 x y K) := by
  have ok : OkMany onTPU (3 * 2 ^ 28) := ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide, by norm_num, by norm_num [onTPU]⟩
  obtain ⟨g, h⟩ := steps_hold ok.ok x y K
  have hK' : (K : ℤ) ≤ 2 ^ 20 := by exact_mod_cast hK
  exact answer_of_ending x y K _ (fin_many ok (by decide) (by decide)
    (by have : ((onTPU.J : ℤ) * 2 ^ (min onTPU.B onTPU.W)) = 3 * 2 ^ 8 := by norm_num [onTPU, Sizes.B]
        rw [this]; linarith)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hK' (by positivity)) (by rw [← pow_add]; exact pow_lt_pow_right₀ (by norm_num) (by decide)))
    (by decide) (sumTo_le x y K) h)

/-- **Circuit**: one register of 544 bits. -/
theorem wholeSum_onCircuit (x y : ℕ → BitVec 16) (K : ℕ) (hK : K ≤ 2 ^ 20) :
    Answer (fun k : Fin K => x k) (fun k : Fin K => y k) ((wholeSum onCircuit).answer 544 x y K) := by
  have ok : Ok onCircuit := ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨g, h⟩ := steps_hold ok x y K
  have hK' : (K : ℤ) ≤ 2 ^ 20 := by exact_mod_cast hK
  exact answer_of_ending x y K _ (fin_one ok rfl (by decide)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hK' (by positivity)) (by rw [← pow_add]; exact pow_lt_pow_right₀ (by norm_num) (by decide)))
    (sumTo_le x y K) h)

/-- **All three give the same bits**, for every input. -/
theorem same_bits (x y : ℕ → BitVec 16) (K : ℕ) (hK : K ≤ 2 ^ 20) :
    (wholeSum onC).answer 64 x y K = (wholeSum onTPU).answer 32 x y K ∧ (wholeSum onC).answer 64 x y K = (wholeSum onCircuit).answer 544 x y K :=
  have u := answer_exists_unique (fun k : Fin K => x k) (fun k : Fin K => y k)
  ⟨u.unique (wholeSum_onC x y K hK) (wholeSum_onTPU x y K hK), u.unique (wholeSum_onC x y K hK) (wholeSum_onCircuit x y K hK)⟩

end One
