import One.Pieces
import One.Cut

/-! # After the last product: sign, digits, highest bit, rounding -/

set_option linter.all false
set_option exponentiation.threshold 1000
set_option maxRecDepth 8000

namespace One

variable {W : ℕ}

/-- a choice, in numbers -/
theorem sel_num {N : ℕ} {s : State W} {c a b : Exp} {C A B : ℕ} (hc : (c.run N s).toNat = C) (ha : (a.run N s).toNat = A) (hb : (b.run N s).toNat = B) :
    ((Exp.sel c a b).run N s).toNat = if C ≠ 0 then A else B := by
  subst hc ha hb; exact tn_ite _ _ _

theorem run_var (N : ℕ) (s : State W) (i : ℕ) : (Exp.var i).run N s = s.v i := rfl

/-- the digit of ± box i plus the carry -/
theorem digit_run {z : Sizes} (hw : z.B + 1 ≤ z.W) (h32 : 32 ≤ z.W) (s : State z.W) (i : ℕ) (g c : ℤ) (b : Bool)
    (hi : (s.v 13).toNat = i) (hN : i < z.N) (hb : s.w i = BitVec.ofInt z.W g) (hs : s.v 15 = ones z.W b) (hc : s.v 14 = BitVec.ofInt z.W c)
    (hlt : |(if b then -g else g) + c| < 2 ^ (z.W - 1)) :
    ∃ s', (Whole.digit z).run z.N s = s' ∧ s'.w = s.w ∧ (∀ j, j ≠ 14 → j ≠ 16 → j ≠ 17 → s'.v j = s.v j) ∧
      ((s'.v 17).toNat : ℤ) = ((if b then -g else g) + c) % 2 ^ z.B ∧ s'.v 14 = BitVec.ofInt z.W (((if b then -g else g) + c) / 2 ^ z.B) := by
  have hB32 : z.B < 2 ^ z.W := lt_trans (by omega) (Nat.lt_two_pow_self (n := z.W))
  unfold Whole.digit; simp only [run_seq]
  obtain ⟨s1, r1, v1, o1, w1⟩ := run_set z.N 16 (((.box Whole.i ^' Whole.ng) -' Whole.ng) +' Whole.c) s
  have v1' : s1.v 16 = BitVec.ofInt z.W ((if b then -g else g) + c) := by
    rw [v1]
    show (((if (s.v 13).toNat < z.N then s.w (s.v 13).toNat else 0) ^^^ s.v 15) - s.v 15) + s.v 14 = _
    rw [hi, if_pos hN, hb, hs, flip_sign, hc, ← BitVec.ofInt_add]
  rw [r1]
  generalize (if b then -g else g) + c = t at *
  obtain ⟨s2, r2, v2, o2, w2⟩ := run_set z.N 17 (Whole.t &' ((2 ^ z.B - 1 : ℕ) : Exp)) s1
  have v2' : ((s2.v 17).toNat : ℤ) = t % 2 ^ z.B := by
    rw [v2]; show ((s1.v 16 &&& BitVec.ofNat z.W (2 ^ z.B - 1)).toNat : ℤ) = _
    rw [v1', smask t (by omega)]
  rw [r2]
  obtain ⟨s3, r3, v3, o3, w3⟩ := run_set z.N 14 (((Whole.t +' ((2 ^ (z.W - 1) : ℕ) : Exp)) >>' (z.B : Exp)) -' ((2 ^ (z.W - 1 - z.B) : ℕ) : Exp)) s2
  have v3' : s3.v 14 = BitVec.ofInt z.W (t / 2 ^ z.B) := by
    rw [v3]; show ((s2.v 16 + BitVec.ofNat z.W (2 ^ (z.W - 1))) >>> (BitVec.ofNat z.W z.B).toNat) - BitVec.ofNat z.W (2 ^ (z.W - 1 - z.B)) = _
    have := abs_lt.1 hlt
    rw [tn_lit _ hB32, o2 16 (by decide), v1', sshift hw (by linarith) this.2]
  exact ⟨s3, r3, by rw [w3, w2, w1], fun j a1 a2 a3 => by rw [o3 j a1, o2 j a3, o1 j a2], by rw [o3 17 (by decide), v2'], v3'⟩

/-- where the walk stands after `i` boxes: digits so far, value D, carry c -/
structure Walk (z : Sizes) (g : ℕ → ℤ) (b : Bool) (s : State z.W) (i D : ℕ) (c : ℤ) : Prop where
  sum : ∑ j ∈ Finset.range i, (if b then -g j else g j) * 2 ^ (z.B * j) = D + c * 2 ^ (z.B * i)
  low : D < 2 ^ (z.B * i)
  carry : s.v 14 = BitVec.ofInt z.W c

/-- what the sizes must satisfy when there are several boxes; `G` bounds a box -/
structure OkMany (z : Sizes) (G : ℤ) : Prop where
  ok : Ok z
  two : 2 * z.B ≤ z.W
  pos : 0 ≤ G
  carry : 2 * G + 1 < 2 ^ (z.W - 1)

theorem walk_step {z : Sizes} {G : ℤ} (ok : OkMany z G) {g : ℕ → ℤ} (hg : ∀ i, |g i| ≤ G) {b : Bool} {s : State z.W} {i D : ℕ} {c : ℤ}
    (h : Walk z g b s i D c) (hcG : |c| ≤ G + 1) (hN : i < z.N) (hw : ∀ i, i < z.N → s.w i = BitVec.ofInt z.W (g i)) (hb : s.v 15 = ones z.W b) :
    ∃ s' d, (Whole.digit z).run z.N (s.setV 13 (BitVec.ofNat z.W i)) = s' ∧ s'.w = s.w ∧ (∀ j, j ≠ 13 → j ≠ 14 → j ≠ 16 → j ≠ 17 → s'.v j = s.v j) ∧
      (s'.v 13).toNat = i ∧ (s'.v 17).toNat = d ∧ d < 2 ^ z.B ∧
      ∃ c', Walk z g b s' (i + 1) (D + d * 2 ^ (z.B * i)) c' ∧ |c'| ≤ G + 1 := by
  have h32 := ok.ok.word; have hB := ok.ok.box; have hF := ok.ok.few; have h2 := ok.two; have hG := ok.pos
  have hM : 2 ^ 32 ≤ 2 ^ z.W := Nat.pow_le_pow_right (by norm_num) h32
  have t1 : |(if b then -g i else g i) + c| ≤ 2 * G + 1 := by
    have a1 := hg i
    have a2 : |if b then -g i else g i| = |g i| := by cases b <;> simp
    refine (abs_add_le _ _).trans ?_; rw [a2]; linarith
  have t2 : ((s.setV 13 (BitVec.ofNat z.W i)).v 13).toNat = i := by rw [setV_same, tn_lit _ (by omega)]
  obtain ⟨s', r, w, o, d1, c1⟩ := digit_run (by omega) h32 (s.setV 13 (BitVec.ofNat z.W i)) i (g i) c b t2 hN (hw i hN)
    (by rw [setV_ne _ _ (by decide), hb]) (by rw [setV_ne _ _ (by decide), h.carry]) (lt_of_le_of_lt t1 ok.carry)
  generalize ht : (if b then -g i else g i) + c = t at *
  have dlt : (s'.v 17).toNat < 2 ^ z.B := by zify; rw [d1]; exact Int.emod_lt_of_pos _ (by positivity)
  refine ⟨s', (s'.v 17).toNat, r, w, fun j a1 a2 a3 a4 => by rw [o j a2 a3 a4, setV_ne _ _ a1], by rw [o 13 (by decide) (by decide) (by decide), t2], rfl, dlt, t / 2 ^ z.B, ⟨?_, ?_, c1⟩, ?_⟩
  · rw [Finset.sum_range_succ, h.sum]; push_cast; rw [d1]
    have e1 := Int.emod_add_mul_ediv t (2 ^ z.B)
    have e2 : (2:ℤ) ^ (z.B * (i + 1)) = 2 ^ z.B * 2 ^ (z.B * i) := by rw [← pow_add]; congr 1; ring
    rw [e2]; linear_combination (2:ℤ) ^ (z.B * i) * ht - (2:ℤ) ^ (z.B * i) * e1
  · rw [show z.B * (i + 1) = z.B * i + z.B by ring, pow_add]
    have := h.low
    calc D + (s'.v 17).toNat * 2 ^ (z.B * i) < ((s'.v 17).toNat + 1) * 2 ^ (z.B * i) := by rw [add_mul]; omega
      _ ≤ 2 ^ z.B * 2 ^ (z.B * i) := Nat.mul_le_mul_right _ dlt
      _ = _ := mul_comm _ _
  · have k1 := abs_le.1 t1
    have k2 : (2:ℤ) ≤ 2 ^ z.B := by calc (2:ℤ) = 2 ^ 1 := by norm_num
                                     _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [abs_le]; constructor
    · apply Int.le_ediv_of_mul_le (by positivity); nlinarith
    · have : t / 2 ^ z.B < G + 2 := by apply Int.ediv_lt_of_lt_mul (by positivity); nlinarith
      omega

/-- first walk: only the sign -/
theorem walk_sign {z : Sizes} {G : ℤ} (ok : OkMany z G) {g : ℕ → ℤ} (hg : ∀ i, |g i| ≤ G) (s : State z.W)
    (hw : ∀ i, i < z.N → s.w i = BitVec.ofInt z.W (g i)) (h15 : s.v 15 = ones z.W false) (h14 : s.v 14 = BitVec.ofInt z.W 0) :
    ∀ n, n ≤ z.N → ∃ (s' : State z.W) (D : ℕ) (c : ℤ), times n (fun k r => (Whole.digit z).run z.N (r.setV 13 (BitVec.ofNat z.W k))) s = s' ∧ s'.w = s.w ∧
      (∀ j, j ≠ 13 → j ≠ 14 → j ≠ 16 → j ≠ 17 → s'.v j = s.v j) ∧ Walk z g false s' n D c ∧ |c| ≤ G + 1 := by
  intro n
  induction n with
  | zero => intro _; exact ⟨s, 0, 0, rfl, rfl, fun _ _ _ _ _ => rfl, ⟨by simp, by simp, h14⟩, by simpa using by linarith [ok.pos]⟩
  | succ n ih =>
    intro hn
    obtain ⟨s1, D, c, r1, w1, o1, k1, b1⟩ := ih (by omega)
    obtain ⟨s2, d, r2, w2, o2, -, -, -, c', k2, b2⟩ := walk_step ok hg k1 b1 (show n < z.N by omega) (by rw [w1]; exact hw) (by rw [o1 15 (by decide) (by decide) (by decide) (by decide), h15])
    exact ⟨s2, _, c', by rw [times_succ, r1, r2], by rw [w2, w1], fun j a1 a2 a3 a4 => by rw [o2 j a1 a2 a3 a4, o1 j a1 a2 a3 a4], k2, b2⟩

theorem keep_run (hW : 1 ≤ W) (N : ℕ) (s : State W) :
    ∃ s', Whole.keep.run N s = s' ∧ s'.w = s.w ∧ (∀ j, j < 18 ∨ 23 < j → s'.v j = s.v j) ∧
      (s'.v 18).toNat = (if (s.v 17).toNat ≠ 0 then (s.v 17).toNat else (s.v 18).toNat) ∧
      (s'.v 19).toNat = (if (s.v 17).toNat ≠ 0 then (s.v 22).toNat else (s.v 19).toNat) ∧
      (s'.v 20).toNat = (if (s.v 17).toNat ≠ 0 then (s.v 23).toNat else (s.v 20).toNat) ∧
      (s'.v 21).toNat = (if (s.v 17).toNat ≠ 0 then (s.v 13).toNat else (s.v 21).toNat) ∧
      (s'.v 22).toNat = (s.v 17).toNat ∧ (s'.v 23).toNat = (s.v 23).toNat ||| (s.v 22).toNat := by
  unfold Whole.keep; simp only [run_seq]
  obtain ⟨s1, r1, v1, o1, w1⟩ := run_set N 18 (.sel Whole.d Whole.d Whole.hi) s
  rw [r1]
  obtain ⟨s2, r2, v2, o2, w2⟩ := run_set N 19 (.sel Whole.d Whole.pr Whole.lo) s1
  rw [r2]
  obtain ⟨s3, r3, v3, o3, w3⟩ := run_set N 20 (.sel Whole.d Whole.bl Whole.st) s2
  rw [r3]
  obtain ⟨s4, r4, v4, o4, w4⟩ := run_set N 21 (.sel Whole.d Whole.i Whole.at') s3
  rw [r4]
  obtain ⟨s5, r5, v5, o5, w5⟩ := run_set N 23 (Whole.bl |' Whole.pr) s4
  rw [r5]
  obtain ⟨s6, r6, v6, o6, w6⟩ := run_set N 22 Whole.d s5
  refine ⟨s6, r6, by rw [w6, w5, w4, w3, w2, w1], fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [o6 j (by omega), o5 j (by omega), o4 j (by omega), o3 j (by omega), o2 j (by omega), o1 j (by omega)]
  · rw [o6 18 (by decide), o5 18 (by decide), o4 18 (by decide), o3 18 (by decide), o2 18 (by decide), v1]
    exact sel_num rfl rfl rfl
  · rw [o6 19 (by decide), o5 19 (by decide), o4 19 (by decide), o3 19 (by decide), v2]
    have q : ∀ j, j ≠ 18 → (Exp.var j).run N s1 = s.v j := o1
    exact sel_num (congrArg _ (q 17 (by decide))) (congrArg _ (q 22 (by decide))) (congrArg _ (q 19 (by decide)))
  · rw [o6 20 (by decide), o5 20 (by decide), o4 20 (by decide), v3]
    have q : ∀ j, j ≠ 18 → j ≠ 19 → (Exp.var j).run N s2 = s.v j := fun j a b => (o2 j b).trans (o1 j a)
    exact sel_num (congrArg _ (q 17 (by decide) (by decide))) (congrArg _ (q 23 (by decide) (by decide))) (congrArg _ (q 20 (by decide) (by decide)))
  · rw [o6 21 (by decide), o5 21 (by decide), v4]
    have q : ∀ j, j ≠ 18 → j ≠ 19 → j ≠ 20 → (Exp.var j).run N s3 = s.v j := fun j a b c => (o3 j c).trans ((o2 j b).trans (o1 j a))
    exact sel_num (congrArg _ (q 17 (by decide) (by decide) (by decide))) (congrArg _ (q 13 (by decide) (by decide) (by decide))) (congrArg _ (q 21 (by decide) (by decide) (by decide)))
  · rw [v6]; simp only [Exp.run]; rw [o5 17 (by decide), o4 17 (by decide), o3 17 (by decide), o2 17 (by decide), o1 17 (by decide)]
  · rw [o6 23 (by decide), v5]; simp only [Exp.run, Op.run, BitVec.toNat_or]
    rw [o4 23 (by decide), o3 23 (by decide), o2 23 (by decide), o1 23 (by decide), o4 22 (by decide), o3 22 (by decide), o2 22 (by decide), o1 22 (by decide)]

/-- second walk: the digits of the size, and the two highest -/
theorem walk_keep {z : Sizes} {G : ℤ} (ok : OkMany z G) {g : ℕ → ℤ} (hg : ∀ i, |g i| ≤ G) (b : Bool) (s : State z.W)
    (hw : ∀ i, i < z.N → s.w i = BitVec.ofInt z.W (g i)) (h15 : s.v 15 = ones z.W b) (h14 : s.v 14 = BitVec.ofInt z.W 0) (h0 : ∀ j, 17 < j → j < 24 → (s.v j).toNat = 0) :
    ∀ n, n ≤ z.N → ∃ (s' : State z.W) (D : ℕ) (c : ℤ), times n (fun k r => (Stm.seq (Whole.digit z) Whole.keep).run z.N (r.setV 13 (BitVec.ofNat z.W k))) s = s' ∧ s'.w = s.w ∧
      (∀ j, j < 13 ∨ j = 15 ∨ 23 < j → s'.v j = s.v j) ∧ Walk z g b s' n D c ∧ |c| ≤ G + 1 ∧
      Keep z.B n D (s'.v 18).toNat (s'.v 19).toNat (s'.v 20).toNat (s'.v 21).toNat (s'.v 22).toNat (s'.v 23).toNat := by
  have hW := ok.ok.word
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨s, 0, 0, rfl, rfl, fun _ _ => rfl, ⟨by simp, by simp, h14⟩, by simpa using by linarith [ok.pos], ?_⟩
    rw [h0 18 (by decide) (by decide), h0 19 (by decide) (by decide), h0 20 (by decide) (by decide), h0 21 (by decide) (by decide), h0 22 (by decide) (by decide), h0 23 (by decide) (by decide)]
    exact keep_start _
  | succ n ih =>
    intro hn
    obtain ⟨s1, D, c, r1, w1, o1, k1, b1, q1⟩ := ih (by omega)
    obtain ⟨s2, d, r2, w2, o2, i2, d2, d3, c', k2, b2⟩ := walk_step ok hg k1 b1 (show n < z.N by omega) (by rw [w1]; exact hw) (by rw [o1 15 (by decide), h15])
    obtain ⟨s3, r3, w3, o3, e18, e19, e20, e21, e22, e23⟩ := keep_run (show 1 ≤ z.W by omega) z.N s2
    refine ⟨s3, D + d * 2 ^ (z.B * n), c', by rw [times_succ, r1, run_seq, r2, r3], by rw [w3, w2, w1], fun j a => ?_, ⟨k2.sum, k2.low, by rw [o3 14 (by decide), k2.carry]⟩, b2, ?_⟩
    · rw [o3 j (by omega), o2 j (by omega) (by omega) (by omega) (by omega), o1 j a]
    · have f : ∀ j, 17 < j → s2.v j = s1.v j := fun j hj => o2 j (by omega) (by omega) (by omega) (by omega)
      rw [e18, e19, e20, e21, e22, e23, d2, i2, f 18 (by decide), f 19 (by decide), f 20 (by decide), f 21 (by decide), f 22 (by decide), f 23 (by decide)]
      exact keep_step q1 d3

/-- place of the highest bit -/
theorem highest_run (hW : 32 ≤ W) (N V : ℕ) : ∀ (j : ℕ) (s : State W) (l : ℕ), j ≤ 12 → (s.v 24).toNat = V → (s.v 25).toNat = l → l + 2 ^ j ≤ 2 ^ 20 →
    (l = 0 ∨ 2 ^ l ≤ V) → V < 2 ^ (l + 2 ^ j) →
    ∃ s' l', (Whole.highest j).run N s = s' ∧ s'.w = s.w ∧ (∀ i, i ≠ 25 → s'.v i = s.v i) ∧ (s'.v 25).toNat = l' ∧ (l' = 0 ∨ 2 ^ l' ≤ V) ∧ V < 2 ^ (l' + 1) ∧ l' < l + 2 ^ j := by
  have hM : 2 ^ 32 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  intro j
  induction j with
  | zero => intro s l _ hV hl _ h1 h2; exact ⟨s, l, rfl, rfl, fun _ _ => rfl, hl, h1, by simpa using h2, by simp⟩
  | succ j ih =>
    intro s l hj hV hl hb h1 h2
    have hp : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
    have hpos : 0 < 2 ^ j := by positivity
    show ∃ s' l', (Whole.highest j).run N ((Stm.set 25 _).run N s) = s' ∧ _
    obtain ⟨s1, r1, v1, o1, w1⟩ := run_set N 25 (.sel (Whole.v >>' (Whole.lg +' ((2 ^ j : ℕ) : Exp))) (Whole.lg +' ((2 ^ j : ℕ) : Exp)) Whole.lg) s
    have a1 : (s.v 25 + BitVec.ofNat W (2 ^ j)).toNat = l + 2 ^ j := by
      rw [BitVec.toNat_add, hl, tn_lit _ (by omega)]; exact Nat.mod_eq_of_lt (by omega)
    have v1' : (s1.v 25).toNat = if V / 2 ^ (l + 2 ^ j) ≠ 0 then l + 2 ^ j else l := by
      rw [v1]; refine sel_num ?_ a1 hl
      show (s.v 24 >>> (s.v 25 + BitVec.ofNat W (2 ^ j)).toNat).toNat = _
      rw [tn_shr, a1, hV]
    rw [r1]
    have key : (if V / 2 ^ (l + 2 ^ j) ≠ 0 then l + 2 ^ j else l) + 2 ^ j ≤ 2 ^ 20 ∧
        ((if V / 2 ^ (l + 2 ^ j) ≠ 0 then l + 2 ^ j else l) = 0 ∨ 2 ^ (if V / 2 ^ (l + 2 ^ j) ≠ 0 then l + 2 ^ j else l) ≤ V) ∧
        V < 2 ^ ((if V / 2 ^ (l + 2 ^ j) ≠ 0 then l + 2 ^ j else l) + 2 ^ j) ∧ (if V / 2 ^ (l + 2 ^ j) ≠ 0 then l + 2 ^ j else l) + 2 ^ j ≤ l + 2 ^ (j + 1) := by
      by_cases hc : V / 2 ^ (l + 2 ^ j) = 0
      · rw [if_neg (by simpa using hc)]
        exact ⟨by omega, h1, (Nat.div_eq_zero_iff_lt (by positivity)).1 hc, by omega⟩
      · rw [if_pos hc]
        refine ⟨by omega, Or.inr ?_, ?_, by omega⟩
        · by_contra h; exact hc (Nat.div_eq_of_lt (not_le.1 h))
        · rw [add_assoc, ← hp]; exact h2
    obtain ⟨s2, l', r2, w2, o2, q1, q2, q3, q4⟩ := ih s1 _ (by omega) (by rw [o1 24 (by decide), hV]) v1' key.1 key.2.1 key.2.2.1
    exact ⟨s2, l', r2, by rw [w2, w1], fun i hi => by rw [o2 i hi, o1 i hi], q1, q2, q3, lt_of_lt_of_le q4 key.2.2.2⟩

end One
