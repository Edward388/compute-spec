import One.Pieces
import One.G.Step32

/-! # One fp32 product in its boxes; the sum after K products (as `One.Pieces`) -/

set_option linter.all false
set_option exponentiation.threshold 1000
set_option maxRecDepth 8000

namespace One.F32
open One

/-- what the sizes must satisfy for fp32 products: a product (below 2^48) fits into a word, and moved up by less than B into J boxes -/
structure Ok32 (z : Sizes) : Prop where
  ok : Ok z
  bw : z.B ≤ z.W
  prod : 48 ≤ z.W
  whole : 48 + z.B ≤ z.J * z.B

theorem pieces_run {z : Sizes} (ok : Ok32 z) (s : State z.W) (e m0 m : ℕ) (b : Bool) (g : ℕ → ℤ) (hm : m = m0 * 2 ^ (e % z.B))
    (h6 : (s.v 6).toNat = e) (h7 : (s.v 7).toNat = b.toNat) (h9 : (s.v 9).toNat = m0) (he : e ≤ 508)
    (hg : ∀ i, i < z.N → s.w i = BitVec.ofInt z.W (g i)) :
    ∀ j, j ≤ z.J → ∃ (s' : State z.W) (g' : ℕ → ℤ), (W32.pieces z j).run z.N s = s' ∧ s'.v = s.v ∧
      (∀ i, i < z.N → s'.w i = BitVec.ofInt z.W (g' i)) ∧ (∀ i, |g' i - g i| ≤ j * 2 ^ z.B) ∧
      ∑ i ∈ Finset.range z.N, g' i * 2 ^ (z.B * i) = ∑ i ∈ Finset.range z.N, g i * 2 ^ (z.B * i) +
        (if b then -1 else 1) * ((m % 2 ^ (j * z.B) * 2 ^ (z.B * (e / z.B)) : ℕ) : ℤ) := by
  have hM : 2 ^ 32 ≤ 2 ^ z.W := Nat.pow_le_pow_right (by norm_num) ok.ok.word
  have lit : ∀ n, n < 2 ^ 32 → (BitVec.ofNat z.W n).toNat = n := fun n h => tn_lit n (by omega)
  have hB := ok.ok.box; have hF := ok.ok.few
  have hBW := ok.bw
  have hβ : z.β < 2 ^ 32 := by
    have : z.β < 2 ^ z.β := Nat.lt_two_pow_self
    have : z.B = 2 ^ z.β := rfl
    omega
  have hBpos : 0 < z.B := by omega
  intro j
  induction j with
  | zero => intro _; exact ⟨s, g, rfl, rfl, hg, by simp, by simp [Nat.mod_one]⟩
  | succ j ih =>
    intro hj
    obtain ⟨s1, g1, r1, v1, w1, b1, t1⟩ := ih (by omega)
    have hdiv : e / z.B ≤ 508 / z.B := Nat.div_le_div_right he
    have hroom := ok.ok.room
    set t := e / z.B + j with ht
    have htN : t < z.N := by omega
    set p := m / 2 ^ (j * z.B) % 2 ^ z.B with hp
    have hjB : j * z.B < 2 ^ 32 := by
      have := Nat.mul_le_mul (show j ≤ 4 by omega) hB.2; omega
    have ha : ((Whole.e >>' (z.β : Exp)) +' (j : Exp) : Exp).run z.N s1 = BitVec.ofNat z.W t := by
      apply BitVec.eq_of_toNat_eq
      simp only [Exp.run, Op.run, BitVec.toNat_add, tn_shr, v1, h6]
      rw [lit z.β hβ, lit j (by omega), lit t (by omega), show e / 2 ^ z.β = e / z.B from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    have hr : ((Whole.e &' ((z.B - 1 : ℕ) : Exp) : Exp).run z.N s1).toNat = e % z.B := by
      show (s1.v 6 &&& BitVec.ofNat z.W (2 ^ z.β - 1)).toNat = _
      rw [tn_mask, v1, h6]; rfl
    have hrB : e % z.B < z.B := Nat.mod_lt _ hBpos
    have hp1 : p < 2 ^ z.B := Nat.mod_lt _ (by positivity)
    have hP : (W32.part z j).run z.N s1 = BitVec.ofInt z.W (p : ℤ) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.ofInt_natCast, tn_lit _ (lt_of_lt_of_le hp1 (Nat.pow_le_pow_right (by norm_num) hBW))]
      unfold W32.part
      by_cases hj0 : j = 0
      · subst hj0; rw [if_pos rfl]
        show ((s1.v 9 <<< (Exp.run z.N s1 _).toNat) &&& BitVec.ofNat z.W (2 ^ z.B - 1)).toNat = _
        rw [tn_mask, tn_shl, hr, v1, h9, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hBW), hp, hm]; simp
      · rw [if_neg hj0]
        have hle : e % z.B ≤ j * z.B := le_trans hrB.le (Nat.le_mul_of_pos_left _ (by omega))
        have hsub : ((((j * z.B : ℕ) : Exp) -' (Whole.e &' ((z.B - 1 : ℕ) : Exp))) : Exp).run z.N s1 = BitVec.ofNat z.W (j * z.B - e % z.B) := by
          apply BitVec.eq_of_toNat_eq
          show (BitVec.ofNat z.W (j * z.B) - Exp.run z.N s1 _).toNat = _
          rw [tn_sub (by rw [hr, lit _ hjB]; exact hle), hr, lit _ hjB, lit _ (by omega)]
        show ((s1.v 9 >>> (Exp.run z.N s1 _).toNat) &&& BitVec.ofNat z.W (2 ^ z.B - 1)).toNat = _
        rw [tn_mask, tn_shr, hsub, lit _ (by omega), v1, h9, hp, hm]
        congr 1
        rw [show 2 ^ (j * z.B) = 2 ^ (j * z.B - e % z.B) * 2 ^ (e % z.B) by rw [← pow_add]; congr 1; omega]
        exact (Nat.mul_div_mul_right _ _ (by positivity)).symm
    have hbx : (Exp.box ((Whole.e >>' (z.β : Exp)) +' (j : Exp))).run z.N s1 = BitVec.ofInt z.W (g1 t) := by
      show (if (Exp.run z.N s1 _).toNat < z.N then s1.w (Exp.run z.N s1 _).toNat else 0) = _
      rw [ha, lit t (by omega), if_pos htN, w1 t htN]
    refine ⟨s1.setW t (BitVec.ofInt z.W (g1 t + (if b then -1 else 1) * p)), fun i => if i = t then g1 i + (if b then -1 else 1) * p else g1 i, ?_, v1, ?_, ?_, ?_⟩
    · show (W32.piece z j).run z.N ((W32.pieces z j).run z.N s) = _
      rw [r1]
      show (if (Exp.run z.N s1 _).toNat < z.N then s1.setW (Exp.run z.N s1 _).toNat (Exp.run z.N s1 _) else s1) = _
      rw [ha, lit t (by omega), if_pos htN]; congr 1
      show (if s1.v 7 ≠ 0 then Exp.run z.N s1 _ - Exp.run z.N s1 _ else Exp.run z.N s1 _ + Exp.run z.N s1 _) = _
      rw [hbx, hP, v1]
      cases b
      · rw [if_neg (by rw [ne_zero_iff, h7]; simp)]; rw [← BitVec.ofInt_add]; simp
      · rw [if_pos (by rw [ne_zero_iff, h7]; simp)]; rw [← ofInt_sub']; congr 1; simp; ring
    · intro i hi
      by_cases h : i = t
      · subst h; simp [State.setW]
      · simp only [State.setW, Function.update_of_ne h, if_neg h]; exact w1 i hi
    · intro i
      have hp2 : (p : ℤ) < 2 ^ z.B := by exact_mod_cast hp1
      have := b1 i; push_cast
      by_cases h : i = t
      · rw [if_pos h]
        have h3 : |g1 i + (if b then -1 else 1) * (p : ℤ) - g i| ≤ |g1 i - g i| + p := by
          have h4 : g1 i + (if b then -1 else 1) * (p : ℤ) - g i = (g1 i - g i) + (if b then -1 else 1) * p := by ring
          rw [h4]; refine (abs_add_le _ _).trans ?_
          cases b <;> simp
        linarith
      · rw [if_neg h]; have : (0:ℤ) < 2 ^ z.B := by positivity
        linarith
    · rw [sum_bump z.N t g1 (fun i => 2 ^ (z.B * i)) _ htN, t1, add_assoc]; congr 1
      have e1 : m % 2 ^ ((j + 1) * z.B) = m % 2 ^ (j * z.B) + 2 ^ (j * z.B) * p := by
        rw [show (j + 1) * z.B = j * z.B + z.B by ring, pow_add, Nat.mod_mul]
      rw [e1, mul_assoc, ← mul_add]; congr 1
      push_cast
      rw [show z.B * t = j * z.B + z.B * (e / z.B) by rw [ht]; ring, pow_add]; ring

/-- the whole number a product adds: 0 if an operand is infinite or NaN -/
def prodZ (a b : BitVec 32) : ℤ := if specB a b then 0 else units a * units b

theorem prodZ_le (a b : BitVec 32) : |prodZ a b| ≤ 2 ^ 554 := by
  unfold prodZ; split
  · simp
  · rw [units_mul, abs_mul]
    have h1 := (ex1_range a); have h2 := (ex1_range b); have h3 := mant_lt a; have h4 := mant_lt b
    have h5 : specB a b = false := Bool.eq_false_iff.2 ‹¬ _›
    unfold specB at h5; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h5
    have e1 := expo_lt a; have e2 := expo_lt b
    have h6 : ex1 a ≤ 254 := by unfold ex1 at *; split <;> omega
    have h7 : ex1 b ≤ 254 := by unfold ex1 at *; split <;> omega
    have k1 : mant a * mant b * 2 ^ (ex1 a + ex1 b - 2) ≤ 2 ^ 554 := by
      calc _ ≤ 2 ^ 24 * 2 ^ 24 * 2 ^ 506 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ = _ := by rw [← pow_add, ← pow_add]
    have k2 : |(if sgn a b then (-1:ℤ) else 1)| = 1 := by cases sgn a b <;> simp
    rw [k2, one_mul, abs_of_nonneg (by positivity)]; exact_mod_cast k1

/-- a product that is not a zero of negative sign -/
def notNegZero (a b : BitVec 32) : Bool := specB a b || !sgn a b || (decide (mant a ≠ 0) && decide (mant b ≠ 0))

theorem zeros_run (hW : 32 ≤ W) (N : ℕ) (s : State W) (a b : BitVec 32) (o : Bool)
    (h4 : (s.v 4).toNat = mant a) (h5 : (s.v 5).toNat = mant b) (h7 : (s.v 7).toNat = (sgn a b).toNat) (h8 : (s.v 8).toNat = (specB a b).toNat)
    (ho : (s.v 32).toNat = o.toNat) :
    ∃ s' : State W, W32.zeros.run N s = s' ∧ s'.w = s.w ∧ (∀ j, j ≠ 31 → j ≠ 32 → s'.v j = s.v j) ∧
      (s'.v 31).toNat = 1 ∧ (s'.v 32).toNat = (o || notNegZero a b).toNat := by
  have hM : 2 ^ 32 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  have lit : ∀ n, n < 2 ^ 32 → (BitVec.ofNat W n).toNat = n := fun n h => tn_lit n (by omega)
  unfold W32.zeros; simp only [run_seq]
  obtain ⟨s1, e1, v1, o1, w1⟩ := run_set N 31 1 s
  rw [e1]
  obtain ⟨s2, e2, v2, o2, w2⟩ := run_set N 32 (W32.other |' Whole.sp |' (Whole.s ^' 1) |' (((0 : Exp) <' Whole.ma) &' ((0 : Exp) <' Whole.mb))) s1
  rw [e2]
  refine ⟨s2, rfl, by rw [w2, w1], fun j h h' => by rw [o2 j h', o1 j h], by rw [o2 31 (by decide), v1]; exact lit 1 (by norm_num), ?_⟩
  have one : 1 ≤ W := by omega
  have a1 : (bit W (decide ((BitVec.ofNat W 0).toNat < (s.v 4).toNat))).toNat = (decide (mant a ≠ 0)).toNat := by
    rw [tn_bit one, h4, lit 0 (by norm_num)]; congr 2; exact propext ⟨fun h => by omega, fun h => by omega⟩
  have a2 : (bit W (decide ((BitVec.ofNat W 0).toNat < (s.v 5).toNat))).toNat = (decide (mant b ≠ 0)).toNat := by
    rw [tn_bit one, h5, lit 0 (by norm_num)]; congr 2; exact propext ⟨fun h => by omega, fun h => by omega⟩
  rw [v2]
  show ((s1.v 32 ||| s1.v 8 ||| (s1.v 7 ^^^ BitVec.ofNat W 1)) ||| (bit W (decide ((BitVec.ofNat W 0).toNat < (s1.v 4).toNat)) &&& bit W (decide ((BitVec.ofNat W 0).toNat < (s1.v 5).toNat)))).toNat = _
  rw [o1 32 (by decide), o1 8 (by decide), o1 7 (by decide), o1 4 (by decide), o1 5 (by decide)]
  simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_xor]
  rw [a1, a2, ho, h8, h7, lit 1 (by norm_num)]
  unfold notNegZero
  generalize specB a b = u1; generalize sgn a b = u2; generalize decide (mant a ≠ 0) = u3; generalize decide (mant b ≠ 0) = u4
  cases o <;> cases u1 <;> cases u2 <;> cases u3 <;> cases u4 <;> rfl

/-- **State after some products**: the boxes hold the exact sum; the flags what was seen; variables 13 .. 30 still 0. -/
structure Holds (z : Sizes) (s : State z.W) (k : ℕ) (T : ℤ) (n p m a o : Bool) (g : ℕ → ℤ) : Prop where
  boxes : ∀ i, i < z.N → s.w i = BitVec.ofInt z.W (g i)
  small : ∀ i, |g i| ≤ k * (z.J * 2 ^ z.B)
  sum : ∑ i ∈ Finset.range z.N, g i * 2 ^ (z.B * i) = T
  fn : (s.v 10).toNat = n.toNat
  fp : (s.v 11).toNat = p.toNat
  fm : (s.v 12).toNat = m.toNat
  fa : (s.v 31).toNat = a.toNat
  fo : (s.v 32).toNat = o.toNat
  later : ∀ j, 12 < j → j < 31 → s.v j = 0

theorem step_holds {z : Sizes} {F : W32.Fmt} (ok : Ok32 z) {s : State z.W} {k : ℕ} {T : ℤ} {n p m a' o : Bool} {g : ℕ → ℤ} (h : Holds z s k T n p m a' o g) (a b : BitVec 32) :
    ∃ g', Holds z ((W32.wholeSum z F).stepW a b s) (k + 1) (T + prodZ a b) (n || nanB a b) (p || specB a b && !sgn a b) (m || specB a b && sgn a b)
      true (o || notNegZero a b) g' := by
  have hW := ok.ok.word
  have hM : 2 ^ 32 ≤ 2 ^ z.W := Nat.pow_le_pow_right (by norm_num) hW
  have lit : ∀ n, n < 2 ^ 32 → (BitVec.ofNat z.W n).toNat = n := fun n h => tn_lit n (by omega)
  have wid : ∀ c : BitVec 32, (c.setWidth z.W).toNat = c.toNat := by
    intro c; rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := c.isLt; omega)
  have hB := ok.ok.box; have hF := ok.ok.few
  have x3 := mant_lt a; have x4 := mant_lt b; have x5 := ex1_range a; have x6 := ex1_range b
  show ∃ g', Holds z ((W32.pieces z z.J).run z.N ((Stm.set 9 _).run z.N ((W32.specials ;; W32.zeros).run z.N (W32.fields.run z.N ((s.setV 0 (a.setWidth z.W)).setV 1 (b.setWidth z.W)))))) _ _ _ _ _ _ _ g'
  obtain ⟨s1, r1, w1, o1, f2, f3, f4, f5, f6, f7, f8⟩ := fields_run hW z.N ((s.setV 0 (a.setWidth z.W)).setV 1 (b.setWidth z.W)) a b
    (by rw [setV_ne _ _ (by decide), setV_same, wid]) (by rw [setV_same, wid])
  have o1' : ∀ j, 8 < j → s1.v j = s.v j := fun j hj => by rw [o1 j hj, setV_ne _ _ (by omega), setV_ne _ _ (by omega)]
  rw [r1, run_seq]
  obtain ⟨s2, r2, w2, o2, g1, g2, g3⟩ := flags_run hW z.N s1 a b n p m f2 f3 f4 f5 f7 f8 (by rw [o1' 10 (by decide), h.fn]) (by rw [o1' 11 (by decide), h.fp]) (by rw [o1' 12 (by decide), h.fm])
  rw [r2]
  have q : ∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → s2.v j = s1.v j := o2
  obtain ⟨s2', r2', w2', o2', za, zo⟩ := zeros_run hW z.N s2 a b o (by rw [q 4 (by decide) (by decide) (by decide), f4]) (by rw [q 5 (by decide) (by decide) (by decide), f5])
    (by rw [q 7 (by decide) (by decide) (by decide), f7]) (by rw [q 8 (by decide) (by decide) (by decide), f8]) (by rw [q 32 (by decide) (by decide) (by decide), o1' 32 (by decide), h.fo])
  rw [r2']
  obtain ⟨s3, r3, v3, o3, w3⟩ := run_set z.N 9 (.sel Whole.sp 0 (Whole.ma *' Whole.mb)) s2'
  set e := ex1 a + ex1 b - 2 with he
  set P := if specB a b then 0 else mant a * mant b with hP
  have hP1 : P < 2 ^ 48 := by
    rw [hP]; split
    · norm_num
    · calc mant a * mant b < 2 ^ 24 * 2 ^ 24 := Nat.mul_lt_mul'' x3 x4
        _ = _ := by norm_num
  have he1 : specB a b = true ∨ e ≤ 506 := by
    by_cases hs : specB a b = true
    · exact Or.inl hs
    · right; unfold specB at hs; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hs
      have e1 := expo_lt a; have e2 := expo_lt b
      have h6 : ex1 a ≤ 254 := by unfold ex1 at *; split <;> omega
      have h7 : ex1 b ≤ 254 := by unfold ex1 at *; split <;> omega
      omega
  have qq : ∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 31 → j ≠ 32 → s2'.v j = s1.v j := fun j a1 a2 a3 a4 a5 => by rw [o2' j a4 a5, q j a1 a2 a3]
  have c4 : (s2'.v 4).toNat = mant a := by rw [qq 4 (by decide) (by decide) (by decide) (by decide) (by decide), f4]
  have c5 : (s2'.v 5).toNat = mant b := by rw [qq 5 (by decide) (by decide) (by decide) (by decide) (by decide), f5]
  have c6 : (s2'.v 6).toNat = e := by rw [qq 6 (by decide) (by decide) (by decide) (by decide) (by decide), f6]
  have c8 : (s2'.v 8).toNat = (specB a b).toNat := by rw [qq 8 (by decide) (by decide) (by decide) (by decide) (by decide), f8]
  have c9 : (s3.v 9).toNat = P := by
    rw [v3]
    show (if s2'.v 8 ≠ 0 then BitVec.ofNat z.W 0 else s2'.v 4 * s2'.v 5).toNat = P
    rw [tn_ite, BitVec.toNat_mul, c8, c4, c5, lit 0 (by norm_num), hP]
    cases hs : specB a b
    · simp only [Bool.toNat_false, ne_eq, not_true_eq_false, if_false, Bool.false_eq_true]
      refine Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mul_lt_mul'' x3 x4) ?_)
      calc (16777216 : ℕ) * 16777216 = 2 ^ 48 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) ok.prod
    · simp
  have he508 : e ≤ 508 := by omega
  obtain ⟨s4, g', r4, v4, w4, b4, t4⟩ := pieces_run ok s3 e P (P * 2 ^ (e % z.B)) (sgn a b) g rfl (by rw [o3 6 (by decide), c6])
    (by rw [o3 7 (by decide), qq 7 (by decide) (by decide) (by decide) (by decide) (by decide), f7]) c9 he508
    (fun i hi => by rw [w3, w2', w2, w1]; exact h.boxes i hi) z.J le_rfl
  rw [r3, r4]
  have hmJ : P * 2 ^ (e % z.B) < 2 ^ (z.J * z.B) := by
    have hr : e % z.B < z.B := Nat.mod_lt _ (by omega)
    calc P * 2 ^ (e % z.B) < 2 ^ 48 * 2 ^ z.B := Nat.mul_lt_mul_of_lt_of_le hP1 (Nat.pow_le_pow_right (by norm_num) hr.le) (by positivity)
      _ = 2 ^ (48 + z.B) := by rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) ok.whole
  refine ⟨g', w4, fun i => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj hj' => ?_⟩
  · have a1 := h.small i; have a2 := b4 i
    have a3 : |g' i| ≤ |g' i - g i| + |g i| := by
      calc |g' i| = |(g' i - g i) + g i| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    push_cast; linarith
  · rw [t4, h.sum]; congr 1
    rw [Nat.mod_eq_of_lt hmJ, mul_assoc, ← pow_add, Nat.mod_add_div]
    unfold prodZ; rw [units_mul, ← he, hP]
    by_cases hs : specB a b = true <;> simp [hs]
  · rw [v4, o3 10 (by decide), o2' 10 (by decide) (by decide), g1]
  · rw [v4, o3 11 (by decide), o2' 11 (by decide) (by decide), g2]
  · rw [v4, o3 12 (by decide), o2' 12 (by decide) (by decide), g3]
  · rw [v4, o3 31 (by decide), za]; rfl
  · rw [v4, o3 32 (by decide), zo]
  · rw [v4, o3 j (by omega), o2' j (by omega) (by omega), q j (by omega) (by omega) (by omega), o1' j (by omega)]; exact h.later j hj hj'

/-- the sum of the first K products, and what was seen in them -/
def sumTo (x y : ℕ → BitVec 32) (K : ℕ) : ℤ := ∑ k ∈ Finset.range K, prodZ (x k) (y k)
def seen (f : BitVec 32 → BitVec 32 → Bool) (x y : ℕ → BitVec 32) (K : ℕ) : Bool := times K (fun k r => r || f (x k) (y k)) false

theorem seen_iff (f : BitVec 32 → BitVec 32 → Bool) (x y : ℕ → BitVec 32) (K : ℕ) : seen f x y K = true ↔ ∃ k, k < K ∧ f (x k) (y k) = true := by
  unfold seen
  induction K with
  | zero => simp
  | succ K ih =>
    rw [times_succ, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨k, h1, h2⟩ | h)
      · exact ⟨k, by omega, h2⟩
      · exact ⟨K, by omega, h⟩
    · rintro ⟨k, h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | rfl
      · exact Or.inl ⟨k, h, h2⟩
      · exact Or.inr h2

/-- **After K products** the boxes hold the exact sum. -/
theorem steps_hold {z : Sizes} (ok : Ok32 z) (F : W32.Fmt) (x y : ℕ → BitVec 32) (K : ℕ) :
    ∃ g, Holds z ((W32.wholeSum z F).stepsW x y K) K (sumTo x y K) (seen nanB x y K) (seen (fun a b => specB a b && !sgn a b) x y K)
      (seen (fun a b => specB a b && sgn a b) x y K) (decide (0 < K)) (seen notNegZero x y K) g := by
  induction K with
  | zero => exact ⟨fun _ => 0, fun i _ => by simp [Prog.stepsW, State.start], fun _ => by simp, by simp [sumTo], rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  | succ K ih =>
    obtain ⟨g, h⟩ := ih
    obtain ⟨g', h'⟩ := step_holds (F := F) ok h (x K) (y K)
    refine ⟨g', ?_⟩
    have e : sumTo x y (K + 1) = sumTo x y K + prodZ (x K) (y K) := Finset.sum_range_succ _ _
    rw [e, show decide (0 < K + 1) = true by simp]; exact_mod_cast h'

theorem sumTo_le (x y : ℕ → BitVec 32) (K : ℕ) : |sumTo x y K| ≤ K * 2 ^ 554 := by
  unfold sumTo; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun k _ => prodZ_le (x k) (y k))).trans ?_
  simp

end One.F32
