import One.G.Fin32

/-! # The walk after the last fp32 product, and the cut (as `One.fin_many`) -/

set_option linter.all false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000

namespace One.F32
open One

theorem fin_many {z : Sizes} {G : ℤ} (ok : OkMany z G) (ok32 : Ok32 z) {F : W32.Fmt} (hF : FmtOk F) (hB32 : z.B ≤ 32) (hfB : F.f + 1 ≤ z.B) (hW64 : 64 ≤ z.W)
    {K : ℕ} (hG : (K : ℤ) * (z.J * 2 ^ z.B) ≤ G) (hK : (K : ℤ) * 2 ^ 554 < 2 ^ (z.B * z.N)) (hN : z.B * z.N ≤ 1000)
    {s : State z.W} {T : ℤ} (hT : |T| ≤ K * 2 ^ 554) {n p m za zo : Bool} {g : ℕ → ℤ} (h : Holds z s K T n p m za zo g) :
    ∃ M up k, (Whole.r.run z.N ((W32.fin z F).run z.N s)).toNat =
      (if n || p && m then F.nan else if p then F.inf else if m then F.minf else min M F.inf + if decide (T < 0) || za && !zo then 2 ^ F.S else 0) ∧
      M = (k - F.E) * 2 ^ F.f + T.natAbs / 2 ^ k + up ∧ F.E ≤ k ∧ T.natAbs < 2 ^ (k + (F.f + 1)) ∧ (k = F.E ∨ 2 ^ (k + F.f) ≤ T.natAbs) ∧
      up = (if 2 ^ k < 2 * (T.natAbs % 2 ^ k) ∨ 2 * (T.natAbs % 2 ^ k) = 2 ^ k ∧ T.natAbs / 2 ^ k % 2 = 1 then 1 else 0) := by
  have hW := ok.ok.word
  have hB := ok.ok.box; have h2B := ok.two; have hE := hF.E; have hE1 := hF.E1
  have hM : 2 ^ 32 ≤ 2 ^ z.W := Nat.pow_le_pow_right (by norm_num) hW
  have lit : ∀ n, n < 2 ^ 32 → (BitVec.ofNat z.W n).toNat = n := fun n h => tn_lit n (by omega)
  have zero : BitVec.ofNat z.W 0 = BitVec.ofInt z.W 0 := by simp
  have hg : ∀ i, |g i| ≤ G := fun i => (h.small i).trans hG
  have hT2 := abs_lt.1 (lt_of_le_of_lt hT hK)
  unfold W32.fin; simp only [run_seq]; unfold W32.topMany; simp only [run_seq]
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
    (fun j a1 a2 => by rw [old j (by omega) (by omega) (by omega) (by omega) (by omega), h.later j (by omega) (by omega)]; rfl) z.N le_rfl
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
  have sn := seenF_of_keep (f := F.f) hfB q6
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
  obtain ⟨s9, r9, v9, o9, w9⟩ := run_set z.N 26 (.sel (Whole.at' <' ((F.E + z.B : ℕ) : Exp)) (((F.E + z.B : ℕ) : Exp) -' Whole.at') 0) s8
  have v9' : (s9.v 26).toNat = F.E + z.B - at_ * z.B := by
    have c0 : ((Whole.at' <' ((F.E + z.B : ℕ) : Exp) : Exp).run z.N s8).toNat = (decide (at_ * z.B < F.E + z.B)).toNat := by
      show (bit z.W (decide ((s8.v 21).toNat < (BitVec.ofNat z.W (F.E + z.B)).toNat))).toNat = _
      rw [tn_bit (by omega), v8', lit (F.E + z.B) (by omega)]
    rw [v9, sel_num c0 rfl (show (Exp.run z.N s8 0).toNat = 0 from lit 0 (by norm_num))]
    by_cases hc : at_ * z.B < F.E + z.B
    · rw [if_pos (by simp [hc])]
      show (BitVec.ofNat z.W (F.E + z.B) - s8.v 21).toNat = _
      rw [tn_sub (by rw [v8', lit (F.E + z.B) (by omega)]; omega), v8', lit (F.E + z.B) (by omega)]
    · rw [if_neg (by simp [hc])]; omega
  rw [r9]
  have o' : ∀ j, j ≠ 21 → j ≠ 24 → j ≠ 26 → s9.v j = s6.v j := fun j a1 a2 a3 => by rw [o9 j a3, o8 j a1, o7 j a2]
  obtain ⟨sa, l, ra, wa, oa, l1, l2, l3, l4⟩ := highest_run hW z.N (hi * 2 ^ z.B + lo) 6 s9 0 (by norm_num) (by rw [o9 24 (by decide), o8 24 (by decide), v7'])
    (by rw [o' 25 (by decide) (by decide) (by decide), o6 25 (by decide), old 25 (by decide) (by decide) (by decide) (by decide) (by decide), h.later 25 (by decide) (by decide)]; rfl) (by norm_num) (Or.inl rfl)
    (lt_of_lt_of_le hVb (Nat.pow_le_pow_right (by norm_num) (by omega)))
  rw [ra]
  obtain ⟨p1, p2, k, hk1, hk2, hk3, hk4, hk5, hk6⟩ := cut_facts (E := F.E) hF.E1 sn l2 l3 rfl rfl
  have fl : ∀ j, j < 13 ∨ 30 < j → sa.v j = s.v j := fun j hj => by
    rw [oa j (by omega), o' j (by omega) (by omega) (by omega), o6 j (by omega), old j (by omega) (by omega) (by omega) (by omega) (by omega)]
  refine ⟨_, _, k, round_run hW64 hF z.N (F.E + z.B) sa (by rw [oa 24 (by decide), o9 24 (by decide), o8 24 (by decide), v7']) l1 (by rw [oa 26 (by decide), v9'])
    (by rw [oa 21 (by decide), o9 21 (by decide), v8']) (by rw [oa 20 (by decide), o' 20 (by decide) (by decide) (by decide), es])
    (by rw [oa 15 (by decide), o' 15 (by decide) (by decide) (by decide), o6 15 (by decide), o5 15 (by decide), v4'])
    (by rw [fl 10 (by omega), h.fn]) (by rw [fl 11 (by omega), h.fp]) (by rw [fl 12 (by omega), h.fm]) (by rw [fl 31 (by omega), h.fa]) (by rw [fl 32 (by omega), h.fo])
    (by omega) (by omega) (by omega) (by have := hF.E; omega) l3 rfl p1 p2 rfl, ?_, hk2, hk3, hk4, hk6⟩
  rw [← hk5]; congr 1; congr 1; congr 1; omega

end One.F32
