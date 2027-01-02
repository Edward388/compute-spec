import One.G.MeanRight
import One.G.SoftProg

/-!
# (a) The two programs of the sum give `One.F32.SumT`

`sum_right`: for every count `K ≤ 2^20` and every fp32 numbers `x` (y is not read), the high and the low 32 bits that
`progHi` and `progLo` answer, put together, are the t of `SumT`. The parts before the answer are those of the mean, and so
are the steps of this proof (`One.G.MN.mean_right`), up to the first rounding.
-/

set_option linter.all false
set_option exponentiation.threshold 3000
set_option maxRecDepth 100000

namespace One.G.SM
open One One.G.MN

theorem steps_hi (x y : ℕ → BitVec 32) (K : ℕ) : (progHi.stepsW x y K : State 64) = MN.prog.stepsW x y K := rfl
theorem steps_lo (x y : ℕ → BitVec 32) (K : ℕ) : (progLo.stepsW x y K : State 64) = MN.prog.stepsW x y K := rfl

theorem hilo (V : BitVec 64) : ((V >>> 32).setWidth 32 ++ V.setWidth 32 : BitVec 64) = V := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq]
  have h1 : V.toNat >>> 32 % 2 ^ 32 = V.toNat / 2 ^ 32 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; have := V.isLt; norm_num at this ⊢; omega)
  rw [h1, One.G.MN.or_low (Nat.mod_lt _ (by positivity))]
  exact Nat.div_add_mod' V.toNat (2 ^ 32)

theorem ones_and63 (t : Bool) : (ones z.W t).toNat &&& 2 ^ 63 = if t then 2 ^ 63 else 0 := by cases t <;> decide

theorem flags3' (n p m : Bool) : n.toNat ||| (p.toNat ||| m.toNat) = (n || p || m).toNat := by cases n <;> cases p <;> cases m <;> rfl

/-- **(a): the two halves give the sum of `SumT`, for up to 2^20 numbers.** -/
theorem sum_right (x y : ℕ → BitVec 32) (K : ℕ) (hK : K ≤ 2 ^ 20) :
    F32.SumT x K (progHi.answerW 64 32 x y K ++ progLo.answerW 64 32 x y K) := by
  obtain ⟨g, h⟩ := F32.steps_hold F32.ok32_onC W32.toF32 x (fun _ => MN.one) K
  have h' : F32.Holds z (sum.stepsW x (fun _ => MN.one) K : State 64) K (F32.sumTo x (fun _ => MN.one) K) _ _ _ _ _ g := h
  clear h
  have ans : progHi.answerW 64 32 x y K ++ progLo.answerW 64 32 x y K =
      (finT.run z.N ((sum.stepsW x (fun _ => MN.one) K : State 64).setV 36 (BitVec.ofNat 64 K))).v 30 := by
    have e1 : progHi.answerW 64 32 x y K = (((finT.run z.N ((sum.stepsW x (fun _ => MN.one) K : State 64).setV 36 (BitVec.ofNat 64 K))).v 30) >>> 32).setWidth 32 := by
      show (((finT.run z.N (progHi.stepsW x y K : State 64)).v 30) >>> 32).setWidth 32 = _
      rw [steps_hi, steps_eq]
    have e2 : progLo.answerW 64 32 x y K = ((finT.run z.N ((sum.stepsW x (fun _ => MN.one) K : State 64).setV 36 (BitVec.ofNat 64 K))).v 30).setWidth 32 := by
      show ((finT.run z.N (progLo.stepsW x y K : State 64)).v 30).setWidth 32 = _
      rw [steps_lo, steps_eq]
    rw [e1, e2, hilo]
  have h33 := high_zero x (fun _ => MN.one) 33 le_rfl K
  have h34 := high_zero x (fun _ => MN.one) 34 (by norm_num) K
  generalize (sum.stepsW x (fun _ => MN.one) K : State 64) = S0 at ans h' h33 h34
  -- the flags
  have hnF : F32.seen F32.nanB x (fun _ => MN.one) K = true ↔ ∃ k < K, F32.isNaN (x k) := by
    rw [F32.seen_iff]; simp only [nanB_one]
  have hpF : F32.seen (fun a b => F32.specB a b && !F32.sgn a b) x (fun _ => MN.one) K = true ↔ ∃ k < K, F32.expo (x k) = 255 ∧ F32.neg (x k) = false := by
    rw [F32.seen_iff]; simp only [pflag_one]
  have hmF : F32.seen (fun a b => F32.specB a b && F32.sgn a b) x (fun _ => MN.one) K = true ↔ ∃ k < K, F32.expo (x k) = 255 ∧ F32.neg (x k) = true := by
    rw [F32.seen_iff]; simp only [mflag_one]
  generalize F32.seen F32.nanB x (fun _ => MN.one) K = n at h' hnF
  generalize F32.seen (fun a b => F32.specB a b && !F32.sgn a b) x (fun _ => MN.one) K = p at h' hpF
  generalize F32.seen (fun a b => F32.specB a b && F32.sgn a b) x (fun _ => MN.one) K = m at h' hmF
  have hT := F32.sumTo_le x (fun _ => MN.one) K
  set T := F32.sumTo x (fun _ => MN.one) K with hTdef
  have hK' : (K : ℤ) ≤ 2 ^ 20 := by exact_mod_cast hK
  have hKl : (K : ℤ) * 2 ^ 554 < 2 ^ (z.B * z.N) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hK' (by positivity)) (by rw [← pow_add]; exact pow_lt_pow_right₀ (by norm_num) (by decide))
  have hG : (K : ℤ) * (z.J * 2 ^ z.B) ≤ 3 * 2 ^ 52 := by
    have : ((z.J : ℤ) * 2 ^ z.B) = 3 * 2 ^ 32 := by norm_num [W32.onC, Sizes.B]
    rw [this]; nlinarith
  have hg : ∀ i, |g i| ≤ 3 * 2 ^ 52 := fun i => (h'.small i).trans hG
  have hT2 := abs_lt.1 (lt_of_le_of_lt hT hKl)
  -- the walk
  rw [ans]; simp only [finT, MN.walk, MN.sq, run_seq]
  obtain ⟨s1, r1, v1, o1, w1⟩ := One.run_set z.N 14 (MN.l 0) (S0.setV 36 (BitVec.ofNat 64 K))
  rw [r1]
  obtain ⟨s2, r2, v2, o2, w2⟩ := One.run_set z.N 15 (MN.l 0) s1
  rw [r2]
  obtain ⟨s3, D, c, r3, w3, o3, k3, b3⟩ := walk_sign F32.ok_onC hg s2 (by rw [w2, w1]; exact h'.boxes)
    (by rw [v2]; show (BitVec.ofNat 64 0 : BitVec 64) = ones 64 false; decide) (by rw [o2 14 (by decide), v1]; show (BitVec.ofNat 64 0 : BitVec 64) = BitVec.ofInt 64 0; decide) z.N le_rfl
  have hc : c = if decide (T < 0) then -1 else 0 := by
    have e := k3.sum; simp only [Bool.false_eq_true, if_false] at e; rw [h'.sum] at e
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
  obtain ⟨s4, r4, v4, o4, w4⟩ := One.run_set (W := 64) z.N 15 (MN.v 14) s3
  have v4' : s4.v 15 = ones z.W (decide (T < 0)) := by rw [v4]; show s3.v 14 = _; rw [k3.carry, hc]; rfl
  rw [r4]
  obtain ⟨s5, r5, v5, o5, w5⟩ := One.run_set (W := 64) z.N 14 (MN.l 0) s4
  rw [r5]
  have old : ∀ j, j ≠ 13 → j ≠ 14 → j ≠ 15 → j ≠ 16 → j ≠ 17 → s5.v j = (S0.setV 36 (BitVec.ofNat 64 K)).v j := fun j a1 a2 a3 a4 a5 => by
    rw [o5 j a2, o4 j a3, o3 j a1 a2 a4 a5, o2 j a3, o1 j a2]
  obtain ⟨s6, D', c', r6, w6, o6, k6, b6, q6⟩ := walk_keep3 F32.ok_onC hg (decide (T < 0)) s5 (by rw [w5, w4, w3, w2, w1]; exact h'.boxes)
    (by rw [o5 15 (by decide), v4']) (by rw [v5]; show (BitVec.ofNat 64 0 : BitVec 64) = BitVec.ofInt 64 0; decide)
    (fun j hj => by
      rcases hj with ⟨a, b⟩ | rfl | rfl
      · rw [old j (by omega) (by omega) (by omega) (by omega) (by omega), setV_ne _ _ (by omega), h'.later j (by omega) (by omega)]; rfl
      · rw [old 33 (by decide) (by decide) (by decide) (by decide) (by decide), setV_ne _ _ (by decide), h33]; rfl
      · rw [old 34 (by decide) (by decide) (by decide) (by decide) (by decide), setV_ne _ _ (by decide), h34]; rfl) z.N le_rfl
  have r6' : (Stm.loop 13 z.N (Stm.seq (Whole.digit z) keep3)).run z.N s5 = s6 := r6
  rw [r6']
  have hD : D' = T.natAbs := by
    have e := k6.sum
    have e1 : ∑ j ∈ Finset.range z.N, (if decide (T < 0) then -g j else g j) * 2 ^ (z.B * j) = |T| := by
      by_cases hneg : T < 0
      · simp only [hneg, decide_true, if_true, neg_mul, Finset.sum_neg_distrib, h'.sum, abs_of_neg hneg]
      · simp only [hneg, decide_false, Bool.false_eq_true, if_false, h'.sum, abs_of_nonneg (not_lt.1 hneg)]
    rw [e1] at e
    have hl : (D' : ℤ) < 2 ^ (z.B * z.N) := by exact_mod_cast k6.low
    have h0 : (0:ℤ) ≤ D' := by positivity
    have h3 : |T| < 2 ^ (z.B * z.N) := lt_of_le_of_lt hT hKl
    have h4 := abs_nonneg T
    have hc' : c' = 0 := by
      generalize (2:ℤ) ^ (z.B * z.N) = Q at *
      have a1 : -1 < c' := by by_contra hc; nlinarith
      have a2 : c' < 1 := by by_contra hc; nlinarith
      omega
    rw [hc', zero_mul, add_zero] at e; zify; exact e.symm
  -- the first rounding
  have hB32 : z.B = 32 := by decide
  have hBN : z.B * z.N = 608 := by decide
  have hlow : D' < 2 ^ 608 := by have := k6.low; rwa [hBN] at this
  have hhi : (s6.v 18).toNat < 2 ^ 32 := by have := q6.hhi; rwa [hB32] at this
  have hlo : (s6.v 19).toNat < 2 ^ 32 := by have := q6.hlo; rwa [hB32] at this
  have hlo2 : (s6.v 33).toNat < 2 ^ 32 := by have := q6.hlo2; rwa [hB32] at this
  obtain ⟨sA, rA, wA, oA, cA⟩ := stageA_run z.N s6 hhi
  rw [rA]
  unfold lastT; rw [run_set_v]
  -- what the last part reads
  have gs : ∀ j, j < 13 ∨ j = 15 ∨ j = 18 → sA.v j = s6.v j := fun j hj => by
    rw [oA j (by omega) (by omega) (by omega) (by omega) (by omega)]
  have g6 : ∀ j, j < 13 → s6.v j = S0.v j := fun j hj => by
    rw [o6 j (Or.inl hj), old j (by omega) (by omega) (by omega) (by omega) (by omega), setV_ne _ _ (by omega)]
  have g15 : s6.v 15 = ones z.W (decide (T < 0)) := by rw [o6 15 (by omega), o5 15 (by decide), v4']
  have e10 : ((v 10).run z.N sA).toNat = n.toNat := by rw [MN.ev_var, gs 10 (by omega), g6 10 (by omega)]; exact h'.fn
  have e11 : ((v 11).run z.N sA).toNat = p.toNat := by rw [MN.ev_var, gs 11 (by omega), g6 11 (by omega)]; exact h'.fp
  have e12 : ((v 12).run z.N sA).toNat = m.toNat := by rw [MN.ev_var, gs 12 (by omega), g6 12 (by omega)]; exact h'.fm
  have e18 : ((v 18).run z.N sA).toNat = (s6.v 18).toNat := by rw [MN.ev_var, gs 18 (by omega)]; rfl
  have e15 : ((v 15).run z.N sA).toNat = (ones z.W (decide (T < 0))).toNat := by rw [MN.ev_var, gs 15 (by omega), g15]; rfl
  have e37 : ((v 37).run z.N sA).toNat = (sA.v 37).toNat := rfl
  have eF : ((B .or (v 10) (B .or (v 11) (v 12))).run z.N sA).toNat = (n || p || m).toNat := by
    rw [MN.ev_or e10 (MN.ev_or e11 e12), flags3']
  have eR : ((B .or (v 37) (B .and (v 15) (l (2 ^ 63)))).run z.N sA).toNat = (sA.v 37).toNat ||| (if decide (T < 0) then 2 ^ 63 else 0) := by
    rw [MN.ev_or e37 (MN.ev_and e15 (MN.ev_lit (2 ^ 63) (by norm_num))), ones_and63]
  have hX := One.sel_num eF (MN.ev_lit (2 ^ 64 - 1) (by norm_num)) (One.sel_num e18 eR (MN.ev_lit 0 (by norm_num)))
  have infE : ∀ a : BitVec 32, F32.expo a = 255 → F32.isNaN a ∨ F32.neg a = false ∨ F32.neg a = true := fun a _ => by
    cases F32.neg a <;> simp
  unfold F32.SumT
  split_ifs with hA
  · -- a NaN or an infinity
    obtain ⟨k, hk, he⟩ := hA
    have : (n || p || m) = true := by
      by_cases hN : F32.isNaN (x k)
      · simp [hnF.2 ⟨k, hk, hN⟩]
      · by_cases hs : F32.neg (x k) = true
        · simp [hmF.2 ⟨k, hk, he, hs⟩]
        · simp [hpF.2 ⟨k, hk, he, by simpa using hs⟩]
    apply BitVec.eq_of_toNat_eq; rw [hX, this]; simp
  · -- all finite
    have no255 : ∀ k < K, F32.expo (x k) ≠ 255 := fun k hk he => hA ⟨k, hk, he⟩
    have a0 : n = false := by rw [← Bool.not_eq_true, hnF]; rintro ⟨k, hk, h⟩; exact no255 k hk h.1
    have a1 : p = false := by rw [← Bool.not_eq_true, hpF]; rintro ⟨k, hk, h1, -⟩; exact no255 k hk h1
    have a2 : m = false := by rw [← Bool.not_eq_true, hmF]; rintro ⟨k, hk, h1, -⟩; exact no255 k hk h1
    set S := ∑ k ∈ Finset.range K, F32.units (x k) with hSdef
    have hTS : T = S * 2 ^ 149 := by
      rw [hTdef]; unfold F32.sumTo; rw [hSdef, Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk => ?_
      show F32.prodZ (x k) MN.one = _
      unfold F32.prodZ; rw [if_neg (by rw [specB_one]; exact no255 k (Finset.mem_range.1 hk)), units_one]
    have hv : ((Exp.sel (B .or (v 10) (B .or (v 11) (v 12))) (l (2 ^ 64 - 1))
        (Exp.sel (v 18) (B .or (v 37) (B .and (v 15) (l (2 ^ 63)))) (l 0))).run z.N sA).toNat =
        if (s6.v 18).toNat ≠ 0 then (sA.v 37).toNat ||| (if decide (T < 0) then 2 ^ 63 else 0) else 0 := by
      rw [hX]; simp [a0, a1, a2]
    by_cases hz : (s6.v 18).toNat = 0
    · -- a sum of 0
      have hD0 : D' = 0 := (q6.hi0 hz).1
      have hT0 : T = 0 := by rw [hD] at hD0; exact Int.natAbs_eq_zero.1 hD0
      have hS0 : S = 0 := by rw [hTS] at hT0; exact (mul_eq_zero.1 hT0).resolve_right (by positivity)
      rw [hS0, zero_mul]
      convert r64_zero using 1
      apply BitVec.eq_of_toNat_eq; rw [hv, if_neg (by simpa using hz)]; decide
    · obtain ⟨rr, e, hrr, hst⟩ := q6.top
      rw [hB32] at e hrr; rw [show 2 * 32 = 64 from rfl] at e
      have hat : (s6.v 21).toNat ≤ 18 := by
        by_contra hc'
        have a1 : 2 ^ 608 ≤ 2 ^ (32 * (s6.v 21).toNat) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have a2 : 2 ^ 64 * 2 ^ (32 * (s6.v 21).toNat) ≤ D' * 2 ^ 64 := by
          rw [e]
          calc 2 ^ 64 * 2 ^ (32 * (s6.v 21).toNat) ≤ ((s6.v 18).toNat * 2 ^ 64 + (s6.v 19).toNat * 2 ^ 32 + (s6.v 33).toNat) * 2 ^ (32 * (s6.v 21).toNat) :=
                Nat.mul_le_mul_right _ (by omega)
            _ ≤ _ := Nat.le_add_right _ _
        have a3 : 2 ^ (32 * (s6.v 21).toNat) ≤ D' :=
          Nat.le_of_mul_le_mul_left (show 2 ^ 64 * 2 ^ (32 * (s6.v 21).toNat) ≤ 2 ^ 64 * D' by rw [mul_comm (2 ^ 64) D']; exact a2) (by positivity)
        omega
      obtain ⟨hRA, mA1, mA2⟩ := cA D' rr hz e hrr hst hlo hlo2 hat
      have mA63 : (sA.v 37).toNat < 2 ^ 63 := by omega
      have p149 : (0:ℤ) < 2 ^ 149 := by positivity
      have p925 : (0:ℤ) < 2 ^ 925 := by positivity
      have sgnz : decide (S * 2 ^ 925 < 0) = decide (T < 0) := by
        rw [hTS]; exact decide_eq_decide.2 ((neg_mul_pos p925).trans (neg_mul_pos p149).symm)
      have hR := hRA (S * 2 ^ 925) (by
        rw [Int.natAbs_mul, hD, hTS, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, show Int.natAbs 2 = 2 from rfl, mul_assoc, ← pow_add])
      convert hR using 1
      apply BitVec.eq_of_toNat_eq; rw [hv, if_pos hz, F64.toNat_pack _ mA63, sgnz]
      by_cases hneg : T < 0
      · rw [decide_eq_true hneg, if_pos rfl]; exact or_top mA63
      · rw [decide_eq_false hneg, if_neg (by decide), Nat.or_zero, Nat.add_zero]

end One.G.SM
