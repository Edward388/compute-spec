import One.G.ExpProof

/-! # The exp program computes `alg`: rounding at the place, the flag, and the whole program -/

set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

namespace One.G.EX
open One

/-! ## Rounding at the place -/

def lg (M : ℕ) : ℕ := if M < 2 ^ 61 then 60 else 61
def rc (E : ℕ) : ℕ := E + 298 - 2 ^ 17
def rp (M E : ℕ) : ℕ := max 149 (lg M + rc E - 23)
def rk (M E : ℕ) : ℕ := rp M E - rc E
def pup (M K : ℕ) : ℕ := if (if K < 65 then 1 else 0) ≠ 0 then
    max (if 1 * 2 ^ (K - 1) % 2 ^ 64 < M % 2 ^ K then 1 else 0) ((if M % 2 ^ K = 1 * 2 ^ (K - 1) % 2 ^ 64 then 1 else 0) * (M / 2 ^ K % 2))
  else 0

theorem lg_le (M : ℕ) : 60 ≤ lg M ∧ lg M ≤ 61 := by unfold lg; split <;> omega
theorem rp_le (M E : ℕ) (h : E < 2 ^ 30) : rp M E < 2 ^ 31 := by have := lg_le M; unfold rp rc; omega
theorem rk_ge (M E : ℕ) : 37 ≤ rk M E ∧ rc E + rk M E = rp M E := by have := lg_le M; unfold rk rp; omega
theorem pup_le (M K : ℕ) : pup M K ≤ 1 := by
  unfold pup
  split_ifs <;> first | exact max_le ite_le1 (le1_mul ite_le1 (Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num)))) | omega

theorem min_sel (X : ℕ) : (if (if X < 2139095041 then 1 else 0) ≠ 0 then X else 2139095040) = min X 2139095040 := by
  split_ifs <;> omega

theorem nv_lg {s : S} {a : Exp} {M : ℕ} (hm : nv s a = M) : nv s (.sel (B .lt a (l (2 ^ 61))) (l 60) (l 61)) = lg M := by
  rw [nv_sel (nv_lt' hm (nv_lit _ (by norm_num)))]; unfold lg
  by_cases h : M < 2 ^ 61
  · rw [if_pos (by simp; omega), if_pos h]; exact nv_lit _ (by norm_num)
  · rw [if_neg (by simp; omega), if_neg h]; exact nv_lit _ (by norm_num)

theorem nv_rmask {s : S} {a ke : Exp} {A K : ℕ} (ha : nv s a = A) (hk : nv s ke = K) :
    nv s (B .and a (B .sub (B .shl (l 1) ke) (l 1))) = A % 2 ^ K := by
  unfold nv at *; simp only [B, l, Exp.run, Op.run]
  rw [run_mask (by norm_num), tn_mask, ha, hk]

theorem nv_shl' {s : S} {a b : Exp} {A B' : ℕ} (ha : nv s a = A) (hb : nv s b = B') : nv s (B .shl a b) = A * 2 ^ B' % 2 ^ 64 := by
  unfold nv at *; simp only [B, Exp.run, Op.run]; rw [tn_shl, ha, hb]

theorem log_eq (M c : ℕ) (h1 : 2 ^ 60 ≤ M) (h2 : M < 2 ^ 62) : Nat.log 2 (M * 2 ^ c) = lg M + c := by
  have := lg_le M
  rw [Nat.log_eq_iff (by left; omega)]
  unfold lg; split_ifs with h
  · refine ⟨?_, ?_⟩
    · rw [pow_add]; exact Nat.mul_le_mul_right _ h1
    · rw [show 60 + c + 1 = 61 + c by omega, pow_add]; exact (Nat.mul_lt_mul_right (by positivity)).2 h
  · refine ⟨?_, ?_⟩
    · rw [pow_add]; exact Nat.mul_le_mul_right _ (by omega)
    · rw [show 61 + c + 1 = 62 + c by omega, pow_add]; exact (Nat.mul_lt_mul_right (by positivity)).2 h2

theorem pup_eq (M K : ℕ) (hK : 1 ≤ K) (hM : M < 2 ^ 62) :
    (if 2 ^ K < 2 * (M % 2 ^ K) ∨ 2 * (M % 2 ^ K) = 2 ^ K ∧ M / 2 ^ K % 2 = 1 then 1 else 0) = pup M K := by
  have hq : M / 2 ^ K % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have e : 2 ^ K = 2 * 2 ^ (K - 1) := by rw [← pow_succ']; congr 1; omega
  unfold pup; rw [one_mul]
  by_cases h65 : K < 65
  · have l : 2 ^ (K - 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [Nat.mod_eq_of_lt l, if_pos h65]
    generalize M % 2 ^ K = r, M / 2 ^ K % 2 = qb at *
    rw [e]; generalize 2 ^ (K - 1) = P2 at *
    split_ifs <;> omega
  · have l : 2 ^ 65 ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
    have l2 : M % 2 ^ K = M := Nat.mod_eq_of_lt (by omega)
    have c : ¬ (2 ^ K < 2 * M ∨ 2 * M = 2 ^ K ∧ M / 2 ^ K % 2 = 1) := by omega
    rw [l2, if_neg c, if_neg h65]; rfl

theorem rz_eq (M E : ℕ) (hM1 : 2 ^ 60 ≤ M) (hM2 : M < 2 ^ 62) (hE1 : Bs ≤ E + 298) :
    min ((rp M E - 149) * 8388608 + M / 2 ^ rk M E + pup M (rk M E)) 2139095040 = One.F32.rz (One.F32.zOf (M, E)) := by
  obtain ⟨hk1, hk2⟩ := rk_ge M E
  have hz : One.F32.zOf (M, E) = M * 2 ^ rc E := by unfold One.F32.zOf rc; rfl
  have hpl : One.F32.place (M * 2 ^ rc E) = rp M E := by
    have e := log_eq M (rc E) hM1 hM2
    unfold One.F32.place rp; rw [e]
  have hpow : 2 ^ rp M E = 2 ^ rk M E * 2 ^ rc E := by rw [← pow_add, show rk M E + rc E = rp M E by omega]
  have hdiv : M * 2 ^ rc E / 2 ^ rp M E = M / 2 ^ rk M E := by
    rw [hpow]; exact Nat.mul_div_mul_right _ _ (by positivity)
  have hmod : M * 2 ^ rc E % 2 ^ rp M E = M % 2 ^ rk M E * 2 ^ rc E := by
    rw [hpow]; exact Nat.mul_mod_mul_right _ _ _
  have hc : (2 ^ rp M E < 2 * (M % 2 ^ rk M E * 2 ^ rc E) ∨ 2 * (M % 2 ^ rk M E * 2 ^ rc E) = 2 ^ rp M E ∧ M / 2 ^ rk M E % 2 = 1) ↔
      (2 ^ rk M E < 2 * (M % 2 ^ rk M E) ∨ 2 * (M % 2 ^ rk M E) = 2 ^ rk M E ∧ M / 2 ^ rk M E % 2 = 1) := by
    have p : 0 < 2 ^ rc E := by positivity
    rw [hpow, ← mul_assoc, Nat.mul_lt_mul_right p, Nat.mul_left_inj (by positivity)]
  unfold One.F32.rz
  rw [hz, hpl, hdiv, hmod]
  simp only [hc]
  rw [pup_eq M _ (by omega) hM2]

theorem roundL_spec (s : S) (M E : ℕ) (hm : (s.v 16).toNat = M) (he : (s.v 17).toNat = E) (hM1 : 2 ^ 60 ≤ M) (hM2 : M < 2 ^ 62)
    (hE1 : Bs ≤ E + 298) (hE2 : E < 2 ^ 30) :
    (((round 16 17 26 29 30 31 32 33 34).run 1 s).v 34).toNat = One.F32.rz (One.F32.zOf (M, E)) := by
  have h16 := hm; have h17 := he
  have g := lg_le M
  have hr := rp_le M E hE2
  have hk := rk_ge M E
  simp only [round, sq, run_seq]
  generalize ye1 : (Stm.set 26 (B .sub (B .add (v 17) (l 298)) (l Bs))).run 1 s = y1
  have y1_26 : (y1.v 26).toNat = rc E := by rw [← ye1, set_same]; exact nv_sub (nv_add (nvv h17) (nv_lit _ (by norm_num)) (by omega)) (nv_lit _ (by unfold Bs; norm_num)) (by unfold Bs at *; omega)
  have y1_16 : (y1.v 16).toNat = M := by rw [← ye1, set_other _ _ (by decide)]; exact h16
  generalize ye2 : (Stm.set 46 (B .add (.sel (B .lt (v 16) (l (2 ^ 61))) (l 60) (l 61)) (v 26))).run 1 y1 = y2
  have y2_46 : (y2.v 46).toNat = lg M + rc E := by rw [← ye2, set_same]; exact nv_add (nv_lg (nvv y1_16)) (nvv y1_26) (by unfold rc; omega)
  have y2_26 : (y2.v 26).toNat = rc E := by rw [← ye2, set_other _ _ (by decide)]; exact y1_26
  have y2_16 : (y2.v 16).toNat = M := by rw [← ye2, set_other _ _ (by decide)]; exact y1_16
  generalize ye3 : (Stm.set 29 (.sel (B .lt (v 46) (l 172)) (l 149) (B .sub (v 46) (l 23)))).run 1 y2 = y3
  have y3_29 : (y3.v 29).toNat = rp M E := by rw [← ye3, set_same]; exact by rw [nv_sel (nv_lt' (nvv y2_46) (nv_lit _ (by norm_num))), nv_sub (nvv y2_46) (nv_lit _ (by norm_num)) (by omega), nv_lit _ (by norm_num)]; unfold rp; split_ifs <;> omega
  have y3_26 : (y3.v 26).toNat = rc E := by rw [← ye3, set_other _ _ (by decide)]; exact y2_26
  have y3_16 : (y3.v 16).toNat = M := by rw [← ye3, set_other _ _ (by decide)]; exact y2_16
  generalize ye4 : (Stm.set 30 (B .sub (v 29) (v 26))).run 1 y3 = y4
  have y4_30 : (y4.v 30).toNat = rk M E := by rw [← ye4, set_same]; exact nv_sub (nvv y3_29) (nvv y3_26) (by unfold rp; omega)
  have y4_29 : (y4.v 29).toNat = rp M E := by rw [← ye4, set_other _ _ (by decide)]; exact y3_29
  have y4_16 : (y4.v 16).toNat = M := by rw [← ye4, set_other _ _ (by decide)]; exact y3_16
  generalize ye5 : (Stm.set 31 (B .shr (v 16) (v 30))).run 1 y4 = y5
  have y5_31 : (y5.v 31).toNat = M / 2 ^ rk M E := by rw [← ye5, set_same]; exact nv_shr (nvv y4_16) (nvv y4_30)
  have y5_30 : (y5.v 30).toNat = rk M E := by rw [← ye5, set_other _ _ (by decide)]; exact y4_30
  have y5_29 : (y5.v 29).toNat = rp M E := by rw [← ye5, set_other _ _ (by decide)]; exact y4_29
  have y5_16 : (y5.v 16).toNat = M := by rw [← ye5, set_other _ _ (by decide)]; exact y4_16
  generalize ye6 : (Stm.set 32 (B .and (v 16) (B .sub (B .shl (l 1) (v 30)) (l 1)))).run 1 y5 = y6
  have y6_32 : (y6.v 32).toNat = M % 2 ^ rk M E := by rw [← ye6, set_same]; exact nv_rmask (nvv y5_16) (nvv y5_30)
  have y6_31 : (y6.v 31).toNat = M / 2 ^ rk M E := by rw [← ye6, set_other _ _ (by decide)]; exact y5_31
  have y6_30 : (y6.v 30).toNat = rk M E := by rw [← ye6, set_other _ _ (by decide)]; exact y5_30
  have y6_29 : (y6.v 29).toNat = rp M E := by rw [← ye6, set_other _ _ (by decide)]; exact y5_29
  generalize ye7 : (Stm.set 47 (B .shl (l 1) (B .sub (v 30) (l 1)))).run 1 y6 = y7
  have y7_47 : (y7.v 47).toNat = 1 * 2 ^ (rk M E - 1) % 2 ^ 64 := by rw [← ye7, set_same]; exact nv_shl' (nv_lit _ (by norm_num)) (nv_sub (nvv y6_30) (nv_lit _ (by norm_num)) (by omega))
  have y7_32 : (y7.v 32).toNat = M % 2 ^ rk M E := by rw [← ye7, set_other _ _ (by decide)]; exact y6_32
  have y7_31 : (y7.v 31).toNat = M / 2 ^ rk M E := by rw [← ye7, set_other _ _ (by decide)]; exact y6_31
  have y7_30 : (y7.v 30).toNat = rk M E := by rw [← ye7, set_other _ _ (by decide)]; exact y6_30
  have y7_29 : (y7.v 29).toNat = rp M E := by rw [← ye7, set_other _ _ (by decide)]; exact y6_29
  generalize ye8 : (Stm.set 33 (.sel (B .lt (v 30) (l 65)) (B .or (B .lt (v 47) (v 32)) (B .and (B .eq (v 32) (v 47)) (B .and (v 31) (l 1)))) (l 0))).run 1 y7 = y8
  have y8_33 : (y8.v 33).toNat = pup M (rk M E) := by rw [← ye8, set_same]; exact by unfold pup; rw [nv_sel (nv_lt' (nvv y7_30) (nv_lit _ (by norm_num))), nv_or01 (nv_lt' (nvv y7_47) (nvv y7_32)) (nv_and01 (nv_eq (nvv y7_32) (nvv y7_47)) (nv_and_one (nvv y7_31)) ite_le1 (Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num)))) ite_le1 (le1_mul ite_le1 (Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num)))), nv_lit _ (by norm_num)]
  have y8_31 : (y8.v 31).toNat = M / 2 ^ rk M E := by rw [← ye8, set_other _ _ (by decide)]; exact y7_31
  have y8_29 : (y8.v 29).toNat = rp M E := by rw [← ye8, set_other _ _ (by decide)]; exact y7_29
  generalize ye9 : (Stm.set 48 (B .add (B .add (B .mul (B .sub (v 29) (l 149)) (l 8388608)) (v 31)) (v 33))).run 1 y8 = y9
  have y9_48 : (y9.v 48).toNat = (rp M E - 149) * 8388608 + M / 2 ^ rk M E + pup M (rk M E) := by rw [← ye9, set_same]; exact nv_add (nv_add (nv_mul (nv_sub (nvv y8_29) (nv_lit _ (by norm_num)) (by unfold rp; omega)) (nv_lit _ (by norm_num)) (by omega)) (nvv y8_31) (by have := Nat.div_le_self M (2 ^ rk M E); omega)) (nvv y8_33) (by have := Nat.div_le_self M (2 ^ rk M E); have := pup_le M (rk M E); omega)
  generalize ye10 : (Stm.set 34 (.sel (B .lt (v 48) (l 2139095041)) (v 48) (l 2139095040))).run 1 y9 = yf
  have y10_34 : (yf.v 34).toNat = min ((rp M E - 149) * 8388608 + M / 2 ^ rk M E + pup M (rk M E)) 2139095040 := by rw [← ye10, set_same]; exact by rw [nv_sel (nv_lt' (nvv y9_48) (nv_lit _ (by norm_num))), nvv y9_48, nv_lit _ (by norm_num)]; exact min_sel _
  rw [y10_34]; exact rz_eq M E hM1 hM2 hE1

theorem roundU_spec (s : S) (M E : ℕ) (hm : (s.v 18).toNat = M) (he : (s.v 19).toNat = E) (hM1 : 2 ^ 60 ≤ M) (hM2 : M < 2 ^ 62)
    (hE1 : Bs ≤ E + 298) (hE2 : E < 2 ^ 30) :
    (((round 18 19 35 37 38 39 40 41 42).run 1 s).v 42).toNat = One.F32.rz (One.F32.zOf (M, E)) := by
  have h18 := hm; have h19 := he
  have g := lg_le M
  have hr := rp_le M E hE2
  have hk := rk_ge M E
  simp only [round, sq, run_seq]
  generalize ye1 : (Stm.set 35 (B .sub (B .add (v 19) (l 298)) (l Bs))).run 1 s = y1
  have y1_35 : (y1.v 35).toNat = rc E := by rw [← ye1, set_same]; exact nv_sub (nv_add (nvv h19) (nv_lit _ (by norm_num)) (by omega)) (nv_lit _ (by unfold Bs; norm_num)) (by unfold Bs at *; omega)
  have y1_18 : (y1.v 18).toNat = M := by rw [← ye1, set_other _ _ (by decide)]; exact h18
  generalize ye2 : (Stm.set 46 (B .add (.sel (B .lt (v 18) (l (2 ^ 61))) (l 60) (l 61)) (v 35))).run 1 y1 = y2
  have y2_46 : (y2.v 46).toNat = lg M + rc E := by rw [← ye2, set_same]; exact nv_add (nv_lg (nvv y1_18)) (nvv y1_35) (by unfold rc; omega)
  have y2_35 : (y2.v 35).toNat = rc E := by rw [← ye2, set_other _ _ (by decide)]; exact y1_35
  have y2_18 : (y2.v 18).toNat = M := by rw [← ye2, set_other _ _ (by decide)]; exact y1_18
  generalize ye3 : (Stm.set 37 (.sel (B .lt (v 46) (l 172)) (l 149) (B .sub (v 46) (l 23)))).run 1 y2 = y3
  have y3_37 : (y3.v 37).toNat = rp M E := by rw [← ye3, set_same]; exact by rw [nv_sel (nv_lt' (nvv y2_46) (nv_lit _ (by norm_num))), nv_sub (nvv y2_46) (nv_lit _ (by norm_num)) (by omega), nv_lit _ (by norm_num)]; unfold rp; split_ifs <;> omega
  have y3_35 : (y3.v 35).toNat = rc E := by rw [← ye3, set_other _ _ (by decide)]; exact y2_35
  have y3_18 : (y3.v 18).toNat = M := by rw [← ye3, set_other _ _ (by decide)]; exact y2_18
  generalize ye4 : (Stm.set 38 (B .sub (v 37) (v 35))).run 1 y3 = y4
  have y4_38 : (y4.v 38).toNat = rk M E := by rw [← ye4, set_same]; exact nv_sub (nvv y3_37) (nvv y3_35) (by unfold rp; omega)
  have y4_37 : (y4.v 37).toNat = rp M E := by rw [← ye4, set_other _ _ (by decide)]; exact y3_37
  have y4_18 : (y4.v 18).toNat = M := by rw [← ye4, set_other _ _ (by decide)]; exact y3_18
  generalize ye5 : (Stm.set 39 (B .shr (v 18) (v 38))).run 1 y4 = y5
  have y5_39 : (y5.v 39).toNat = M / 2 ^ rk M E := by rw [← ye5, set_same]; exact nv_shr (nvv y4_18) (nvv y4_38)
  have y5_38 : (y5.v 38).toNat = rk M E := by rw [← ye5, set_other _ _ (by decide)]; exact y4_38
  have y5_37 : (y5.v 37).toNat = rp M E := by rw [← ye5, set_other _ _ (by decide)]; exact y4_37
  have y5_18 : (y5.v 18).toNat = M := by rw [← ye5, set_other _ _ (by decide)]; exact y4_18
  generalize ye6 : (Stm.set 40 (B .and (v 18) (B .sub (B .shl (l 1) (v 38)) (l 1)))).run 1 y5 = y6
  have y6_40 : (y6.v 40).toNat = M % 2 ^ rk M E := by rw [← ye6, set_same]; exact nv_rmask (nvv y5_18) (nvv y5_38)
  have y6_39 : (y6.v 39).toNat = M / 2 ^ rk M E := by rw [← ye6, set_other _ _ (by decide)]; exact y5_39
  have y6_38 : (y6.v 38).toNat = rk M E := by rw [← ye6, set_other _ _ (by decide)]; exact y5_38
  have y6_37 : (y6.v 37).toNat = rp M E := by rw [← ye6, set_other _ _ (by decide)]; exact y5_37
  generalize ye7 : (Stm.set 47 (B .shl (l 1) (B .sub (v 38) (l 1)))).run 1 y6 = y7
  have y7_47 : (y7.v 47).toNat = 1 * 2 ^ (rk M E - 1) % 2 ^ 64 := by rw [← ye7, set_same]; exact nv_shl' (nv_lit _ (by norm_num)) (nv_sub (nvv y6_38) (nv_lit _ (by norm_num)) (by omega))
  have y7_40 : (y7.v 40).toNat = M % 2 ^ rk M E := by rw [← ye7, set_other _ _ (by decide)]; exact y6_40
  have y7_39 : (y7.v 39).toNat = M / 2 ^ rk M E := by rw [← ye7, set_other _ _ (by decide)]; exact y6_39
  have y7_38 : (y7.v 38).toNat = rk M E := by rw [← ye7, set_other _ _ (by decide)]; exact y6_38
  have y7_37 : (y7.v 37).toNat = rp M E := by rw [← ye7, set_other _ _ (by decide)]; exact y6_37
  generalize ye8 : (Stm.set 41 (.sel (B .lt (v 38) (l 65)) (B .or (B .lt (v 47) (v 40)) (B .and (B .eq (v 40) (v 47)) (B .and (v 39) (l 1)))) (l 0))).run 1 y7 = y8
  have y8_41 : (y8.v 41).toNat = pup M (rk M E) := by rw [← ye8, set_same]; exact by unfold pup; rw [nv_sel (nv_lt' (nvv y7_38) (nv_lit _ (by norm_num))), nv_or01 (nv_lt' (nvv y7_47) (nvv y7_40)) (nv_and01 (nv_eq (nvv y7_40) (nvv y7_47)) (nv_and_one (nvv y7_39)) ite_le1 (Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num)))) ite_le1 (le1_mul ite_le1 (Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num)))), nv_lit _ (by norm_num)]
  have y8_39 : (y8.v 39).toNat = M / 2 ^ rk M E := by rw [← ye8, set_other _ _ (by decide)]; exact y7_39
  have y8_37 : (y8.v 37).toNat = rp M E := by rw [← ye8, set_other _ _ (by decide)]; exact y7_37
  generalize ye9 : (Stm.set 48 (B .add (B .add (B .mul (B .sub (v 37) (l 149)) (l 8388608)) (v 39)) (v 41))).run 1 y8 = y9
  have y9_48 : (y9.v 48).toNat = (rp M E - 149) * 8388608 + M / 2 ^ rk M E + pup M (rk M E) := by rw [← ye9, set_same]; exact nv_add (nv_add (nv_mul (nv_sub (nvv y8_37) (nv_lit _ (by norm_num)) (by unfold rp; omega)) (nv_lit _ (by norm_num)) (by omega)) (nvv y8_39) (by have := Nat.div_le_self M (2 ^ rk M E); omega)) (nvv y8_41) (by have := Nat.div_le_self M (2 ^ rk M E); have := pup_le M (rk M E); omega)
  generalize ye10 : (Stm.set 42 (.sel (B .lt (v 48) (l 2139095041)) (v 48) (l 2139095040))).run 1 y9 = yf
  have y10_42 : (yf.v 42).toNat = min ((rp M E - 149) * 8388608 + M / 2 ^ rk M E + pup M (rk M E)) 2139095040 := by rw [← ye10, set_same]; exact by rw [nv_sel (nv_lt' (nvv y9_48) (nv_lit _ (by norm_num))), nvv y9_48, nv_lit _ (by norm_num)]; exact min_sel _
  rw [y10_42]; exact rz_eq M E hM1 hM2 hE1

end One.G.EX
