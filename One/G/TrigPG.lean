import One.G.TrigPF

/-!
# The sin/cos program: the two ends (`ends`) and the two roundings (`round 80 85 95`, `round 81 105 115`)
-/

set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

namespace One.G.TRP
open One One.F32

theorem nv_sel_eq {s : S} {c a b : Exp} {C A B' : ℕ} (hc : nv s c = C) (ha : nv s a = A) (hb : nv s b = B') :
    nv s (.sel c a b) = if C ≠ 0 then A else B' := by rw [nv_sel hc, ha, hb]

theorem nv_rmask {s : S} {a ke : Exp} {A K : ℕ} (ha : nv s a = A) (hk : nv s ke = K) :
    nv s (B .and a (B .sub (B .shl (l 1) ke) (l 1))) = A % 2 ^ K := by
  unfold nv at *; simp only [B, l, Exp.run, Op.run]
  rw [run_mask (by norm_num), tn_mask, ha, hk]

theorem mul_le1 {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) : a * b ≤ 1 :=
  calc a * b ≤ 1 * 1 := Nat.mul_le_mul ha hb
    _ = 1 := rfl

theorem bs_le (k : ℕ) (p : ℕ × ℕ) : (bsS k p).1 ≤ p.1 + k ∧ (bsS k p).2 ≤ p.2 := by
  unfold bsS; split_ifs
  · exact ⟨le_rfl, Nat.div_le_self _ _⟩
  · exact ⟨by omega, le_rfl⟩

theorem t3_bd (mv c : ℕ) (hm : mv < 2 ^ 64) (hc2 : c ≤ 400) : 149 ≤ t3F mv c ∧ t3F mv c ≤ 463 := by
  have := (bsAll_log mv hm).2; rw [(bsAll_log mv hm).1] at this
  unfold t3F; rw [max01]; split_ifs <;> omega

theorem w5_shl (mv c : ℕ) (hm : mv < 2 ^ 64) (hc1 : 23 ≤ c) (h : t3F mv c < c) : mv * 2 ^ (c - t3F mv c) < 2 ^ 24 := by
  have hL2 : mv < 2 ^ (Nat.log 2 mv + 1) := Nat.lt_pow_succ_log_self (by norm_num) mv
  have ht : Nat.log 2 mv + c - 23 ≤ t3F mv c := le_max_right _ _
  calc mv * 2 ^ (c - t3F mv c) < 2 ^ (Nat.log 2 mv + 1) * 2 ^ (c - t3F mv c) := Nat.mul_lt_mul_of_pos_right hL2 (by positivity)
    _ = 2 ^ (Nat.log 2 mv + 1 + (c - t3F mv c)) := by rw [← pow_add]
    _ ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem w5_lt (mv c : ℕ) (hm : mv < 2 ^ 64) (hc1 : 23 ≤ c) (hc2 : c ≤ 400) : w5F mv c < 2 ^ 25 := by
  have hb := t3_bd mv c hm hc2
  unfold w5F; split_ifs with h
  · exact lt_of_lt_of_le (w5_shl mv c hm hc1 h) (by norm_num)
  · have hw : w4F mv c = t3F mv c - c := by unfold w4F; omega
    rw [hw, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    have hL2 : mv < 2 ^ (Nat.log 2 mv + 1) := Nat.lt_pow_succ_log_self (by norm_num) mv
    have ht : Nat.log 2 mv + c - 23 ≤ t3F mv c := le_max_right _ _
    exact lt_of_lt_of_le hL2 (Nat.pow_le_pow_right (by norm_num) (by omega))

/-! ## The two ends -/

def eIn (Rl Ru er cf G1 G2 : ℕ) : List (ℕ × ℕ) := [(60, Rl), (61, Ru), (62, er), (70, cf), (71, G1), (72, G2)]
def eOut (Rl Ru er cf G1 G2 : ℕ) : List (ℕ × ℕ) :=
  [(80, sel01 cf (2 ^ 63 - (G2 + 1) / 2 ^ 1) (Rl - (Rl * G2 / 2 ^ 64 + 1))), (81, sel01 cf (2 ^ 63 - G1 / 2 ^ 1) (Ru - Ru * G1 / 2 ^ 64)),
   (82, sel01 cf 235 (298 - er))]

theorem ends_eq : ends = sq [
  mul128 (v 60) (v 72) 83 79,
  mul128 (v 61) (v 71) 84 79,
  .set 80 (.sel (v 70) (B .sub (l (2 ^ 63)) (B .shr (B .add (v 72) (l 1)) (l 1))) (tsub (v 60) (B .add (v 83) (l 1)))),
  .set 81 (.sel (v 70) (B .sub (l (2 ^ 63)) (B .shr (v 71) (l 1))) (tsub (v 61) (v 84))),
  .set 82 (.sel (v 70) (l 235) (B .sub (l 298) (v 62)))] := rfl

theorem ends_spec (s : S) (Rl Ru er cf G1 G2 : ℕ) (hRl : Rl < 2 ^ 64) (hRu : Ru < 2 ^ 64) (her : er ≤ 298)
    (hG1 : G1 < 2 ^ 64) (hG2' : G2 ≤ 2 ^ 63 + 2) (h : KL s (eIn Rl Ru er cf G1 G2)) : KL (ends.run 1 s) (eOut Rl Ru er cf G1 G2) := by
  have hG2 : G2 < 2 ^ 64 := by omega
  have H := kl_know h
  unfold eIn at H
  let Q := fun t => KL t (eOut Rl Ru er cf G1 G2)
  rw [ends_eq]
  refine sq_blk (P := Q) (mul128_spec (v 60) (v 72) 83 79 H (fun H' hg => kg H' 60 ((hg 60 (by norm_num)).trans rfl))
    (fun H' hg => kg H' 72 ((hg 72 (by norm_num)).trans rfl)) hRl hG2 (by norm_num) (by norm_num) (by norm_num)) fun s H => ?_
  refine sq_blk (P := Q) (mul128_spec (v 61) (v 71) 84 79 H (fun H' hg => kg H' 61 ((hg 61 (by norm_num)).trans rfl))
    (fun H' hg => kg H' 71 ((hg 71 (by norm_num)).trans rfl)) hRu hG1 (by norm_num) (by norm_num) (by norm_num)) fun s H => ?_
  have m1 := mul_hi_le Rl G2 hRl hG2
  refine sq_set (P := Q) H (nv_sel_eq (kg H 70 rfl) (nv_sub (nv_lit _ (by norm_num)) (nv_shr (nv_add (kg H 72 rfl)
    (nv_lit _ (by norm_num)) (by omega)) (nv_lit _ (by norm_num))) (by omega)) (nv_tsub (kg H 60 rfl) (nv_add (kg H 83 rfl)
    (nv_lit _ (by norm_num)) (by omega)))) fun s H => ?_
  refine sq_set (P := Q) H (nv_sel_eq (kg H 70 rfl) (nv_sub (nv_lit _ (by norm_num)) (nv_shr (kg H 71 rfl) (nv_lit _ (by norm_num)))
    (by omega)) (nv_tsub (kg H 61 rfl) (kg H 84 rfl))) fun s H => ?_
  refine sq_set1 (P := Q) H (nv_sel_eq (kg H 70 rfl) (nv_lit _ (by norm_num)) (nv_sub (nv_lit _ (by norm_num)) (kg H 62 rfl) her))
    fun s H => ?_
  exact ⟨kg H 80 rfl, kg H 81 rfl, kg H 82 rfl, trivial⟩

/-! ## `round 80 85 95` -/

def grp85 (k : ℕ) : Stm := sq [
    .set 87 (B .lt (l (2 ^ k - 1)) (v 86)),
    .set 86 (.sel (v 87) (B .shr (v 86) (l k)) (v 86)),
    .set 85 (.sel (v 87) (B .add (v 85) (l k)) (v 85))]

theorem round85_eq : round 80 85 95 = sq [
  .set 85 (l 0), .set 86 (v 80),
  sq [grp85 32, grp85 16, grp85 8, grp85 4, grp85 2, grp85 1],
  .set 88 (B .sub (B .add (v 85) (v 82)) (l 23)),
  .set 88 (.sel (B .lt (v 88) (l 149)) (l 149) (v 88)),
  .set 89 (B .sub (v 88) (v 82)),
  .set 90 (.sel (B .lt (v 88) (v 82)) (B .shl (v 80) (B .sub (v 82) (v 88))) (B .shr (v 80) (v 89))),
  .set 91 (.sel (B .lt (v 88) (v 82)) (l 0) (B .and (v 80) (B .sub (B .shl (l 1) (v 89)) (l 1)))),
  .set 92 (B .shl (l 1) (B .sub (v 89) (l 1))),
  .set 93 (B .and (B .and (B .lt (v 88) (B .add (v 82) (l 65))) (B .lt (v 82) (v 88)))
    (B .or (B .lt (v 92) (v 91)) (B .and (B .eq (v 91) (v 92)) (B .and (v 90) (l 1))))),
  .set 94 (B .add (B .add (B .mul (B .sub (v 88) (l 149)) (l 8388608)) (v 90)) (v 93)),
  .set 95 (.sel (B .eq (v 80) (l 0)) (l 0) (.sel (B .lt (v 94) (l 2139095041)) (v 94) (l 2139095040)))] := rfl

theorem grp85_spec (k : ℕ) (hk : k ≤ 32) (s : S) (p : ℕ × ℕ) (mv c : ℕ) (hp1 : p.1 + k < 2 ^ 64) (hp2 : p.2 < 2 ^ 64)
    (h : KL s [(85, p.1), (86, p.2), (80, mv), (82, c)]) :
    KL ((grp85 k).run 1 s) [(85, (bsS k p).1), (86, (bsS k p).2), (80, mv), (82, c)] := by
  have H := kl_know h
  have hk2 : 2 ^ k - 1 < 2 ^ 64 := by
    have : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hk3 : k < 2 ^ 64 := by omega
  let Q := fun t => KL t [(85, (bsS k p).1), (86, (bsS k p).2), (80, mv), (82, c)]
  unfold grp85
  refine sq_set (P := Q) H (nv_lt' (nv_lit _ hk2) (kg H 86 rfl)) fun s H => ?_
  refine sq_set (P := Q) (V := (bsS k p).2) H (nv_eqv (nv_sel_eq (kg H 87 rfl) (nv_shr (kg H 86 rfl) (nv_lit _ hk3)) (kg H 86 rfl))
    (by by_cases hc : 2 ^ k - 1 < p.2 <;> simp [bsS, hc])) fun s H => ?_
  refine sq_set1 (P := Q) (V := (bsS k p).1) H (nv_eqv (nv_sel_eq (kg H 87 rfl) (nv_add (kg H 85 rfl) (nv_lit _ hk3) hp1)
    (kg H 85 rfl)) (by by_cases hc : 2 ^ k - 1 < p.2 <;> simp [bsS, hc])) fun s H => ?_
  exact ⟨kg H 85 rfl, kg H 86 rfl, kg H 80 rfl, kg H 82 rfl, trivial⟩

theorem round85_spec (s : S) (mv c : ℕ) (hm : mv < 2 ^ 64) (hc1 : 23 ≤ c) (hc2 : c ≤ 400)
    (h : KL s [(80, mv), (82, c)]) : KL ((round 80 85 95).run 1 s) [(95, F32.rz (mv * 2 ^ c))] := by
  have H := kl_know h
  have hlog := bsAll_log mv hm
  let Q := fun t => KL t [(95, F32.rz (mv * 2 ^ c))]
  rw [round85_eq]
  refine sq_set (P := Q) H (nv_lit _ (by norm_num)) fun s H => ?_
  refine sq_set (P := Q) H (kg H 80 rfl) fun s H => ?_
  have g0 : KL s [(85, (0, mv).1), (86, (0, mv).2), (80, mv), (82, c)] :=
    ⟨kg H 85 rfl, kg H 86 rfl, kg H 80 rfl, kg H 82 rfl, trivial⟩
  have b1 := bs_le 32 (0, mv); have b2 := bs_le 16 (bsS 32 (0, mv)); have b3 := bs_le 8 (bsS 16 (bsS 32 (0, mv)))
  have b4 := bs_le 4 (bsS 8 (bsS 16 (bsS 32 (0, mv)))); have b5 := bs_le 2 (bsS 4 (bsS 8 (bsS 16 (bsS 32 (0, mv)))))
  simp only at b1
  have g1 := grp85_spec 32 (by norm_num) _ _ mv c (by simp) (by simpa using hm) g0
  have g2 := grp85_spec 16 (by norm_num) _ _ mv c (by omega) (by omega) g1
  have g3 := grp85_spec 8 (by norm_num) _ _ mv c (by omega) (by omega) g2
  have g4 := grp85_spec 4 (by norm_num) _ _ mv c (by omega) (by omega) g3
  have g5 := grp85_spec 2 (by norm_num) _ _ mv c (by omega) (by omega) g4
  have g6 := grp85_spec 1 (by norm_num) _ _ mv c (by omega) (by omega) g5
  refine sq_blk (P := Q) (show Know ((sq [grp85 32, grp85 16, grp85 8, grp85 4, grp85 2, grp85 1]).run 1 s) _ from
    kl_know (by simpa [sq, Stm.run] using g6)) fun s H => ?_
  rw [show bsS 1 (bsS 2 (bsS 4 (bsS 8 (bsS 16 (bsS 32 (0, mv)))))) = bsAll mv from rfl] at H
  have hL := hlog.2
  rw [hlog.1] at H hL
  have hL1 := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) mv
  refine sq_set (P := Q) H (nv_sub (nv_add (kg H 85 rfl) (kg H 82 rfl) (by omega)) (nv_lit _ (by norm_num)) (by omega))
    fun s H => ?_
  refine sq_set (P := Q) (V := t3F mv c) H (nv_eqv (nv_sel_eq (nv_lt' (kg H 88 rfl) (nv_lit _ (by norm_num)))
    (nv_lit _ (by norm_num)) (kg H 88 rfl)) (sel149 _)) fun s H => ?_
  have ht3 := t3_bd mv c hm hc2
  refine sq_set (P := Q) (V := w4F mv c) H (nv_sub_wrap (kg H 88 rfl) (kg H 82 rfl)) fun s H => ?_
  refine sq_set (P := Q) (V := w5F mv c) H ?_ fun s H => ?_
  · rw [nv_sel (nv_lt' (kg H 88 rfl) (kg H 82 rfl))]; unfold w5F
    by_cases hc : t3F mv c < c
    · rw [if_pos (by simp [hc]), if_pos hc]
      exact nv_shl (kg H 80 rfl) (nv_sub (kg H 82 rfl) (kg H 88 rfl) (by omega)) ((w5_shl mv c hm hc1 hc).trans (by norm_num))
    · rw [if_neg (by simp [hc]), if_neg hc]
      exact nv_shr (kg H 80 rfl) (kg H 89 rfl)
  refine sq_set (P := Q) (V := w6F mv c) H ?_ fun s H => ?_
  · rw [nv_sel (nv_lt' (kg H 88 rfl) (kg H 82 rfl))]; unfold w6F
    by_cases hc : t3F mv c < c
    · rw [if_pos (by simp [hc]), if_pos hc]; exact nv_lit _ (by norm_num)
    · rw [if_neg (by simp [hc]), if_neg hc]
      exact nv_rmask (kg H 80 rfl) (kg H 89 rfl)
  refine sq_set (P := Q) (V := w7F mv c) H (nv_shlm (nv_lit _ (by norm_num)) (nv_sub_wrap (kg H 89 rfl) (nv_lit _ (by norm_num))))
    fun s H => ?_
  have h5 := w5_lt mv c hm hc1 hc2
  have h6 : w5F mv c % 2 ≤ 1 := by omega
  refine sq_set (P := Q) (V := w8F mv c) H (nv_and01 (nv_and01 (nv_lt' (kg H 88 rfl) (nv_add (kg H 82 rfl) (nv_lit _ (by norm_num))
    (by omega))) (nv_lt' (kg H 82 rfl) (kg H 88 rfl)) le1 le1) (nv_or01 (nv_lt' (kg H 92 rfl) (kg H 91 rfl))
    (nv_and01 (nv_eq (kg H 91 rfl) (kg H 92 rfl)) (nv_and_one (kg H 90 rfl)) le1 h6) le1 (mul_le1 le1 h6))
    (mul_le1 le1 le1) (max_le le1 (mul_le1 le1 h6))) fun s H => ?_
  have h8 : w8F mv c ≤ 1 := mul_le1 (mul_le1 le1 le1) (max_le le1 (mul_le1 le1 h6))
  refine sq_set (P := Q) (V := w9F mv c) H (nv_add (nv_add (nv_mul (nv_sub (kg H 88 rfl) (nv_lit _ (by norm_num)) ht3.1)
    (nv_lit _ (by norm_num)) (by omega)) (kg H 90 rfl) (by omega)) (kg H 93 rfl) (by omega)) fun s H => ?_
  refine sq_set1 (P := Q) (V := F32.rz (mv * 2 ^ c)) H (nv_eqv (nv_sel_eq (nv_eq (kg H 80 rfl) (nv_lit _ (by norm_num)))
    (nv_lit _ (by norm_num)) (nv_sel_eq (nv_lt' (kg H 94 rfl) (nv_lit _ (by norm_num))) (kg H 94 rfl) (nv_lit _ (by norm_num))))
    ?_) fun s H => ?_
  · rw [← rz_prog mv c hm hc1 hc2]; unfold resF
    by_cases h1 : mv = 0 <;> by_cases h2 : w9F mv c < 2139095041 <;> simp [h1, h2]
  exact ⟨kg H 95 rfl, trivial⟩

/-! ## `round 81 105 115` -/

def grp105 (k : ℕ) : Stm := sq [
    .set 107 (B .lt (l (2 ^ k - 1)) (v 106)),
    .set 106 (.sel (v 107) (B .shr (v 106) (l k)) (v 106)),
    .set 105 (.sel (v 107) (B .add (v 105) (l k)) (v 105))]

theorem round105_eq : round 81 105 115 = sq [
  .set 105 (l 0), .set 106 (v 81),
  sq [grp105 32, grp105 16, grp105 8, grp105 4, grp105 2, grp105 1],
  .set 108 (B .sub (B .add (v 105) (v 82)) (l 23)),
  .set 108 (.sel (B .lt (v 108) (l 149)) (l 149) (v 108)),
  .set 109 (B .sub (v 108) (v 82)),
  .set 110 (.sel (B .lt (v 108) (v 82)) (B .shl (v 81) (B .sub (v 82) (v 108))) (B .shr (v 81) (v 109))),
  .set 111 (.sel (B .lt (v 108) (v 82)) (l 0) (B .and (v 81) (B .sub (B .shl (l 1) (v 109)) (l 1)))),
  .set 112 (B .shl (l 1) (B .sub (v 109) (l 1))),
  .set 113 (B .and (B .and (B .lt (v 108) (B .add (v 82) (l 65))) (B .lt (v 82) (v 108)))
    (B .or (B .lt (v 112) (v 111)) (B .and (B .eq (v 111) (v 112)) (B .and (v 110) (l 1))))),
  .set 114 (B .add (B .add (B .mul (B .sub (v 108) (l 149)) (l 8388608)) (v 110)) (v 113)),
  .set 115 (.sel (B .eq (v 81) (l 0)) (l 0) (.sel (B .lt (v 114) (l 2139095041)) (v 114) (l 2139095040)))] := rfl

theorem grp105_spec (k : ℕ) (hk : k ≤ 32) (s : S) (p : ℕ × ℕ) (mv c : ℕ) (hp1 : p.1 + k < 2 ^ 64) (hp2 : p.2 < 2 ^ 64)
    (h : KL s [(105, p.1), (106, p.2), (81, mv), (82, c)]) :
    KL ((grp105 k).run 1 s) [(105, (bsS k p).1), (106, (bsS k p).2), (81, mv), (82, c)] := by
  have H := kl_know h
  have hk2 : 2 ^ k - 1 < 2 ^ 64 := by
    have : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hk3 : k < 2 ^ 64 := by omega
  let Q := fun t => KL t [(105, (bsS k p).1), (106, (bsS k p).2), (81, mv), (82, c)]
  unfold grp105
  refine sq_set (P := Q) H (nv_lt' (nv_lit _ hk2) (kg H 106 rfl)) fun s H => ?_
  refine sq_set (P := Q) (V := (bsS k p).2) H (nv_eqv (nv_sel_eq (kg H 107 rfl) (nv_shr (kg H 106 rfl) (nv_lit _ hk3)) (kg H 106 rfl))
    (by by_cases hc : 2 ^ k - 1 < p.2 <;> simp [bsS, hc])) fun s H => ?_
  refine sq_set1 (P := Q) (V := (bsS k p).1) H (nv_eqv (nv_sel_eq (kg H 107 rfl) (nv_add (kg H 105 rfl) (nv_lit _ hk3) hp1)
    (kg H 105 rfl)) (by by_cases hc : 2 ^ k - 1 < p.2 <;> simp [bsS, hc])) fun s H => ?_
  exact ⟨kg H 105 rfl, kg H 106 rfl, kg H 81 rfl, kg H 82 rfl, trivial⟩

theorem round105_spec (s : S) (mv c : ℕ) (hm : mv < 2 ^ 64) (hc1 : 23 ≤ c) (hc2 : c ≤ 400)
    (h : KL s [(81, mv), (82, c)]) : KL ((round 81 105 115).run 1 s) [(115, F32.rz (mv * 2 ^ c))] := by
  have H := kl_know h
  have hlog := bsAll_log mv hm
  let Q := fun t => KL t [(115, F32.rz (mv * 2 ^ c))]
  rw [round105_eq]
  refine sq_set (P := Q) H (nv_lit _ (by norm_num)) fun s H => ?_
  refine sq_set (P := Q) H (kg H 81 rfl) fun s H => ?_
  have g0 : KL s [(105, (0, mv).1), (106, (0, mv).2), (81, mv), (82, c)] :=
    ⟨kg H 105 rfl, kg H 106 rfl, kg H 81 rfl, kg H 82 rfl, trivial⟩
  have b1 := bs_le 32 (0, mv); have b2 := bs_le 16 (bsS 32 (0, mv)); have b3 := bs_le 8 (bsS 16 (bsS 32 (0, mv)))
  have b4 := bs_le 4 (bsS 8 (bsS 16 (bsS 32 (0, mv)))); have b5 := bs_le 2 (bsS 4 (bsS 8 (bsS 16 (bsS 32 (0, mv)))))
  simp only at b1
  have g1 := grp105_spec 32 (by norm_num) _ _ mv c (by simp) (by simpa using hm) g0
  have g2 := grp105_spec 16 (by norm_num) _ _ mv c (by omega) (by omega) g1
  have g3 := grp105_spec 8 (by norm_num) _ _ mv c (by omega) (by omega) g2
  have g4 := grp105_spec 4 (by norm_num) _ _ mv c (by omega) (by omega) g3
  have g5 := grp105_spec 2 (by norm_num) _ _ mv c (by omega) (by omega) g4
  have g6 := grp105_spec 1 (by norm_num) _ _ mv c (by omega) (by omega) g5
  refine sq_blk (P := Q) (show Know ((sq [grp105 32, grp105 16, grp105 8, grp105 4, grp105 2, grp105 1]).run 1 s) _ from
    kl_know (by simpa [sq, Stm.run] using g6)) fun s H => ?_
  rw [show bsS 1 (bsS 2 (bsS 4 (bsS 8 (bsS 16 (bsS 32 (0, mv)))))) = bsAll mv from rfl] at H
  have hL := hlog.2
  rw [hlog.1] at H hL
  have hL1 := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) mv
  refine sq_set (P := Q) H (nv_sub (nv_add (kg H 105 rfl) (kg H 82 rfl) (by omega)) (nv_lit _ (by norm_num)) (by omega))
    fun s H => ?_
  refine sq_set (P := Q) (V := t3F mv c) H (nv_eqv (nv_sel_eq (nv_lt' (kg H 108 rfl) (nv_lit _ (by norm_num)))
    (nv_lit _ (by norm_num)) (kg H 108 rfl)) (sel149 _)) fun s H => ?_
  have ht3 := t3_bd mv c hm hc2
  refine sq_set (P := Q) (V := w4F mv c) H (nv_sub_wrap (kg H 108 rfl) (kg H 82 rfl)) fun s H => ?_
  refine sq_set (P := Q) (V := w5F mv c) H ?_ fun s H => ?_
  · rw [nv_sel (nv_lt' (kg H 108 rfl) (kg H 82 rfl))]; unfold w5F
    by_cases hc : t3F mv c < c
    · rw [if_pos (by simp [hc]), if_pos hc]
      exact nv_shl (kg H 81 rfl) (nv_sub (kg H 82 rfl) (kg H 108 rfl) (by omega)) ((w5_shl mv c hm hc1 hc).trans (by norm_num))
    · rw [if_neg (by simp [hc]), if_neg hc]
      exact nv_shr (kg H 81 rfl) (kg H 109 rfl)
  refine sq_set (P := Q) (V := w6F mv c) H ?_ fun s H => ?_
  · rw [nv_sel (nv_lt' (kg H 108 rfl) (kg H 82 rfl))]; unfold w6F
    by_cases hc : t3F mv c < c
    · rw [if_pos (by simp [hc]), if_pos hc]; exact nv_lit _ (by norm_num)
    · rw [if_neg (by simp [hc]), if_neg hc]
      exact nv_rmask (kg H 81 rfl) (kg H 109 rfl)
  refine sq_set (P := Q) (V := w7F mv c) H (nv_shlm (nv_lit _ (by norm_num)) (nv_sub_wrap (kg H 109 rfl) (nv_lit _ (by norm_num))))
    fun s H => ?_
  have h5 := w5_lt mv c hm hc1 hc2
  have h6 : w5F mv c % 2 ≤ 1 := by omega
  refine sq_set (P := Q) (V := w8F mv c) H (nv_and01 (nv_and01 (nv_lt' (kg H 108 rfl) (nv_add (kg H 82 rfl) (nv_lit _ (by norm_num))
    (by omega))) (nv_lt' (kg H 82 rfl) (kg H 108 rfl)) le1 le1) (nv_or01 (nv_lt' (kg H 112 rfl) (kg H 111 rfl))
    (nv_and01 (nv_eq (kg H 111 rfl) (kg H 112 rfl)) (nv_and_one (kg H 110 rfl)) le1 h6) le1 (mul_le1 le1 h6))
    (mul_le1 le1 le1) (max_le le1 (mul_le1 le1 h6))) fun s H => ?_
  have h8 : w8F mv c ≤ 1 := mul_le1 (mul_le1 le1 le1) (max_le le1 (mul_le1 le1 h6))
  refine sq_set (P := Q) (V := w9F mv c) H (nv_add (nv_add (nv_mul (nv_sub (kg H 108 rfl) (nv_lit _ (by norm_num)) ht3.1)
    (nv_lit _ (by norm_num)) (by omega)) (kg H 110 rfl) (by omega)) (kg H 113 rfl) (by omega)) fun s H => ?_
  refine sq_set1 (P := Q) (V := F32.rz (mv * 2 ^ c)) H (nv_eqv (nv_sel_eq (nv_eq (kg H 81 rfl) (nv_lit _ (by norm_num)))
    (nv_lit _ (by norm_num)) (nv_sel_eq (nv_lt' (kg H 114 rfl) (nv_lit _ (by norm_num))) (kg H 114 rfl) (nv_lit _ (by norm_num))))
    ?_) fun s H => ?_
  · rw [← rz_prog mv c hm hc1 hc2]; unfold resF
    by_cases h1 : mv = 0 <;> by_cases h2 : w9F mv c < 2139095041 <;> simp [h1, h2]
  exact ⟨kg H 115 rfl, trivial⟩

end One.G.TRP
