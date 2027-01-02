import One.G.MeanRight
import One.G.SoftProg
import One.G.SoftMath

/-!
# (b) The program of the weight gives `One.F32.DivDef`

`div_right`: for every x, y (two steps: x 0 = e, y 0 = t_hi, x 1 = t_lo, y 1 = m), the answer of `progW` in words of 64 bits
is the w of `DivDef (x 0) (y 0 ++ x 1) (y 1)`.
-/

set_option linter.all false
set_option exponentiation.threshold 3000
set_option maxRecDepth 100000

namespace One.G.SM
open One One.G.MN

/-! ## the two steps -/

theorem steps2 (x y : ℕ → BitVec 32) :
    let S := (progW.stepsW x y 2 : State 64)
    S.v 40 = (x 0).setWidth 64 ∧ S.v 41 = (y 0).setWidth 64 ∧ S.v 42 = (x 1).setWidth 64 ∧ S.v 39 = (y 1).setWidth 64 := by
  have hS : (progW.stepsW x y 2 : State 64) = progW.stepW (x 1) (y 1) (progW.stepW (x 0) (y 0) (State.start : State 64)) := rfl
  intro S; rw [show S = _ from hS]
  simp only [Prog.stepW, progW, bodyW, MN.sq, Stm.run, Exp.run, v, l, State.setV, State.start, Function.update, Op.run]
  simp (config := { decide := true })

/-! ## ten more bits, six times -/

theorem rnd_run (N : ℕ) (s : State 64) {T q r : ℕ} (hT : (s.v 45).toNat = T) (hT1 : 2 ^ 52 ≤ T) (hT2 : T < 2 ^ 53)
    (hq : (s.v 51).toNat = q) (hr : (s.v 52).toNat = r) (hrT : r < T) (hq2 : q < 2 ^ 53) :
    ∃ s', rnd.run N s = s' ∧ s'.w = s.w ∧ (∀ j, j ≠ 51 → j ≠ 52 → s'.v j = s.v j) ∧
      (s'.v 51).toNat = q * 2 ^ 10 + r * 2 ^ 10 / T ∧ (s'.v 52).toNat = r * 2 ^ 10 % T := by
  have hTp : 0 < T := lt_of_lt_of_le (by norm_num) hT1
  unfold rnd; simp only [run_seq]
  have gT : ((v 45).run N s).toNat = T := by rw [ev_var]; exact hT
  have g51 : ((v 51).run N s).toNat = q := by rw [ev_var]; exact hq
  have g52 : ((v 52).run N s).toNat = r := by rw [ev_var]; exact hr
  have r10 : r * 2 ^ 10 < 2 ^ 64 := by
    calc r * 2 ^ 10 < 2 ^ 53 * 2 ^ 10 := Nat.mul_lt_mul_of_pos_right (lt_trans hrT hT2) (by positivity)
      _ ≤ 2 ^ 64 := by norm_num
  have hd : r * 2 ^ 10 / T < 2 ^ 10 := by
    rw [Nat.div_lt_iff_lt_mul hTp, mul_comm (2 ^ 10)]; exact Nat.mul_lt_mul_of_pos_right hrT (by positivity)
  obtain ⟨s1, r1, v1, o1, w1⟩ := One.run_set N 51 (B .add (B .shl (v 51) (l 10)) (B .div (B .shl (v 52) (l 10)) (v 45))) s
  rw [r1]
  have h51 : (s1.v 51).toNat = q * 2 ^ 10 + r * 2 ^ 10 / T := by
    rw [v1]
    have c1 := ev_shl g51 (ev_lit 10 (by norm_num)) (by
      calc q * 2 ^ 10 < 2 ^ 53 * 2 ^ 10 := Nat.mul_lt_mul_of_pos_right hq2 (by positivity)
        _ ≤ 2 ^ 64 := by norm_num)
    have c2 := ev_div (ev_shl g52 (ev_lit 10 (by norm_num)) r10) gT
    exact ev_add c1 c2 (by
      calc q * 2 ^ 10 + r * 2 ^ 10 / T < 2 ^ 53 * 2 ^ 10 + 2 ^ 10 := by
            have := Nat.mul_lt_mul_of_pos_right hq2 (show 0 < 2 ^ 10 by positivity); omega
        _ ≤ 2 ^ 64 := by norm_num)
  have gT1 : ((v 45).run N s1).toNat = T := by rw [ev_var, o1 45 (by decide)]; exact hT
  have g52' : ((v 52).run N s1).toNat = r := by rw [ev_var, o1 52 (by decide)]; exact hr
  obtain ⟨s2, r2, v2, o2, w2⟩ := One.run_set N 52 (B .mod (B .shl (v 52) (l 10)) (v 45)) s1
  refine ⟨s2, r2, by rw [w2, w1], fun j a b => by rw [o2 j b, o1 j a], by rw [o2 51 (by decide)]; exact h51, ?_⟩
  rw [v2]; exact ev_mod (ev_shl g52' (ev_lit 10 (by norm_num)) r10) gT1

theorem rounds_run (N : ℕ) {T : ℕ} (hT1 : 2 ^ 52 ≤ T) (hT2 : T < 2 ^ 53) :
    ∀ (k : ℕ) (s : State 64) (X : ℕ), (s.v 45).toNat = T → (s.v 51).toNat = X / T → (s.v 52).toNat = X % T → X * 2 ^ (10 * k) < 2 ^ 115 →
    ∃ s', (rounds k).run N s = s' ∧ s'.w = s.w ∧ (∀ j, j ≠ 51 → j ≠ 52 → s'.v j = s.v j) ∧
      (s'.v 51).toNat = X * 2 ^ (10 * k) / T ∧ (s'.v 52).toNat = X * 2 ^ (10 * k) % T := by
  have hTp : 0 < T := lt_of_lt_of_le (by norm_num) hT1
  intro k
  induction k with
  | zero => intro s X hT hq hr _; exact ⟨s, rfl, rfl, fun _ _ _ => rfl, by simpa using hq, by simpa using hr⟩
  | succ k ih =>
    intro s X hT hq hr hX
    have hX1 : X * 2 ^ 10 < 2 ^ 115 := by
      calc X * 2 ^ 10 ≤ X * 2 ^ (10 * (k + 1)) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ < 2 ^ 115 := hX
    have hq2 : X / T < 2 ^ 53 := by
      rw [Nat.div_lt_iff_lt_mul hTp]
      calc X < 2 ^ 105 := by
            by_contra hc; push_neg at hc
            have : 2 ^ 105 * 2 ^ 10 ≤ X * 2 ^ 10 := Nat.mul_le_mul_right _ hc
            norm_num at this hX1; omega
        _ = 2 ^ 53 * 2 ^ 52 := by norm_num
        _ ≤ 2 ^ 53 * T := Nat.mul_le_mul_left _ hT1
    obtain ⟨s1, r1, w1, o1, q1, m1⟩ := rnd_run N s hT hT1 hT2 hq hr (Nat.mod_lt _ hTp) hq2
    -- one round: X 2^10 = (X / T 2^10 + X % T 2^10 / T) T + X % T 2^10 % T
    have hXm : X * 2 ^ 10 = X % T * 2 ^ 10 + X / T * 2 ^ 10 * T := by
      conv_lhs => rw [← Nat.div_add_mod X T]
      ring
    have e1 : X / T * 2 ^ 10 + X % T * 2 ^ 10 / T = X * 2 ^ 10 / T := by
      rw [hXm, Nat.add_mul_div_right _ _ hTp, Nat.add_comm]
    have e2 : X % T * 2 ^ 10 % T = X * 2 ^ 10 % T := by
      rw [hXm, Nat.add_mul_mod_self_right]
    have hX' : X * 2 ^ 10 * 2 ^ (10 * k) < 2 ^ 115 := by
      rw [mul_assoc, ← pow_add]; rw [show 10 + 10 * k = 10 * (k + 1) by ring]; exact hX
    obtain ⟨s2, r2, w2, o2, q2, m2⟩ := ih s1 (X * 2 ^ 10) (by rw [o1 45 (by decide) (by decide)]; exact hT)
      (by rw [q1, e1]) (by rw [m1, e2]) hX'
    refine ⟨s2, ?_, by rw [w2, w1], fun j a b => by rw [o2 j a b, o1 j a b], ?_, ?_⟩
    · show (rounds k).run N (rnd.run N s) = s2; rw [r1, r2]
    · rw [q2, mul_assoc, ← pow_add, show 10 + 10 * k = 10 * (k + 1) by ring]
    · rw [m2, mul_assoc, ← pow_add, show 10 + 10 * k = 10 * (k + 1) by ring]

/-! ## choices -/

theorem sel_zero {N : ℕ} {s : State 64} {c a b : Exp} (hc : (c.run N s).toNat = 0) : (Exp.sel c a b).run N s = b.run N s := by
  have : c.run N s = 0 := BitVec.eq_of_toNat_eq (by rw [hc]; rfl)
  show (if c.run N s ≠ 0 then a.run N s else b.run N s) = _; rw [if_neg (not_not.2 this)]

theorem sel_nz {N : ℕ} {s : State 64} {c a b : Exp} (hc : (c.run N s).toNat ≠ 0) : (Exp.sel c a b).run N s = a.run N s := by
  have : c.run N s ≠ 0 := fun h => hc (by rw [h]; rfl)
  show (if c.run N s ≠ 0 then a.run N s else b.run N s) = _; rw [if_pos this]

/-! ## t, e, and the quotient -/

theorem stageU_run (N : ℕ) (s : State 64) {E TH TL : ℕ} (hE : (s.v 40).toNat = E) (hTH : (s.v 41).toNat = TH) (hTL : (s.v 42).toNat = TL)
    (hTH2 : TH < 2 ^ 32) (hTL2 : TL < 2 ^ 32) :
    ∃ s' A sE lg, stageU.run N s = s' ∧ s'.w = s.w ∧ (∀ j, j ≠ 24 → j ≠ 25 → j < 44 ∨ 52 < j → s'.v j = s.v j) ∧
      (s'.v 44).toNat = TH * 2 ^ 32 + TL ∧
      (s'.v 45).toNat = (TH * 2 ^ 32 + TL) % 2 ^ 52 + 2 ^ 52 ∧
      (1 ≤ (TH * 2 ^ 32 + TL) / 2 ^ 52 → (s'.v 46).toNat = (TH * 2 ^ 32 + TL) / 2 ^ 52 - 1) ∧
      (s'.v 48).toNat = A ∧ A = (if E / 2 ^ 23 ≠ 0 then E % 2 ^ 23 + 2 ^ 23 else E % 2 ^ 23) ∧
      (s'.v 49).toNat = sE ∧ sE = (if E / 2 ^ 23 ≠ 0 then E / 2 ^ 23 - 1 else 0) ∧
      (s'.v 25).toNat = lg ∧ (lg = 0 ∨ 2 ^ lg ≤ A) ∧ A < 2 ^ (lg + 1) ∧ lg ≤ 23 ∧
      (s'.v 51).toNat = A * 2 ^ (52 - lg) / ((TH * 2 ^ 32 + TL) % 2 ^ 52 + 2 ^ 52) ∧
      (s'.v 52).toNat = A * 2 ^ (52 - lg) % ((TH * 2 ^ 32 + TL) % 2 ^ 52 + 2 ^ 52) := by
  unfold stageU; simp only [MN.sq, run_seq]
  set tt := TH * 2 ^ 32 + TL with htt
  have tt64 : tt < 2 ^ 64 := by
    have : TH * 2 ^ 32 ≤ (2 ^ 32 - 1) * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
    norm_num at this ⊢ <;> omega
  obtain ⟨s1, r1, v1, o1, w1⟩ := One.run_set N 44 (B .or (B .shl (v 41) (l 32)) (v 42)) s
  rw [r1]
  have g41 : ((v 41).run N s).toNat = TH := by rw [ev_var]; exact hTH
  have g42 : ((v 42).run N s).toNat = TL := by rw [ev_var]; exact hTL
  have m41 : TH * 2 ^ 32 < 2 ^ 64 := by
    have : TH * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hTH2 (by positivity)
    norm_num at this ⊢ <;> omega
  have h44 : (s1.v 44).toNat = tt := by
    rw [v1, ev_or (ev_shl g41 (ev_lit 32 (by norm_num)) m41) g42, One.G.MN.or_low hTL2]
  have g44 : ∀ t : State 64, t.v 44 = s1.v 44 → ((v 44).run N t).toNat = tt := fun t h => by rw [ev_var, h, h44]
  obtain ⟨s2, r2, v2, o2, w2⟩ := One.run_set N 45 (B .or (B .and (v 44) (l (2 ^ 52 - 1))) (l (2 ^ 52))) s1
  rw [r2]
  have h45 : (s2.v 45).toNat = tt % 2 ^ 52 + 2 ^ 52 := by
    rw [v2, ev_or (ev_mask (g44 s1 rfl) 52) (ev_lit (2 ^ 52) (by norm_num)), One.G.MN.or_top (Nat.mod_lt _ (by positivity))]
  obtain ⟨s3, r3, v3, o3, w3⟩ := One.run_set N 46 (B .sub (B .shr (v 44) (l 52)) (l 1)) s2
  rw [r3]
  have h46 : 1 ≤ tt / 2 ^ 52 → (s3.v 46).toNat = tt / 2 ^ 52 - 1 := fun h => by
    rw [v3]; exact ev_sub (ev_shr (g44 s2 (o2 44 (by decide))) (ev_lit 52 (by norm_num))) (ev_lit 1 (by norm_num)) h
  have gE : ∀ t : State 64, t.v 40 = s.v 40 → ((v 40).run N t).toNat = E := fun t h => by rw [ev_var, h, hE]
  obtain ⟨s4, r4, v4, o4, w4⟩ := One.run_set N 47 (B .shr (v 40) (l 23)) s3
  rw [r4]
  have f4 : ∀ j, j < 44 ∨ 47 < j → s4.v j = s.v j := fun j h => by
    rw [o4 j (by omega), o3 j (by omega), o2 j (by omega), o1 j (by omega)]
  have h47 : (s4.v 47).toNat = E / 2 ^ 23 := by
    rw [v4]; exact ev_shr (gE s3 (by rw [o3 40 (by decide), o2 40 (by decide), o1 40 (by decide)])) (ev_lit 23 (by norm_num))
  have g47 : ((v 47).run N s4).toNat = E / 2 ^ 23 := by rw [ev_var]; exact h47
  have gE4 := gE s4 (f4 40 (by omega))
  obtain ⟨A, hA⟩ : ∃ A, A = (if E / 2 ^ 23 ≠ 0 then E % 2 ^ 23 + 2 ^ 23 else E % 2 ^ 23) := ⟨_, rfl⟩
  obtain ⟨s5, r5, v5, o5, w5⟩ := One.run_set N 48 (.sel (v 47) (B .or (B .and (v 40) (l (2 ^ 23 - 1))) (l (2 ^ 23))) (B .and (v 40) (l (2 ^ 23 - 1)))) s4
  rw [r5]
  have h48 : (s5.v 48).toNat = A := by
    rw [v5, One.sel_num g47 (ev_or (ev_mask gE4 23) (ev_lit (2 ^ 23) (by norm_num))) (ev_mask gE4 23), hA,
      One.G.MN.or_top (Nat.mod_lt _ (by positivity))]
  have A24 : A < 2 ^ 24 := by
    have := Nat.mod_lt E (show 0 < 2 ^ 23 by positivity)
    rw [hA]; split <;> omega
  obtain ⟨sE, hsE⟩ : ∃ sE, sE = (if E / 2 ^ 23 ≠ 0 then E / 2 ^ 23 - 1 else 0) := ⟨_, rfl⟩
  obtain ⟨s6, r6, v6, o6, w6⟩ := One.run_set N 49 (.sel (v 47) (B .sub (v 47) (l 1)) (l 0)) s5
  rw [r6]
  have g47' : ((v 47).run N s5).toNat = E / 2 ^ 23 := by rw [ev_var, o5 47 (by decide)]; exact h47
  have h49 : (s6.v 49).toNat = sE := by
    rw [v6, hsE]
    by_cases h0 : E / 2 ^ 23 = 0
    · rw [sel_zero (by rw [g47', h0]), if_neg (by simpa using h0)]; exact ev_lit 0 (by norm_num)
    · rw [sel_nz (by rw [g47']; exact h0), if_pos h0]; exact ev_sub g47' (ev_lit 1 (by norm_num)) (by omega)
  obtain ⟨s7, r7, v7, o7, w7⟩ := One.run_set N 24 (v 48) s6
  rw [r7]
  obtain ⟨s8, r8, v8, o8, w8⟩ := One.run_set N 25 (l 0) s7
  rw [r8]
  obtain ⟨s9, lg, r9, w9, o9, v9, l1, l2, l3⟩ := One.highest_run (by norm_num) N A 5 s8 0 (by norm_num)
    (by rw [o8 24 (by decide), v7, ev_var, o6 48 (by decide)]; exact h48) (by rw [v8]; exact ev_lit 0 (by norm_num)) (by norm_num) (Or.inl rfl)
    (by simpa using lt_of_lt_of_le A24 (by norm_num))
  rw [r9]
  have lg23 : lg ≤ 23 := by
    rcases l1 with h | h
    · omega
    · by_contra hc; have : 2 ^ 24 ≤ 2 ^ lg := Nat.pow_le_pow_right (by norm_num) (by omega); omega
  have f9 : ∀ j, j ≠ 24 → j ≠ 25 → s9.v j = s6.v j := fun j a b => by rw [o9 j b, o8 j b, o7 j a]
  have g48 : ((v 48).run N s9).toNat = A := by rw [ev_var, f9 48 (by decide) (by decide), o6 48 (by decide)]; exact h48
  have g25 : ((v 25).run N s9).toNat = lg := by rw [ev_var]; exact v9
  have hsub : ((B .sub (l 52) (v 25)).run N s9).toNat = 52 - lg := ev_sub (ev_lit 52 (by norm_num)) g25 (by omega)
  have A53 : A * 2 ^ (52 - lg) < 2 ^ 53 := by
    calc A * 2 ^ (52 - lg) < 2 ^ (lg + 1) * 2 ^ (52 - lg) := Nat.mul_lt_mul_of_pos_right l2 (by positivity)
      _ = 2 ^ 53 := by rw [← pow_add]; congr 1; omega
  obtain ⟨sa, ra, va, oa, wa⟩ := One.run_set N 50 (B .shl (v 48) (B .sub (l 52) (v 25))) s9
  rw [ra]
  have h50 : (sa.v 50).toNat = A * 2 ^ (52 - lg) := by rw [va]; exact ev_shl g48 hsub (lt_trans A53 (by norm_num))
  have g45 : ∀ t : State 64, t.v 45 = s2.v 45 → ((v 45).run N t).toNat = tt % 2 ^ 52 + 2 ^ 52 := fun t h => by rw [ev_var, h, h45]
  have e45 : sa.v 45 = s2.v 45 := by
    rw [oa 45 (by decide), f9 45 (by decide) (by decide), o6 45 (by decide), o5 45 (by decide), o4 45 (by decide), o3 45 (by decide)]
  obtain ⟨sb, rb, vb, ob, wb⟩ := One.run_set N 51 (B .div (v 50) (v 45)) sa
  rw [rb]
  obtain ⟨sc, rc, vc, oc, wc⟩ := One.run_set N 52 (B .mod (v 50) (v 45)) sb
  rw [rc]
  have g50 : ∀ t : State 64, t.v 50 = sa.v 50 → ((v 50).run N t).toNat = A * 2 ^ (52 - lg) := fun t h => by rw [ev_var, h, h50]
  refine ⟨sc, A, sE, lg, rfl, by rw [wc, wb, wa, w9, w8, w7, w6, w5, w4, w3, w2, w1], fun j a b c => ?_, ?_, ?_, ?_, ?_, hA, ?_, hsE, ?_, l1, l2, lg23, ?_, ?_⟩
  · rw [oc j (by omega), ob j (by omega), oa j (by omega), f9 j a b, o6 j (by omega), o5 j (by omega), f4 j (by omega)]
  · rw [oc 44 (by decide), ob 44 (by decide), oa 44 (by decide), f9 44 (by decide) (by decide), o6 44 (by decide), o5 44 (by decide),
      o4 44 (by decide), o3 44 (by decide), o2 44 (by decide)]; exact h44
  · rw [oc 45 (by decide), ob 45 (by decide), e45]; exact h45
  · intro h; rw [oc 46 (by decide), ob 46 (by decide), oa 46 (by decide), f9 46 (by decide) (by decide), o6 46 (by decide), o5 46 (by decide),
      o4 46 (by decide)]; exact h46 h
  · rw [oc 48 (by decide), ob 48 (by decide), oa 48 (by decide), f9 48 (by decide) (by decide), o6 48 (by decide)]; exact h48
  · rw [oc 49 (by decide), ob 49 (by decide), oa 49 (by decide), f9 49 (by decide) (by decide)]; exact h49
  · rw [oc 25 (by decide), ob 25 (by decide), oa 25 (by decide)]; exact v9
  · rw [oc 51 (by decide), vb]; exact ev_div (g50 sa rfl) (g45 sa e45)
  · rw [vc]; exact ev_mod (g50 sb (ob 50 (by decide))) (g45 sb (by rw [ob 45 (by decide), e45]))

/-! ## the quotient rounded to fp64 -/

theorem stageQ_run (N : ℕ) (s : State 64) :
    ∃ s', stageQ.run N s = s' ∧ s'.w = s.w ∧ (∀ j, j ≠ 53 → j ≠ 55 → s'.v j = s.v j) ∧
    ∀ {Q R sE lg c : ℕ}, (s.v 51).toNat = Q → (s.v 52).toNat = R → (s.v 49).toNat = sE → (s.v 25).toNat = lg → (s.v 46).toNat = c →
      Q < 2 ^ 61 → sE ≤ 126 → lg ≤ 23 → c ≤ 1062 →
      (s'.v 55).toNat = (Q / 2 ^ 60 + sE + lg + 1894 - c) * 2 ^ 52 + Q / 2 ^ (7 + Q / 2 ^ 60) +
        (if Q / 2 ^ (7 + Q / 2 ^ 60 - 1) % 2 = 1 ∧ (Q / 2 ^ (7 + Q / 2 ^ 60) % 2 = 1 ∨ Q % 2 ^ (7 + Q / 2 ^ 60 - 1) ≠ 0 ∨ R ≠ 0) then 1 else 0) := by
  unfold stageQ; simp only [MN.sq, run_seq]
  obtain ⟨s1, r1, v1, o1, w1⟩ := One.run_set N 53 (B .shr (v 51) (l 60)) s
  rw [r1]
  obtain ⟨s2, r2, v2, o2, w2⟩ := One.run_set N 55 (B .add (B .add (B .shl (B .sub (B .add (B .add (B .add (v 53) (v 49)) (v 25)) (l 1894)) (v 46)) (l 52))
    (B .shr (v 51) (B .add (l 7) (v 53)))) (MN.up (v 51) (B .add (l 7) (v 53)) (v 52))) s1
  refine ⟨s2, r2, by rw [w2, w1], fun j a b => by rw [o2 j b, o1 j a], ?_⟩
  intro Q R sE lg c hQ hR hsE hlg hc hQ2 hsE2 hlg2 hc2
  have h1 : Q / 2 ^ 60 ≤ 1 := by
    have : Q / 2 ^ 60 < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by norm_num at hQ2 ⊢; omega)
    omega
  set h := Q / 2 ^ 60 with hh
  have g51 : ((v 51).run N s1).toNat = Q := by rw [ev_var, o1 51 (by decide)]; exact hQ
  have g53 : ((v 53).run N s1).toNat = h := by rw [ev_var, v1]; exact ev_shr (by rw [ev_var]; exact hQ) (ev_lit 60 (by norm_num))
  have g49 : ((v 49).run N s1).toNat = sE := by rw [ev_var, o1 49 (by decide)]; exact hsE
  have g25 : ((v 25).run N s1).toNat = lg := by rw [ev_var, o1 25 (by decide)]; exact hlg
  have g46 : ((v 46).run N s1).toNat = c := by rw [ev_var, o1 46 (by decide)]; exact hc
  have g52 : ((v 52).run N s1).toNat = R := by rw [ev_var, o1 52 (by decide)]; exact hR
  have c1 := ev_add (ev_add (ev_add g53 g49 (by omega)) g25 (by omega)) (ev_lit 1894 (by norm_num)) (by omega)
  have c2 := ev_sub c1 g46 (by omega)
  have hF : (h + sE + lg + 1894 - c) * 2 ^ 52 ≤ 2044 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
  have c3 := ev_shl c2 (ev_lit 52 (by norm_num)) (by norm_num at hF ⊢; omega)
  have p7 := ev_add (ev_lit 7 (by norm_num)) g53 (by omega)
  have c4 := ev_shr g51 p7
  have cu := ev_up g51 p7 g52 (by omega)
  have q4 : Q / 2 ^ (7 + h) ≤ Q := Nat.div_le_self _ _
  have hu1 : (if Q / 2 ^ (7 + h - 1) % 2 = 1 ∧ (Q / 2 ^ (7 + h) % 2 = 1 ∨ Q % 2 ^ (7 + h - 1) ≠ 0 ∨ R ≠ 0) then 1 else 0) ≤ 1 := by split <;> omega
  rw [v2]
  exact ev_add (ev_add c3 c4 (by norm_num at hF hQ2 ⊢; omega)) cu (by norm_num at hF hQ2 hu1 ⊢; omega)

/-! ## fp64 to bf16 -/

theorem stageB16_run (N : ℕ) (s : State 64) :
    ∃ s', stageC.run N s = s' ∧ s'.w = s.w ∧ (∀ j, j < 56 ∨ 59 < j → s'.v j = s.v j) ∧
    (704 * 2 ^ 52 ≤ (s.v 55).toNat → (s.v 55).toNat < 1403 * 2 ^ 52 →
      (∀ u : ℤ, u.natAbs = F64.mval (s.v 55).toNat → B16.D.Rounded u (B16.D.pack (decide (u < 0)) (s'.v 59).toNat)) ∧
      (s'.v 59).toNat ≤ 32640) := by
  unfold stageC; simp only [MN.sq, run_seq]
  obtain ⟨s1, r1, v1, o1, w1⟩ := One.run_set N 56 (B .or (B .and (v 55) (l (2 ^ 52 - 1))) (l (2 ^ 52))) s
  rw [r1]
  obtain ⟨s2, r2, v2, o2, w2⟩ := One.run_set N 57 (B .sub (B .shr (v 55) (l 52)) (l 1)) s1
  rw [r2]
  obtain ⟨s3, r3, v3, o3, w3⟩ := One.run_set N 58 (.sel (B .lt (v 57) (l 896)) (B .sub (l 941) (v 57)) (l 45)) s2
  rw [r3]
  obtain ⟨s4, r4, v4, o4, w4⟩ := One.run_set N 59 (B .add (B .add (B .shl (B .sub (B .add (v 58) (v 57)) (l 941)) (l 7)) (B .shr (v 56) (v 58))) (MN.up (v 56) (v 58) (l 0))) s3
  rw [r4]
  obtain ⟨s5, r5, v5, o5, w5⟩ := One.run_set N 59 (.sel (B .lt (v 59) (l 32640)) (v 59) (l 32640)) s4
  refine ⟨s5, r5, by rw [w5, w4, w3, w2, w1], fun j h => by rw [o5 j (by omega), o4 j (by omega), o3 j (by omega), o2 j (by omega), o1 j (by omega)], ?_⟩
  intro hm1 hm2
  have g55 : ((v 55).run N s).toNat = (s.v 55).toNat := rfl
  have g55' : ((v 55).run N s1).toNat = (s.v 55).toNat := by rw [ev_var, o1 55 (by decide)]
  generalize (s.v 55).toNat = mB at *
  have kB1 : 704 ≤ mB / 2 ^ 52 := (Nat.le_div_iff_mul_le (by positivity)).2 hm1
  have kB2 : mB / 2 ^ 52 < 1403 := (Nat.div_lt_iff_lt_mul (by positivity)).2 hm2
  have mlo : mB % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by positivity)
  obtain ⟨qb, hqb⟩ : ∃ qb, qb = mB % 2 ^ 52 + 2 ^ 52 := ⟨_, rfl⟩
  obtain ⟨kb, hkb⟩ : ∃ kb, kb = mB / 2 ^ 52 - 1 := ⟨_, rfl⟩
  have h56 : (s1.v 56).toNat = qb := by rw [v1, ev_or (ev_mask g55 52) (ev_lit (2 ^ 52) (by norm_num)), One.G.MN.or_top mlo, hqb]
  have h57 : (s2.v 57).toNat = kb := by
    rw [v2, hkb]; exact ev_sub (ev_shr g55' (ev_lit 52 (by norm_num))) (ev_lit 1 (by norm_num)) (by omega)
  have g57 : ((v 57).run N s2).toNat = kb := by rw [ev_var]; exact h57
  obtain ⟨p, hp⟩ : ∃ p, p = if kb < 896 then 941 - kb else 45 := ⟨_, rfl⟩
  have h58 : (s3.v 58).toNat = p := by
    rw [v3, One.sel_num (ev_lt g57 (ev_lit 896 (by norm_num))) rfl (ev_lit 45 (by norm_num)), hp]
    by_cases hk : kb < 896
    · rw [if_pos (by simp [hk]), if_pos hk]; exact ev_sub (ev_lit 941 (by norm_num)) g57 (by omega)
    · rw [if_neg (by simp [hk]), if_neg hk]
  have hp1 : 941 ≤ p + kb := by rw [hp]; split <;> omega
  have hp2 : p + kb - 941 ≤ 506 := by rw [hp]; split <;> omega
  have hp3 : 45 ≤ p := by rw [hp]; split <;> omega
  have g58 : ((v 58).run N s3).toNat = p := by rw [ev_var]; exact h58
  have g57' : ((v 57).run N s3).toNat = kb := by rw [ev_var, o3 57 (by decide)]; exact h57
  have g56 : ((v 56).run N s3).toNat = qb := by rw [ev_var, o3 56 (by decide), o2 56 (by decide)]; exact h56
  have qb1 : 2 ^ 52 ≤ qb := by omega
  have qb2 : qb < 2 ^ 53 := by omega
  have hd : qb / 2 ^ p ≤ qb := Nat.div_le_self _ _
  have hd2 : qb / 2 ^ p < 2 ^ 8 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact lt_of_lt_of_le qb2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have gup := ev_up g56 g58 (ev_lit 0 (by norm_num)) (by omega)
  obtain ⟨u, hu⟩ : ∃ u, u = (if qb / 2 ^ (p - 1) % 2 = 1 ∧ (qb / 2 ^ p % 2 = 1 ∨ qb % 2 ^ (p - 1) ≠ 0 ∨ 0 ≠ 0) then 1 else 0) := ⟨_, rfl⟩
  have u1 : u ≤ 1 := by rw [hu]; split <;> omega
  have h59 : (s4.v 59).toNat = (p + kb - 941) * 2 ^ 7 + qb / 2 ^ p + u := by
    rw [v4]
    have c1 := ev_sub (ev_add g58 g57' (by omega)) (ev_lit 941 (by norm_num)) hp1
    have c2 := ev_shl c1 (ev_lit 7 (by norm_num)) (by omega)
    have c3 := ev_add c2 (ev_shr g56 g58) (by omega)
    rw [ev_add c3 (gup.trans hu.symm) (by omega)]
  have g59 : ((v 59).run N s4).toNat = (p + kb - 941) * 2 ^ 7 + qb / 2 ^ p + u := by rw [ev_var, h59]
  have h59' : (s5.v 59).toNat = min ((p + kb - 941) * 2 ^ 7 + qb / 2 ^ p + u) 32640 := by
    rw [v5, One.sel_num (ev_lt g59 (ev_lit 32640 (by norm_num))) g59 (ev_lit 32640 (by norm_num))]
    by_cases hx : (p + kb - 941) * 2 ^ 7 + qb / 2 ^ p + u < 32640
    · rw [if_pos (by rw [decide_eq_true hx]; decide), min_eq_left hx.le]
    · rw [if_neg (by rw [decide_eq_false hx]; decide), min_eq_right (by omega)]
  refine ⟨fun w hw => ?_, by rw [h59']; exact min_le_right _ _⟩
  have hu' : w.natAbs = qb * 2 ^ kb := by rw [hw, mval_of mB (by omega), hqb, hkb]
  rw [h59']; exact cutE hu' qb1 qb2 hp hu

/-! ## the last choice -/

theorem bor (p q : Prop) [Decidable p] [Decidable q] : (decide p).toNat ||| (decide q).toNat = (decide (p ∨ q)).toNat := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem bnz (p : Prop) [Decidable p] (a b : ℕ) : (if (decide p).toNat ≠ 0 then a else b) = if p then a else b := by
  by_cases hp : p <;> simp [hp]

theorem lastW_run (N : ℕ) (s : State 64) {M E TT A W : ℕ} (hM : (s.v 39).toNat = M) (hE : (s.v 40).toNat = E)
    (hT : (s.v 44).toNat = TT) (hA : (s.v 48).toNat = A) (hW : (s.v 59).toNat = W) :
    ∃ s', lastW.run N s = s' ∧ (s'.v 60).toNat =
      if M / 2 ^ 23 % 2 ^ 8 = 255 then (if 0 < M % 2 ^ 23 ∨ M / 2 ^ 31 = 0 then 0x7fc0 else 0)
      else if 0x3f800000 < E ∨ (TT / 2 ^ 52 < 1023 ∨ 1063 < TT / 2 ^ 52) then 0xffff
      else if A ≠ 0 then W else 0 := by
  unfold lastW
  obtain ⟨s1, r1, v1, o1, w1⟩ := One.run_set N 60 (.sel (B .eq (B .and (B .shr (v 39) (l 23)) (l 255)) (l 255))
    (.sel (B .or (B .lt (l 0) (B .and (v 39) (l (2 ^ 23 - 1)))) (B .eq (B .shr (v 39) (l 31)) (l 0))) (l 0x7fc0) (l 0))
    (.sel (B .or (B .lt (l 0x3f800000) (v 40)) (B .or (B .lt (B .shr (v 44) (l 52)) (l 1023)) (B .lt (l 1063) (B .shr (v 44) (l 52)))))
      (l 0xffff) (.sel (v 48) (v 59) (l 0)))) s
  refine ⟨s1, r1, ?_⟩
  rw [v1]
  have g39 : ((v 39).run N s).toNat = M := by rw [ev_var]; exact hM
  have g40 : ((v 40).run N s).toNat = E := by rw [ev_var]; exact hE
  have g44 : ((v 44).run N s).toNat = TT := by rw [ev_var]; exact hT
  have g48 : ((v 48).run N s).toNat = A := by rw [ev_var]; exact hA
  have g59 : ((v 59).run N s).toNat = W := by rw [ev_var]; exact hW
  have cm : ((B .eq (B .and (B .shr (v 39) (l 23)) (l 255)) (l 255)).run N s).toNat = (decide (M / 2 ^ 23 % 2 ^ 8 = 255)).toNat :=
    ev_eq (ev_mask (ev_shr g39 (ev_lit 23 (by norm_num))) 8) (ev_lit 255 (by norm_num))
  have cn : ((B .or (B .lt (l 0) (B .and (v 39) (l (2 ^ 23 - 1)))) (B .eq (B .shr (v 39) (l 31)) (l 0))).run N s).toNat =
      (decide (0 < M % 2 ^ 23 ∨ M / 2 ^ 31 = 0)).toNat := by
    rw [ev_or (ev_lt (ev_lit 0 (by norm_num)) (ev_mask g39 23)) (ev_eq (ev_shr g39 (ev_lit 31 (by norm_num))) (ev_lit 0 (by norm_num))), bor]
  have cf : ((B .or (B .lt (l 0x3f800000) (v 40)) (B .or (B .lt (B .shr (v 44) (l 52)) (l 1023)) (B .lt (l 1063) (B .shr (v 44) (l 52))))).run N s).toNat =
      (decide (0x3f800000 < E ∨ (TT / 2 ^ 52 < 1023 ∨ 1063 < TT / 2 ^ 52))).toNat := by
    rw [ev_or (ev_lt (ev_lit _ (by norm_num)) g40) (ev_or (ev_lt (ev_shr g44 (ev_lit 52 (by norm_num))) (ev_lit 1023 (by norm_num)))
      (ev_lt (ev_lit 1063 (by norm_num)) (ev_shr g44 (ev_lit 52 (by norm_num))))), bor, bor]
  rw [One.sel_num cm (One.sel_num cn (ev_lit 0x7fc0 (by norm_num)) (ev_lit 0 (by norm_num)))
    (One.sel_num cf (ev_lit 0xffff (by norm_num)) (One.sel_num g48 g59 (ev_lit 0 (by norm_num)))), bnz, bnz, bnz]

/-! ## the whole program -/

theorem sw64 (a : BitVec 32) : (a.setWidth 64).toNat = a.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (lt_trans a.isLt (by norm_num))

theorem out16 (X : BitVec 64) (n : ℕ) (hn : n < 2 ^ 16) (h : X.toNat = n) : X.setWidth 16 = BitVec.ofNat 16 n := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem div_right (x y : ℕ → BitVec 32) : F32.DivDef (x 0) (y 0 ++ x 1) (y 1) (progW.answerW 64 16 x y 2) := by
  obtain ⟨S40, S41, S42, S39⟩ := steps2 x y
  set S := (progW.stepsW x y 2 : State 64) with hS
  have ans : progW.answerW 64 16 x y 2 = ((finW.run 1 S).v 60).setWidth 16 := rfl
  set E := (x 0).toNat with hEd
  set TH := (y 0).toNat
  set TL := (x 1).toNat
  set M := (y 1).toNat with hMd
  have hE : (S.v 40).toNat = E := by rw [S40, sw64]
  have hTH : (S.v 41).toNat = TH := by rw [S41, sw64]
  have hTL : (S.v 42).toNat = TL := by rw [S42, sw64]
  have hM : (S.v 39).toNat = M := by rw [S39, sw64]
  have hTH2 : TH < 2 ^ 32 := (y 0).isLt
  have hTL2 : TL < 2 ^ 32 := (x 1).isLt
  have hM2 : M < 2 ^ 32 := (y 1).isLt
  have htt : (y 0 ++ x 1).toNat = TH * 2 ^ 32 + TL := by
    rw [BitVec.toNat_append, Nat.shiftLeft_eq, One.G.MN.or_low hTL2]
  set TT := TH * 2 ^ 32 + TL with hTT
  obtain ⟨s1, A, sE, lg, r1, w1, o1, h44, h45, h46, h48, hA, h49, hsE, h25, l1, l2, lg23, h51, h52⟩ := stageU_run 1 S hE hTH hTL hTH2 hTL2
  set T := TT % 2 ^ 52 + 2 ^ 52 with hTd
  have hT1 : 2 ^ 52 ≤ T := by omega
  have hT2 : T < 2 ^ 53 := by have := Nat.mod_lt TT (show 0 < 2 ^ 52 by positivity); omega
  have hTp : 0 < T := by omega
  set X := A * 2 ^ (52 - lg) with hX
  have X53 : X < 2 ^ 53 := by
    calc X < 2 ^ (lg + 1) * 2 ^ (52 - lg) := Nat.mul_lt_mul_of_pos_right l2 (by positivity)
      _ = 2 ^ 53 := by rw [← pow_add]; congr 1; omega
  obtain ⟨s2, r2, w2, o2, q2, m2⟩ := rounds_run 1 hT1 hT2 6 s1 X h45 h51 h52 (by
    calc X * 2 ^ (10 * 6) < 2 ^ 53 * 2 ^ (10 * 6) := Nat.mul_lt_mul_of_pos_right X53 (by positivity)
      _ ≤ 2 ^ 115 := by norm_num)
  obtain ⟨s3, r3, w3, o3, q3⟩ := stageQ_run 1 s2
  obtain ⟨s4, r4, w4, o4, q4⟩ := stageB16_run 1 s3
  have f39 : (s4.v 39).toNat = M := by
    rw [o4 39 (by omega), o3 39 (by decide) (by decide), o2 39 (by decide) (by decide), o1 39 (by decide) (by decide) (by omega)]; exact hM
  have f40 : (s4.v 40).toNat = E := by
    rw [o4 40 (by omega), o3 40 (by decide) (by decide), o2 40 (by decide) (by decide), o1 40 (by decide) (by decide) (by omega)]; exact hE
  have f44 : (s4.v 44).toNat = TT := by
    rw [o4 44 (by omega), o3 44 (by decide) (by decide), o2 44 (by decide) (by decide)]; exact h44
  have f48 : (s4.v 48).toNat = A := by
    rw [o4 48 (by omega), o3 48 (by decide) (by decide), o2 48 (by decide) (by decide)]; exact h48
  obtain ⟨s5, r5, h60⟩ := lastW_run 1 s4 f39 f40 f44 f48 rfl
  have hrun : finW.run 1 S = s5 := by
    simp only [finW, MN.sq, run_seq]; rw [r1, r2, r3, r4, r5]
  rw [ans, hrun]
  have hexpo : F32.expo (y 1) = M / 2 ^ 23 % 2 ^ 8 := rfl
  have hfrac : F32.frac (y 1) = M % 2 ^ 23 := rfl
  have hneg : F32.neg (y 1) = decide (2 ^ 31 ≤ M) := rfl
  unfold F32.DivDef F32.isNaN F32.isInf
  rw [hexpo, hfrac, hneg]
  by_cases c1 : M / 2 ^ 23 % 2 ^ 8 = 255
  · rw [if_pos c1] at h60
    have M31 : M / 2 ^ 31 = 0 ↔ ¬ 2 ^ 31 ≤ M := by constructor <;> intro h <;> omega
    by_cases c2 : M % 2 ^ 23 = 0 ∧ 2 ^ 31 ≤ M
    · rw [if_neg (by rintro (⟨-, c⟩ | ⟨-, c⟩) <;> simp_all), if_pos ⟨c1, c2.1⟩]
      rw [if_neg (by rw [M31]; omega)] at h60
      exact out16 _ _ (by norm_num) h60
    · rw [if_pos (by
        by_cases c3 : M % 2 ^ 23 = 0
        · exact Or.inr ⟨⟨c1, c3⟩, by simp; omega⟩
        · exact Or.inl ⟨c1, c3⟩)]
      rw [if_pos (by rw [M31]; omega)] at h60
      exact out16 _ _ (by norm_num) h60
  · rw [if_neg (by rintro (⟨c, -⟩ | ⟨⟨c, -⟩, -⟩) <;> exact c1 c), if_neg (by rintro ⟨c, -⟩; exact c1 c), htt]
    rw [if_neg c1] at h60
    by_cases c3 : E ≤ 0x3f800000 ∧ 1023 ≤ TT / 2 ^ 52 ∧ TT / 2 ^ 52 ≤ 1063
    · rw [if_pos c3]
      rw [if_neg (by omega)] at h60
      obtain ⟨cE, cT1, cT2⟩ := c3
      have TT63 : TT < 2 ^ 63 := by
        have := (Nat.div_lt_iff_lt_mul (show 0 < 2 ^ 52 by positivity)).1 (show TT / 2 ^ 52 < 2048 by omega); norm_num at this ⊢; omega
      have hc := h46 (by omega)
      set c := TT / 2 ^ 52 - 1 with hcd
      -- the value of t
      have ut : F64.units (y 0 ++ x 1) = ((T * 2 ^ c : ℕ) : ℤ) := by
        rw [F64.units_sign, if_neg (by unfold F64.neg; rw [htt]; simp; omega)]
        unfold F64.mag; rw [htt, Nat.mod_eq_of_lt TT63, One.G.MN.mval_of _ (by omega)]
      have utn : (F64.units (y 0 ++ x 1)).toNat = T * 2 ^ c := by rw [ut, Int.toNat_natCast]
      -- the value of e
      have E31 : E < 2 ^ 31 := by omega
      have ue : F32.units (x 0) = ((A * 2 ^ sE : ℕ) : ℤ) := by
        unfold F32.units F32.size F32.expo F32.frac F32.neg
        rw [← hEd, if_neg (by simp; omega), hA, hsE]
        have e8 : E / 2 ^ 23 % 2 ^ 8 = E / 2 ^ 23 := Nat.mod_eq_of_lt (by omega)
        rw [e8]
        by_cases h0 : E / 2 ^ 23 = 0
        · simp only [h0, if_true, ne_eq, not_true_eq_false, if_false, pow_zero, mul_one]
        · simp only [h0, if_false, ne_eq, not_false_eq_true, if_true]; push_cast; ring
      have sE126 : sE ≤ 126 := by rw [hsE]; split <;> omega
      by_cases hA0 : A = 0
      · -- e = 0
        rw [if_neg (not_not.2 hA0)] at h60
        refine ⟨F64.Q61.pack false 0, ?_, ?_⟩
        · rw [ue, hA0, zero_mul, Nat.cast_zero, zero_mul]
          exact F64.quot_from_sticky 0 _ (by rw [utn]; positivity) _ (by rw [One.G.MN.stickyZ_zero]; exact One.G.MN.q61_zero)
        · rw [One.G.MN.units64q_zero, out16 _ _ (by norm_num) h60]; exact bd_zero
      · rw [if_pos hA0] at h60
        have hA1 : 2 ^ lg ≤ A := by
          rcases l1 with h | h
          · rw [h, pow_zero]; omega
          · exact h
        -- the quotient
        set Q := X * 2 ^ 60 / T with hQ
        set R := X * 2 ^ 60 % T with hR
        have q2' : (s2.v 51).toNat = Q := q2
        have m2' : (s2.v 52).toNat = R := m2
        have Q61 : Q < 2 ^ 61 := by
          rw [hQ, Nat.div_lt_iff_lt_mul hTp]
          calc X * 2 ^ 60 < 2 ^ 53 * 2 ^ 60 := Nat.mul_lt_mul_of_pos_right X53 (by positivity)
            _ = 2 ^ 61 * 2 ^ 52 := by norm_num
            _ ≤ 2 ^ 61 * T := Nat.mul_le_mul_left _ hT1
        have g49 : (s2.v 49).toNat = sE := by rw [o2 49 (by decide) (by decide)]; exact h49
        have g25 : (s2.v 25).toNat = lg := by rw [o2 25 (by decide) (by decide)]; exact h25
        have g46 : (s2.v 46).toNat = c := by rw [o2 46 (by decide) (by decide)]; exact hc
        have hmB := q3 q2' m2' g49 g25 g46 Q61 sE126 lg23 (by omega)
        obtain ⟨hR61, mB1, mB2⟩ := cutD (A := A) (sE := sE) (lg := lg) (T := T) (c := c) (Q := Q) (R := R) (h := Q / 2 ^ 60) (p := 7 + Q / 2 ^ 60)
          (mB := (s3.v 55).toNat) hA1 l2 lg23 hT1 hT2 (by omega) (by omega) sE126 rfl rfl rfl rfl rfl hmB
        set mB := (s3.v 55).toNat with hmBd
        have mB63 : mB < 2 ^ 63 := by omega
        obtain ⟨hRC, W16⟩ := q4 (by omega) (by omega)
        set b := F64.Q61.pack false mB with hb
        refine ⟨b, ?_, ?_⟩
        · rw [ue, utn]
          exact F64.quot_from_sticky _ _ (by positivity) b hR61
        · have hC := hRC (F64.units b) (One.G.MN.natAbs_units_pack (m := mB) false mB63)
          rw [show F64.units b = F64.units (F64.pack false mB) from rfl, One.G.MN.sign_units_pack false mB63 (One.G.MN.mval_pos (by omega))] at hC
          rw [out16 _ _ (by omega) h60, show F64.units b = F64.units (F64.pack false mB) from rfl]
          have pk : BitVec.ofNat 16 (s4.v 59).toNat = B16.D.pack false (s4.v 59).toNat := by unfold B16.D.pack; simp
          rw [pk]; exact hC
    · rw [if_neg c3]
      rw [if_pos (by omega)] at h60
      exact out16 _ _ (by norm_num) h60

end One.G.SM
