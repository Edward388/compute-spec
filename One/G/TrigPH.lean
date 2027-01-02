import One.G.TrigPG
import One.G.TrigRed

/-!
# The sin/cos program computes `alg` (`ProgIsAlgSin`, `ProgIsAlgCos` with no hypothesis)

The values of the blocks (files TrigPA to TrigPG) are joined; which plan values they are is settled here: the flag of the
program is set exactly when the plan gives Rf (`flag_iff`), and otherwise R, the exponent, the quadrant, z, g and both ends
are the plan's (`good_vals`).
-/

set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

namespace One.G.TRP
open One One.F32
open One.G.TR (nstep normA dOf mOf gch)

theorem Pl_same : TR.Pl = Pl := rfl
theorem Pu_same : TR.Pu = Pu := rfl

theorem kl_frame' {s : S} (b : Stm) {L : List (ℕ × ℕ)} (h : KL s L) (hw : (L.map Prod.fst).all (fun j => !wr b j) = true) :
    KL (b.run 1 s) L :=
  kl_frame b h (fun p hp => by
    have := List.all_eq_true.1 hw p.1 (List.mem_map.2 ⟨p, hp, rfl⟩)
    simpa using this)

theorem word_lt {s : S} {j V : ℕ} (h : (s.v j).toNat = V) : V < 2 ^ 64 := h ▸ (s.v j).isLt

/-! ## The plan's values from the program's -/

theorem d0_gen (A : ℕ) (hA : A < 2 ^ 128) : dOf (normA A) ≤ 41 ∧ mOf (normA A) < 2 ^ 64 := by
  have := nstep_bd A hA 41; unfold dOf mOf normA; exact ⟨this.2, by omega⟩

section
variable (x : BitVec 32)

abbrev U := TR.Ub x
abbrev m0 := mOf (normA (AqU (U x)))
abbrev d0 := dOf (normA (AqU (U x)))
abbrev sm := if e1 x < 126 then 1 else 0
abbrev zz := if AqU (U x) = 0 then 1 else 0

theorem U_lt : U x < 2 ^ 128 := Nat.mod_lt _ (by norm_num)

theorem c1_cond : (rbU (U x) = 1 ∧ FvU (U x) = 2 ^ 126 - 1) ↔ (TR.rb x ≠ 0 ∧ 2 ^ 126 < TR.Fv x + 2) := by
  have h1 : TR.rb x < 2 := Nat.mod_lt _ (by norm_num)
  have h2 : TR.Fv x < 2 ^ 126 := Nat.mod_lt _ (by norm_num)
  show (TR.rb x = 1 ∧ TR.Fv x = 2 ^ 126 - 1) ↔ _
  omega

theorem Aq_al (h : ¬ (rbU (U x) = 1 ∧ FvU (U x) = 2 ^ 126 - 1)) : AqU (U x) = TR.Al x := by
  have h1 : TR.rb x < 2 := Nat.mod_lt _ (by norm_num)
  unfold AqU; rw [if_neg h]; unfold TR.Al
  show (if TR.rb x = 0 then TR.Fv x else 2 ^ 126 - TR.Fv x - 2) = _
  rfl

theorem m0_eq (h : ¬ (rbU (U x) = 1 ∧ FvU (U x) = 2 ^ 126 - 1)) : m0 x = TR.mB x ∧ d0 x = TR.dB x := by
  simp only [m0, d0, Aq_al x h]; rw [TR.mOf_eq, TR.mB_eq, TR.dOf_eq, TR.dB_eq]; exact ⟨rfl, rfl⟩

theorem d0_le : d0 x ≤ 41 := (d0_gen _ (Aq_lt _ (U_lt x))).1

theorem m0_lt : m0 x < 2 ^ 64 := (d0_gen _ (Aq_lt _ (U_lt x))).2

theorem jP_eq (h : ¬ (rbU (U x) = 1 ∧ FvU (U x) = 2 ^ 126 - 1)) : jP (m0 x) = TR.jB x := by
  rw [(m0_eq x h).1]; unfold jP TR.jB; rw [Pl_same]

theorem RlP_eq (m : ℕ) : RlP m = m * Pl / 2 ^ (64 - jP m) := by
  unfold RlP; have := jP_le m
  split_ifs with h
  · rw [h]
  · rw [show jP m = 0 by omega]

theorem RuP_eq (m : ℕ) : RuP m = (m + 2) * Pu / 2 ^ (64 - jP m) + 1 := by
  unfold RuP; have := jP_le m
  split_ifs with h
  · rw [h]
  · rw [show jP m = 0 by omega]

theorem small_sm : TR.small x = true ↔ sm x ≠ 0 := by
  rw [TR.small_iff]; simp only [sm]; split_ifs <;> omega

theorem Rl_eq (hs : TR.small x = false) (h : ¬ (rbU (U x) = 1 ∧ FvU (U x) = 2 ^ 126 - 1)) : RlP (m0 x) = TR.Rl x := by
  unfold TR.Rl; rw [hs, if_neg (by simp), RlP_eq, jP_eq x h, (m0_eq x h).1, Pl_same]

theorem Ru_eq (hs : TR.small x = false) (h : ¬ (rbU (U x) = 1 ∧ FvU (U x) = 2 ^ 126 - 1)) : RuP (m0 x) = TR.Ru x := by
  unfold TR.Ru; rw [hs, if_neg (by simp), RuP_eq, jP_eq x h, (m0_eq x h).1, Pu_same]

theorem er_eq (h : TR.small x = true ∨ ¬ (rbU (U x) = 1 ∧ FvU (U x) = 2 ^ 126 - 1)) : erP (sm x) (e1 x) (d0 x) (m0 x) = TR.er x := by
  unfold erP sel01 TR.er
  by_cases hs : TR.small x = true
  · rw [if_pos ((small_sm x).1 hs), if_pos hs]
  · have hs' : TR.small x = false := by simpa using hs
    have h' := h.resolve_left hs
    rw [if_neg (by have := (small_sm x).not.1 hs; simpa using this), if_neg hs, jP_eq x h', (m0_eq x h').2]

theorem erP_le : erP (sm x) (e1 x) (d0 x) (m0 x) ≤ 190 := by
  have := d0_le x; have := jP_le (m0 x); unfold erP sel01; split_ifs <;> omega

/-- the flag of the program is set exactly when the plan gives Rf -/
theorem flag_iff : max (sel01 (sm x) 0 (max (max (c1U (U x)) (zz x)) (flP (m0 x))))
      (if 2 * erP (sm x) (e1 x) (d0 x) (m0 x) < 128 then 1 else 0) ≠ 0 ↔
    (TR.badR x || decide (2 * TR.er x < 128)) = true := by
  by_cases hs : TR.small x = true
  · have e := er_eq x (Or.inl hs)
    have hsm := (small_sm x).1 hs
    unfold sel01; rw [if_pos hsm, e]
    unfold TR.badR; rw [hs]; simp only [Bool.not_true, Bool.false_and, Bool.false_or, decide_eq_true_eq]
    split_ifs <;> omega
  · have hs' : TR.small x = false := by simpa using hs
    have hsm : ¬ sm x ≠ 0 := fun h => hs ((small_sm x).2 h)
    unfold sel01; rw [if_neg hsm]
    by_cases hc : rbU (U x) = 1 ∧ FvU (U x) = 2 ^ 126 - 1
    · have hb : TR.badR x = true := by
        unfold TR.badR; rw [hs']; simp only [Bool.not_false, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inl (Or.inl ((c1_cond x).1 hc))
      rw [hb]; unfold c1U; rw [if_pos hc]; simp
    · have e := er_eq x (Or.inr hc)
      rw [e]
      have hR := Ru_eq x hs' hc
      have hz : zz x = if TR.Al x = 0 then 1 else 0 := by simp only [zz, Aq_al x hc]
      unfold c1U flP; rw [if_neg hc, hz, hR]
      unfold TR.badR; rw [hs']
      simp only [Bool.not_false, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      have := (c1_cond x).not.1 hc
      split_ifs <;> simp_all <;> omega

end

/-! ## The answer -/

theorem ans_eq (fn : ℕ) (x y : ℕ → BitVec 32) : (prog fn).answerW 64 32 x y 1 =
    ((res fn).run 1 ((sq [pre, prod, window, quad, rvals, horner fn, ends, round 80 85 95, round 81 105 115]).run 1
      (((State.start : State 64).setV 0 ((x 0).setWidth 64)).setV 1 ((y 0).setWidth 64)))).setWidth 32 := by
  simp only [Prog.answerW, Prog.stepsW, times_succ, times_zero, Prog.stepW, prog, Stm.run]

theorem start_v0 (x y : ℕ → BitVec 32) :
    ((((State.start : State 64).setV 0 ((x 0).setWidth 64)).setV 1 ((y 0).setWidth 64)).v 0).toNat = (x 0).toNat := by
  simp only [State.setV, Function.update_apply, if_neg (show (0:ℕ) ≠ 1 by omega), if_true]
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (lt_trans (x 0).isLt (by norm_num))

end One.G.TRP
