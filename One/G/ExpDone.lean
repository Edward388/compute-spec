import One.G.ExpRound
import One.G.ExpRight

/-!
# The exp program computes `alg` (`prog_is_alg`), so the letters of exp32.c give exp rounded once (`letters_exp_right'`)

The flag of the program is the flag of `alg`; then the whole program, piece by piece (ExpProof.lean, ExpRound.lean).
-/

set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace One.G.EX
open One

/-! ## The flag and the two roundings -/

open One.F32 in
def flg (st : (ℕ × ℕ) × (ℕ × ℕ) × Bool) : Bool :=
  st.2.2 || decide (st.1.2 + 298 < 2 ^ 17) || decide (st.2.1.2 + 298 < 2 ^ 17) ||
    !(decide (2 ^ 60 ≤ st.1.1 ∧ st.1.1 < 2 ^ 62 ∧ 2 ^ 60 ≤ st.2.1.1 ∧ st.2.1.1 < 2 ^ 62))

theorem flag_iff (st : (ℕ × ℕ) × (ℕ × ℕ) × Bool) :
    (max (max st.2.2.toNat (max (if st.1.2 + 298 < Bs then 1 else 0) (if st.2.1.2 + 298 < Bs then 1 else 0)))
      (max (max (if st.1.1 < 2 ^ 60 then 1 else 0) (if 2 ^ 62 - 1 < st.1.1 then 1 else 0))
        (max (if st.2.1.1 < 2 ^ 60 then 1 else 0) (if 2 ^ 62 - 1 < st.2.1.1 then 1 else 0))) ≠ 0) ↔ flg st = true := by
  unfold flg Bs
  generalize st.2.2 = b; generalize st.1.1 = M1; generalize st.1.2 = E1; generalize st.2.1.1 = M2; generalize st.2.1.2 = E2
  cases b <;> split_ifs <;> simp_all <;> omega

theorem flg_false (st : (ℕ × ℕ) × (ℕ × ℕ) × Bool) (h : flg st = false) :
    Bs ≤ st.1.2 + 298 ∧ Bs ≤ st.2.1.2 + 298 ∧ 2 ^ 60 ≤ st.1.1 ∧ st.1.1 < 2 ^ 62 ∧ 2 ^ 60 ≤ st.2.1.1 ∧ st.2.1.1 < 2 ^ 62 := by
  unfold flg at h; unfold Bs; simp at h; omega

open One.F32 in
theorem finish_spec (s : S) (st : (ℕ × ℕ) × (ℕ × ℕ) × Bool) (ho : obs s = sobs st) (b3 : st.1.2 < 2 ^ 30) (b4 : st.2.1.2 < 2 ^ 30) :
    let r := finish.run 1 s
    ((r.v 43).toNat ≠ 0 ↔ flg st = true) ∧
      (flg st = false → (r.v 34).toNat = rz (zOf st.1) ∧ (r.v 42).toNat = rz (zOf st.2.1)) := by
  intro r
  simp only [obs, sobs, Prod.mk.injEq] at ho
  obtain ⟨h16, h17, h18, h19, h22⟩ := ho
  simp only [r, finish, sq, run_seq]
  generalize fe1 : (Stm.set 43 (B .or (v 22) (B .or (B .lt (B .add (v 17) (l 298)) (l Bs)) (B .lt (B .add (v 19) (l 298)) (l Bs))))).run 1 s = f1
  have f1_43 : (f1.v 43).toNat = max st.2.2.toNat (max (if st.1.2 + 298 < Bs then 1 else 0) (if st.2.1.2 + 298 < Bs then 1 else 0)) := by rw [← fe1, set_same]; exact nv_or01 (nvv h22) (nv_or01 (nv_lt' (nv_add (nvv h17) (nv_lit _ (by norm_num)) (by omega)) (nv_lit _ (by unfold Bs; norm_num))) (nv_lt' (nv_add (nvv h19) (nv_lit _ (by norm_num)) (by omega)) (nv_lit _ (by unfold Bs; norm_num))) ite_le1 ite_le1) (Bool.toNat_le _) (max_le ite_le1 ite_le1)
  have f1_16 : (f1.v 16).toNat = st.1.1 := by rw [← fe1, set_other _ _ (by decide)]; exact h16
  have f1_17 : (f1.v 17).toNat = st.1.2 := by rw [← fe1, set_other _ _ (by decide)]; exact h17
  have f1_18 : (f1.v 18).toNat = st.2.1.1 := by rw [← fe1, set_other _ _ (by decide)]; exact h18
  have f1_19 : (f1.v 19).toNat = st.2.1.2 := by rw [← fe1, set_other _ _ (by decide)]; exact h19
  generalize fe2 : (Stm.set 43 (B .or (v 43) (B .or (B .or (B .lt (v 16) (l (2 ^ 60))) (B .lt (l (2 ^ 62 - 1)) (v 16))) (B .or (B .lt (v 18) (l (2 ^ 60))) (B .lt (l (2 ^ 62 - 1)) (v 18)))))).run 1 f1 = f2
  have f2_43 : (f2.v 43).toNat = max (max st.2.2.toNat (max (if st.1.2 + 298 < Bs then 1 else 0) (if st.2.1.2 + 298 < Bs then 1 else 0))) (max (max (if st.1.1 < 2 ^ 60 then 1 else 0) (if 2 ^ 62 - 1 < st.1.1 then 1 else 0)) (max (if st.2.1.1 < 2 ^ 60 then 1 else 0) (if 2 ^ 62 - 1 < st.2.1.1 then 1 else 0))) := by rw [← fe2, set_same]; exact nv_or01 (nvv f1_43) (nv_or01 (nv_or01 (nv_lt' (nvv f1_16) (nv_lit _ (by norm_num))) (nv_lt' (nv_lit _ (by norm_num)) (nvv f1_16)) ite_le1 ite_le1) (nv_or01 (nv_lt' (nvv f1_18) (nv_lit _ (by norm_num))) (nv_lt' (nv_lit _ (by norm_num)) (nvv f1_18)) ite_le1 ite_le1) (max_le ite_le1 ite_le1) (max_le ite_le1 ite_le1)) (max_le (Bool.toNat_le _) (max_le ite_le1 ite_le1)) (max_le (max_le ite_le1 ite_le1) (max_le ite_le1 ite_le1))
  have f2_16 : (f2.v 16).toNat = st.1.1 := by rw [← fe2, set_other _ _ (by decide)]; exact f1_16
  have f2_17 : (f2.v 17).toNat = st.1.2 := by rw [← fe2, set_other _ _ (by decide)]; exact f1_17
  have f2_18 : (f2.v 18).toNat = st.2.1.1 := by rw [← fe2, set_other _ _ (by decide)]; exact f1_18
  have f2_19 : (f2.v 19).toNat = st.2.1.2 := by rw [← fe2, set_other _ _ (by decide)]; exact f1_19
  have e18 := run_other (round 16 17 26 29 30 31 32 33 34) 18 (by decide) f2
  have e19 := run_other (round 16 17 26 29 30 31 32 33 34) 19 (by decide) f2
  have e43 := run_other (round 16 17 26 29 30 31 32 33 34) 43 (by decide) f2
  have R1 : flg st = false → (((round 16 17 26 29 30 31 32 33 34).run 1 f2).v 34).toNat = rz (zOf st.1) := fun hf => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := flg_false st hf
    exact roundL_spec f2 _ _ f2_16 f2_17 a3 a4 a1 b3
  generalize (round 16 17 26 29 30 31 32 33 34).run 1 f2 = f3 at e18 e19 e43 R1
  have g34 := run_other (round 18 19 35 37 38 39 40 41 42) 34 (by decide) f3
  have g43 := run_other (round 18 19 35 37 38 39 40 41 42) 43 (by decide) f3
  have R2 : flg st = false → (((round 18 19 35 37 38 39 40 41 42).run 1 f3).v 42).toNat = rz (zOf st.2.1) := fun hf => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := flg_false st hf
    exact roundU_spec f3 _ _ (by rw [e18]; exact f2_18) (by rw [e19]; exact f2_19) a5 a6 a2 b4
  generalize (round 18 19 35 37 38 39 40 41 42).run 1 f3 = f4 at g34 g43 R2
  refine ⟨?_, fun hf => ⟨?_, R2 hf⟩⟩
  · rw [g43, e43, f2_43]; exact flag_iff st
  · rw [g34]; exact R1 hf


/-! ## The answer -/

theorem nv_var' (s : S) (i : ℕ) : nv s (v i) = (s.v i).toNat := rfl
theorem nv_lit' (s : S) (n : ℕ) : nv s (l n) = n % 2 ^ 64 := BitVec.toNat_ofNat _ _
theorem nv_sel' (s : S) (c a b : Exp) : nv s (.sel c a b) = if nv s c ≠ 0 then nv s a else nv s b := nv_sel rfl
theorem nv_eq'' (s : S) (a b : Exp) : nv s (B .eq a b) = if nv s a = nv s b then 1 else 0 := nv_eq rfl rfl
theorem nv_lt'' (s : S) (a b : Exp) : nv s (B .lt a b) = if nv s a < nv s b then 1 else 0 := nv_lt' rfl rfl

theorem ite01 (p : Prop) [Decidable p] : ((if p then (1 : ℕ) else 0) ≠ 0) = p := by by_cases h : p <;> simp [h]

theorem res_val (s : S) (E F' G : ℕ) (h2 : (s.v 2).toNat = E) (h3 : (s.v 3).toNat = F') (h4 : (s.v 4).toNat = G) :
    nv s res = if E = 255 then (if F' ≠ 0 then 2143289344 else if G ≠ 0 then 0 else 2139095040)
      else if E < 134 then (if (s.v 43).toNat ≠ 0 then 2143289345 else
        if (s.v 34).toNat = (s.v 42).toNat then (s.v 34).toNat else 2143289345)
      else (if G ≠ 0 then 0 else 2139095040) := by
  have e1 : (255 : ℕ) % 2 ^ 64 = 255 := by norm_num
  have e2 : (134 : ℕ) % 2 ^ 64 = 134 := by norm_num
  have e3 : (2143289344 : ℕ) % 2 ^ 64 = 2143289344 := by norm_num
  have e4 : (2143289345 : ℕ) % 2 ^ 64 = 2143289345 := by norm_num
  have e5 : (2139095040 : ℕ) % 2 ^ 64 = 2139095040 := by norm_num
  have e6 : (0 : ℕ) % 2 ^ 64 = 0 := by norm_num
  simp only [res, nv_sel', nv_eq'', nv_lt'', nv_var', nv_lit', h2, h3, h4, e1, e2, e3, e4, e5, e6, ite01]
  by_cases h : (s.v 34).toNat = (s.v 42).toNat <;> simp [h]

open One.F32 in
theorem body_alg (x : BitVec 32) (s0 : S) (h0 : (s0.v 0).toNat = x.toNat) :
    nv ((sq [pre, .loop 11 17 horner, post, .loop 20 8 squares, finish]).run 1 s0) res = alg x := by
  simp only [sq, run_seq]
  obtain ⟨p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := pre_spec s0 x h0
  generalize pre.run 1 s0 = s1 at p2 p3 p4 p5 p6 p7 p8 p9 p10
  have fr : ∀ j, j = 2 ∨ j = 3 ∨ j = 4 →
      (finish.run 1 ((Stm.loop 20 8 squares).run 1 (post.run 1 ((Stm.loop 11 17 horner).run 1 s1)))).v j = s1.v j := by
    rintro j (rfl | rfl | rfl) <;>
      rw [run_other finish _ (by decide), run_other (Stm.loop 20 8 squares) _ (by decide), run_other post _ (by decide),
        run_other (Stm.loop 11 17 horner) _ (by decide)]
  rw [res_val _ _ _ _ ((congrArg BitVec.toNat (fr 2 (by simp))).trans p2) ((congrArg BitVec.toNat (fr 3 (by simp))).trans p3)
    ((congrArg BitVec.toNat (fr 4 (by simp))).trans p4)]
  unfold alg Rf
  by_cases h255 : F32.expo x = 255
  · simp only [h255, if_true]
    by_cases hf : F32.frac x = 0 <;> by_cases hn : F32.neg x = true <;> simp [hf, hn, sgN]
  rw [if_neg h255, if_neg h255]
  by_cases h134 : 134 ≤ F32.expo x
  · rw [if_neg (by omega), if_pos h134]
    by_cases hn : F32.neg x = true <;> simp [hn, sgN]
  rw [if_pos (by omega), if_neg h134]
  -- the main path
  have hE := e1_lt x
  have hsn : sN x ≤ 8 := by unfold sN e1; omega
  have ht : 25 ≤ tN x := by unfold tN sN e1; omega
  have hM : emant x < 2 ^ 24 := by have := frac_lt x; unfold emant; split <;> omega
  have hMt : 2 * emant x ≤ 2 ^ tN x := le_trans (by omega : 2 * emant x ≤ 2 ^ 25) (Nat.pow_le_pow_right (by norm_num) ht)
  have hsg : sgN x ≤ 1 := by unfold sgN; split <;> omega
  have H := hloop_spec s1 _ _ _ hsg hM ht hMt p4 p5 p8 p9 p10
  have f7 := run_other (Stm.loop 11 17 horner) 7 (by decide) s1
  generalize (Stm.loop 11 17 horner).run 1 s1 = s2 at H f7
  obtain ⟨c1, c2⟩ := hc_17 _ _ (sgN x) hMt
  obtain ⟨P1, P2, P3⟩ := post_spec s2 _ _ (congrArg Prod.fst H) (congrArg Prod.snd H) c1 c2
  have g7 := run_other post 7 (by decide) s2
  generalize post.run 1 s2 = s3 at P1 P2 P3 g7
  have hst : start x = (normL ((hc (emant x) (tN x) (sgN x) 17).1 - 1, Bs - 62),
      normU ((hc (emant x) (tN x) (sgN x) 17).2 + 1, Bs - 62), false) := rfl
  have hob : obs s3 = sobs (start x) := by
    rw [hst]; simp only [obs, sobs, Prod.mk.injEq]
    exact ⟨congrArg Prod.fst P1, congrArg Prod.snd P1, congrArg Prod.fst P2, congrArg Prod.snd P2, P3⟩
  have hg : good 0 (start x) := by
    rw [hst]; unfold good
    obtain ⟨a1, a2⟩ := normL_b ((hc (emant x) (tN x) (sgN x) 17).1 - 1, Bs - 62) (by simp only; omega)
    obtain ⟨b1, b2⟩ := normU_b ((hc (emant x) (tN x) (sgN x) 17).2 + 1, Bs - 62) (by simp only; omega)
    have hB : Bs - 62 + 2 + 64 ≤ 2 ^ (18 + 0) := by unfold Bs; norm_num
    exact ⟨a1, b1, by simp only at a2 ⊢; omega, by simp only at b2 ⊢; omega⟩
  have S' := sloop_spec s3 (sN x) hsn (start x) hg (by rw [g7, f7]; exact p7) hob
  generalize (Stm.loop 20 8 squares).run 1 s3 = s4 at S'
  obtain ⟨g1, g2, g3, g4⟩ := iter_good _ hg (sN x)
  have hp : 2 ^ (18 + sN x) ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨F1, F2⟩ := finish_spec s4 (fin x) S' (by unfold fin; omega) (by unfold fin; omega)
  generalize finish.run 1 s4 = s5 at F1 F2
  have hfl : ((fin x).2.2 || decide ((fin x).1.2 + 298 < 2 ^ 17) || decide ((fin x).2.1.2 + 298 < 2 ^ 17) ||
      !(decide (2 ^ 60 ≤ (fin x).1.1 ∧ (fin x).1.1 < 2 ^ 62 ∧ 2 ^ 60 ≤ (fin x).2.1.1 ∧ (fin x).2.1.1 < 2 ^ 62))) = flg (fin x) := rfl
  rw [hfl]
  cases hf : flg (fin x)
  · obtain ⟨r1, r2⟩ := F2 hf
    have hn : ¬ ((s5.v 43).toNat ≠ 0) := fun h => by have := F1.1 h; rw [hf] at this; exact Bool.false_ne_true this
    rw [if_neg hn, r1, r2]
    simp only [Bool.false_eq_true, if_false]
  · rw [if_pos (by rw [F1, hf]), if_pos rfl]

end One.G.EX

namespace One.C

theorem ans_eq (x y : ℕ → BitVec 32) : One.G.EX.prog.answerW 64 32 x y 1 =
    (One.G.EX.res.run 1 ((One.G.EX.sq [One.G.EX.pre, .loop 11 17 One.G.EX.horner, One.G.EX.post, .loop 20 8 One.G.EX.squares,
      One.G.EX.finish]).run 1 (((State.start : State 64).setV 0 ((x 0).setWidth 64)).setV 1 ((y 0).setWidth 64)))).setWidth 32 := by
  simp only [Prog.answerW, Prog.stepsW, times_succ, times_zero, Prog.stepW, One.G.EX.prog, Stm.run]

theorem start_v0 (x y : ℕ → BitVec 32) :
    ((((State.start : State 64).setV 0 ((x 0).setWidth 64)).setV 1 ((y 0).setWidth 64)).v 0).toNat = (x 0).toNat := by
  simp only [State.setV, Function.update_apply, if_neg (show (0:ℕ) ≠ 1 by omega), if_true]
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (lt_trans (x 0).isLt (by norm_num))

/-- **The program computes `alg`** (no hypothesis left). -/
theorem prog_is_alg : ProgIsAlg := by
  intro x y
  rw [ans_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact congrArg (· % 2 ^ 32) (One.G.EX.body_alg (x 0) _ (start_v0 x y))

/-- **The letters of exp32.c give exp rounded once to fp32 whenever they do not give 0x7fc00001** (nothing assumed). -/
theorem letters_exp_right' (x y : ℕ → BitVec 32) :
    ∃ f r, readBackT .u32 .u32 (lettersT .u32 .u32 theExp) = some f ∧ f.answerW 64 32 32 x y 1 = some r ∧
      (r ≠ 0x7fc00001#32 → One.F32.ExpDef (x 0) r) :=
  letters_exp_right prog_is_alg x y

end One.C
