import One.G.MeanProg
import One.G.FinMany32
import One.C

/-!
# The mean program: the steps are those of the whole sum with y = 1.0, and the walk that keeps three digits

`stm_setV`: a statement that uses no variable from `j` on does not see or change variable `j`.
`steps_eq`: after K numbers the state is that of the fp32 whole sum of x times 1.0, with the count K in variable 36.
`walk_keep3`: the second walk of the mean keeps the three highest digits of the size (`Keep3`).
-/

set_option linter.all false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000

namespace One.G.MN
open One One.F32

variable {W : ℕ}

theorem setV_comm (s : State W) {i j : ℕ} (h : i ≠ j) (x y : BitVec W) : (s.setV j x).setV i y = (s.setV i y).setV j x := by
  cases s; simp only [State.setV, State.mk.injEq, and_true]; funext k
  by_cases hi : k = i
  · subst hi; simp [Function.update, h]
  · by_cases hj : k = j
    · subst hj; simp [Function.update, hi]
    · simp [Function.update, hi, hj]

theorem setV_setV (s : State W) (i : ℕ) (x y : BitVec W) : (s.setV i x).setV i y = s.setV i y := by
  cases s; simp [State.setV]

theorem exp_setV (N j : ℕ) (c : BitVec W) : ∀ (e : Exp) (s : State W), Exp.vars e ≤ j → e.run N (s.setV j c) = e.run N s
  | .var i, s, h => by simp only [Exp.vars] at h; exact setV_ne _ _ (by omega)
  | .lit _, _, _ => rfl
  | .bin o a b, s, h => by
    simp only [Exp.vars, max_le_iff] at h; simp only [Exp.run, exp_setV N j c a s h.1, exp_setV N j c b s h.2]
  | .sel a b d, s, h => by
    simp only [Exp.vars, max_le_iff] at h; simp only [Exp.run, exp_setV N j c a s h.1, exp_setV N j c b s h.2.1, exp_setV N j c d s h.2.2]
  | .box a, s, h => by simp only [Exp.vars] at h; simp only [Exp.run, exp_setV N j c a s h]; rfl

/-- **a statement does not see or change a variable it does not name** -/
theorem stm_setV (N j : ℕ) (c : BitVec W) : ∀ (t : Stm) (s : State W), Stm.vars t ≤ j → t.run N (s.setV j c) = (t.run N s).setV j c
  | .skip, s, _ => rfl
  | .set i e, s, h => by
    simp only [Stm.vars, max_le_iff] at h
    show (s.setV j c).setV i (e.run N (s.setV j c)) = (s.setV i (e.run N s)).setV j c
    rw [exp_setV N j c e s h.2, setV_comm _ (by omega)]
  | .put a e, s, h => by
    simp only [Stm.vars, max_le_iff] at h
    show (if (a.run N (s.setV j c)).toNat < N then (s.setV j c).setW (a.run N (s.setV j c)).toNat (e.run N (s.setV j c)) else s.setV j c) =
      (if (a.run N s).toNat < N then s.setW (a.run N s).toNat (e.run N s) else s).setV j c
    rw [exp_setV N j c a s h.1, exp_setV N j c e s h.2]; split <;> rfl
  | .seq a b, s, h => by
    simp only [Stm.vars, max_le_iff] at h
    show b.run N (a.run N (s.setV j c)) = (b.run N (a.run N s)).setV j c
    rw [stm_setV N j c a s h.1, stm_setV N j c b _ h.2]
  | .loop i n b, s, h => by
    simp only [Stm.vars, max_le_iff] at h
    show times n (fun k s => b.run N (s.setV i (BitVec.ofNat W k))) (s.setV j c) = (times n (fun k s => b.run N (s.setV i (BitVec.ofNat W k))) s).setV j c
    induction n with
    | zero => rfl
    | succ n ih => rw [times_succ, times_succ, ih, ← setV_comm _ (by omega), stm_setV N j c b _ h.2]

/-- reading variable j after a statement that does not name it -/
theorem stm_v (N j : ℕ) (t : Stm) (s : State W) (h : Stm.vars t ≤ j) : (t.run N s).v j = s.v j := by
  have e := stm_setV N j (s.v j) t s h
  have e2 : s.setV j (s.v j) = s := by cases s; simp [State.setV]
  rw [e2] at e; rw [e, setV_same]

/-- 1.0 in fp32 -/
def one : BitVec 32 := 0x3f800000

/-- the fp32 whole sum; its end part is not used -/
abbrev sum : Prog := W32.wholeSum z W32.toF32

theorem body_vars : Stm.vars (W32.body z) ≤ 33 := by decide +kernel

/-- **after K numbers: the state of the whole sum of x times 1.0, and the count** -/
theorem steps_eq (x y : ℕ → BitVec 32) (K : ℕ) :
    (prog.stepsW x y K : State 64) = (sum.stepsW x (fun _ => one) K : State 64).setV 36 (BitVec.ofNat 64 K) := by
  induction K with
  | zero =>
    show (State.start : State 64) = State.start.setV 36 (BitVec.ofNat 64 0)
    simp only [State.start, State.setV, State.mk.injEq, and_true]; funext i; by_cases h : i = 36 <;> simp [Function.update, h]
  | succ K ih =>
    show prog.stepW (x K) (y K) (prog.stepsW x y K : State 64) = (sum.stepW (x K) one (sum.stepsW x (fun _ => one) K : State 64)).setV 36 (BitVec.ofNat 64 (K + 1))
    rw [ih]
    generalize (sum.stepsW x (fun _ => one) K : State 64) = S
    show (Stm.set 36 (B .add (v 36) (l 1))).run z.N ((W32.body z).run z.N ((((S.setV 36 (BitVec.ofNat 64 K)).setV 0 ((x K).setWidth 64)).setV 1 ((y K).setWidth 64)).setV 1 (BitVec.ofNat 64 0x3f800000))) =
      ((W32.body z).run z.N ((S.setV 0 ((x K).setWidth 64)).setV 1 (one.setWidth 64))).setV 36 (BitVec.ofNat 64 (K + 1))
    have e1 : (one.setWidth 64 : BitVec 64) = BitVec.ofNat 64 0x3f800000 := by decide
    rw [setV_setV, e1, setV_comm S (i := 0) (j := 36) (by decide) (BitVec.ofNat 64 K) ((x K).setWidth 64),
      setV_comm (S.setV 0 ((x K).setWidth 64)) (i := 1) (j := 36) (by decide), stm_setV _ _ _ _ _ (le_trans body_vars (by norm_num))]
    generalize (W32.body z).run z.N ((S.setV 0 ((x K).setWidth 64)).setV 1 (BitVec.ofNat 64 0x3f800000)) = T
    show (T.setV 36 (BitVec.ofNat 64 K)).setV 36 ((T.setV 36 (BitVec.ofNat 64 K)).v 36 + BitVec.ofNat 64 1) = _
    rw [setV_same, setV_setV, BitVec.ofNat_add]

/-! ## Three digits -/

/-- After the digits below box `i` with value `D`: the two previous digits, whether anything is below them, and the three highest. -/
structure Keep3 (B i D hi lo lo2 st at_ pr pr2 bl : ℕ) : Prop where
  prev : ∃ r, D * 2 ^ (2 * B) = (pr * 2 ^ B + pr2) * 2 ^ (B * i) + r ∧ r < 2 ^ (B * i) ∧ (bl = 0 ↔ r = 0)
  top : ∃ r, D * 2 ^ (2 * B) = (hi * 2 ^ (2 * B) + lo * 2 ^ B + lo2) * 2 ^ (B * at_) + r ∧ r < 2 ^ (B * at_) ∧ (st = 0 ↔ r = 0)
  hi0 : hi = 0 → D = 0 ∧ at_ = 0
  hpr : pr < 2 ^ B
  hpr2 : pr2 < 2 ^ B
  hhi : hi < 2 ^ B
  hlo : lo < 2 ^ B
  hlo2 : lo2 < 2 ^ B
  hat : at_ ≤ i

theorem keep3_start (B : ℕ) : Keep3 B 0 0 0 0 0 0 0 0 0 0 := by
  constructor <;> first | exact ⟨0, by simp⟩ | simp

theorem keep3_step {B i D hi lo lo2 st at_ pr pr2 bl d : ℕ} (h : Keep3 B i D hi lo lo2 st at_ pr pr2 bl) (hd : d < 2 ^ B) :
    Keep3 B (i + 1) (D + d * 2 ^ (B * i)) (if d ≠ 0 then d else hi) (if d ≠ 0 then pr else lo) (if d ≠ 0 then pr2 else lo2)
      (if d ≠ 0 then bl else st) (if d ≠ 0 then i else at_) d pr (bl ||| pr2) := by
  obtain ⟨⟨r, e, r1, r2⟩, htop, h0, h1, h1', h2, h3, h3', h4⟩ := h
  have hp : 2 ^ (B * (i + 1)) = 2 ^ B * 2 ^ (B * i) := by rw [← pow_add]; congr 1; ring
  have hq : 2 ^ (2 * B) = 2 ^ B * 2 ^ B := by rw [← pow_add]; congr 1; ring
  have e' : (D + d * 2 ^ (B * i)) * 2 ^ (2 * B) = (d * 2 ^ B + pr) * 2 ^ (B * (i + 1)) + (pr2 * 2 ^ (B * i) + r) := by
    rw [add_mul, e, hp, hq]; ring
  refine ⟨⟨pr2 * 2 ^ (B * i) + r, e', ?_, ?_⟩, ?_, ?_, hd, h1, ?_, ?_, ?_, ?_⟩
  · rw [hp]
    calc pr2 * 2 ^ (B * i) + r < (pr2 + 1) * 2 ^ (B * i) := by rw [add_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ h1'
  · rw [Nat.or_eq_zero_iff, r2]
    constructor
    · rintro ⟨rfl, rfl⟩; simp
    · intro h; have a := Nat.eq_zero_of_add_eq_zero h
      exact ⟨a.2, (Nat.mul_eq_zero.1 a.1).resolve_right (by positivity)⟩
  · by_cases hz : d = 0
    · subst hz; simpa using htop
    · simp only [ne_eq, hz, not_false_eq_true, if_true]
      exact ⟨r, by rw [add_mul, e, hq]; ring, r1, r2⟩
  · by_cases hz : d = 0
    · subst hz; simpa using h0
    · simp [hz]
  all_goals split <;> omega

theorem keep3_run (hW : 1 ≤ W) (N : ℕ) (s : State W) :
    ∃ s', keep3.run N s = s' ∧ s'.w = s.w ∧ (∀ j, j ≠ 18 → j ≠ 19 → j ≠ 20 → j ≠ 21 → j ≠ 22 → j ≠ 23 → j ≠ 33 → j ≠ 34 → s'.v j = s.v j) ∧
      (s'.v 18).toNat = (if (s.v 17).toNat ≠ 0 then (s.v 17).toNat else (s.v 18).toNat) ∧
      (s'.v 19).toNat = (if (s.v 17).toNat ≠ 0 then (s.v 22).toNat else (s.v 19).toNat) ∧
      (s'.v 33).toNat = (if (s.v 17).toNat ≠ 0 then (s.v 34).toNat else (s.v 33).toNat) ∧
      (s'.v 20).toNat = (if (s.v 17).toNat ≠ 0 then (s.v 23).toNat else (s.v 20).toNat) ∧
      (s'.v 21).toNat = (if (s.v 17).toNat ≠ 0 then (s.v 13).toNat else (s.v 21).toNat) ∧
      (s'.v 22).toNat = (s.v 17).toNat ∧ (s'.v 34).toNat = (s.v 22).toNat ∧ (s'.v 23).toNat = (s.v 23).toNat ||| (s.v 34).toNat := by
  unfold keep3; simp only [sq, run_seq]
  obtain ⟨s1, r1, v1, o1, w1⟩ := run_set N 18 (.sel (v 17) (v 17) (v 18)) s
  rw [r1]
  obtain ⟨s2, r2, v2, o2, w2⟩ := run_set N 19 (.sel (v 17) (v 22) (v 19)) s1
  rw [r2]
  obtain ⟨s3, r3, v3, o3, w3⟩ := run_set N 33 (.sel (v 17) (v 34) (v 33)) s2
  rw [r3]
  obtain ⟨s4, r4, v4, o4, w4⟩ := run_set N 20 (.sel (v 17) (v 23) (v 20)) s3
  rw [r4]
  obtain ⟨s5, r5, v5, o5, w5⟩ := run_set N 21 (.sel (v 17) (v 13) (v 21)) s4
  rw [r5]
  obtain ⟨s6, r6, v6, o6, w6⟩ := run_set N 23 (B .or (v 23) (v 34)) s5
  rw [r6]
  obtain ⟨s7, r7, v7, o7, w7⟩ := run_set N 34 (v 22) s6
  rw [r7]
  obtain ⟨s8, r8, v8, o8, w8⟩ := run_set N 22 (v 17) s7
  -- every variable read is one not yet written, except where said
  have f1 : ∀ j, j ≠ 18 → s1.v j = s.v j := o1
  have f2 : ∀ j, j ≠ 18 → j ≠ 19 → s2.v j = s.v j := fun j a b => by rw [o2 j b, o1 j a]
  have f3 : ∀ j, j ≠ 18 → j ≠ 19 → j ≠ 33 → s3.v j = s.v j := fun j a b c => by rw [o3 j c, f2 j a b]
  have f4 : ∀ j, j ≠ 18 → j ≠ 19 → j ≠ 33 → j ≠ 20 → s4.v j = s.v j := fun j a b c d => by rw [o4 j d, f3 j a b c]
  have f5 : ∀ j, j ≠ 18 → j ≠ 19 → j ≠ 33 → j ≠ 20 → j ≠ 21 → s5.v j = s.v j := fun j a b c d e => by rw [o5 j e, f4 j a b c d]
  have f6 : ∀ j, j ≠ 18 → j ≠ 19 → j ≠ 33 → j ≠ 20 → j ≠ 21 → j ≠ 23 → s6.v j = s.v j := fun j a b c d e f => by rw [o6 j f, f5 j a b c d e]
  refine ⟨s8, r8, by rw [w8, w7, w6, w5, w4, w3, w2, w1], fun j a b c d e f g h => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [o8 j e, o7 j h, f6 j a b g c d f]
  · rw [o8 18 (by decide), o7 18 (by decide), o6 18 (by decide), o5 18 (by decide), o4 18 (by decide), o3 18 (by decide), o2 18 (by decide), v1]
    exact sel_num rfl rfl rfl
  · rw [o8 19 (by decide), o7 19 (by decide), o6 19 (by decide), o5 19 (by decide), o4 19 (by decide), o3 19 (by decide), v2]
    exact sel_num (congrArg _ (f1 17 (by decide))) (congrArg _ (f1 22 (by decide))) (congrArg _ (f1 19 (by decide)))
  · rw [o8 33 (by decide), o7 33 (by decide), o6 33 (by decide), o5 33 (by decide), o4 33 (by decide), v3]
    exact sel_num (congrArg _ (f2 17 (by decide) (by decide))) (congrArg _ (f2 34 (by decide) (by decide))) (congrArg _ (f2 33 (by decide) (by decide)))
  · rw [o8 20 (by decide), o7 20 (by decide), o6 20 (by decide), o5 20 (by decide), v4]
    exact sel_num (congrArg _ (f3 17 (by decide) (by decide) (by decide))) (congrArg _ (f3 23 (by decide) (by decide) (by decide))) (congrArg _ (f3 20 (by decide) (by decide) (by decide)))
  · rw [o8 21 (by decide), o7 21 (by decide), o6 21 (by decide), v5]
    exact sel_num (congrArg _ (f4 17 (by decide) (by decide) (by decide) (by decide))) (congrArg _ (f4 13 (by decide) (by decide) (by decide) (by decide))) (congrArg _ (f4 21 (by decide) (by decide) (by decide) (by decide)))
  · rw [v8]; show (s7.v 17).toNat = _; rw [o7 17 (by decide), f6 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rw [o8 34 (by decide), v7]; show (s6.v 22).toNat = _; rw [f6 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rw [o8 23 (by decide), o7 23 (by decide), v6]; show (s5.v 23 ||| s5.v 34).toNat = _
    rw [BitVec.toNat_or, f5 23 (by decide) (by decide) (by decide) (by decide) (by decide), f5 34 (by decide) (by decide) (by decide) (by decide) (by decide)]

/-- second walk: the digits of the size, and the three highest -/
theorem walk_keep3 {G : ℤ} (ok : OkMany z G) {g : ℕ → ℤ} (hg : ∀ i, |g i| ≤ G) (b : Bool) (s : State z.W)
    (hw : ∀ i, i < z.N → s.w i = BitVec.ofInt z.W (g i)) (h15 : s.v 15 = ones z.W b) (h14 : s.v 14 = BitVec.ofInt z.W 0)
    (h0 : ∀ j, (17 < j ∧ j < 24) ∨ j = 33 ∨ j = 34 → (s.v j).toNat = 0) :
    ∀ n, n ≤ z.N → ∃ (s' : State z.W) (D : ℕ) (c : ℤ), times n (fun k r => (Stm.seq (Whole.digit z) keep3).run z.N (r.setV 13 (BitVec.ofNat z.W k))) s = s' ∧ s'.w = s.w ∧
      (∀ j, j < 13 ∨ j = 15 ∨ (23 < j ∧ j ≠ 33 ∧ j ≠ 34) → s'.v j = s.v j) ∧ Walk z g b s' n D c ∧ |c| ≤ G + 1 ∧
      Keep3 z.B n D (s'.v 18).toNat (s'.v 19).toNat (s'.v 33).toNat (s'.v 20).toNat (s'.v 21).toNat (s'.v 22).toNat (s'.v 34).toNat (s'.v 23).toNat := by
  have hW := ok.ok.word
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨s, 0, 0, rfl, rfl, fun _ _ => rfl, ⟨by simp, by simp, h14⟩, by simpa using by linarith [ok.pos], ?_⟩
    rw [h0 18 (by omega), h0 19 (by omega), h0 33 (by omega), h0 20 (by omega), h0 21 (by omega), h0 22 (by omega), h0 34 (by omega), h0 23 (by omega)]
    exact keep3_start _
  | succ n ih =>
    intro hn
    obtain ⟨s1, D, c, r1, w1, o1, k1, b1, q1⟩ := ih (by omega)
    obtain ⟨s2, d, r2, w2, o2, i2, d2, d3, c', k2, b2⟩ := walk_step ok hg k1 b1 (show n < z.N by omega) (by rw [w1]; exact hw) (by rw [o1 15 (by omega), h15])
    obtain ⟨s3, r3, w3, o3, e18, e19, e33, e20, e21, e22, e34, e23⟩ := keep3_run (show 1 ≤ z.W by omega) z.N s2
    refine ⟨s3, D + d * 2 ^ (z.B * n), c', by rw [times_succ, r1, run_seq, r2, r3], by rw [w3, w2, w1], fun j a => ?_, ⟨k2.sum, k2.low, by rw [o3 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), k2.carry]⟩, b2, ?_⟩
    · rw [o3 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), o2 j (by omega) (by omega) (by omega) (by omega), o1 j a]
    · have f : ∀ j, 17 < j → s2.v j = s1.v j := fun j hj => o2 j (by omega) (by omega) (by omega) (by omega)
      rw [e18, e19, e33, e20, e21, e22, e34, e23, d2, i2, f 18 (by decide), f 19 (by decide), f 33 (by decide), f 20 (by decide), f 21 (by decide), f 22 (by decide),
        f 34 (by decide), f 23 (by decide)]
      exact keep3_step q1 d3

end One.G.MN
