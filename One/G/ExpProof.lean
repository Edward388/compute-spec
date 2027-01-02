import One.Eval
import One.G.ExpProg
import One.G.Exp

/-!
# The exp program computes `alg` (`prog_is_alg`)

Values of expressions as whole numbers (`nv`), with the bounds that keep every operation inside 64 bits; then the pieces
of the program in turn: the fields of x, the seventeen Horner steps, bringing m 2^(e - 2^17) into [2^60, 2^62), the eight
rounds of squaring, the rounding at the place, and the answer.
-/

set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace One.G.EX
open One

/-! ## Values -/

abbrev S := State 64

def nv (s : S) (e : Exp) : ℕ := (e.run 1 s).toNat

theorem nv_lt (s : S) (e : Exp) : nv s e < 2 ^ 64 := (e.run 1 s).isLt

@[simp] theorem setV_v (s : S) (i : ℕ) (x : BitVec 64) (j : ℕ) : (s.setV i x).v j = if j = i then x else s.v j := by
  simp [State.setV, Function.update_apply]

theorem nv_var (s : S) (i : ℕ) : nv s (v i) = (s.v i).toNat := rfl
theorem nv_lit (s : S) {n : ℕ} (h : n < 2 ^ 64) : nv s (l n) = n := tn_lit n h

variable {s : S} {a b c : Exp} {A B' C : ℕ}

theorem nv_add (ha : nv s a = A) (hb : nv s b = B') (h : A + B' < 2 ^ 64) : nv s (B .add a b) = A + B' := by
  unfold nv at *; simp only [B, Exp.run, Op.run]; rw [BitVec.toNat_add, ha, hb, Nat.mod_eq_of_lt h]
theorem nv_sub (ha : nv s a = A) (hb : nv s b = B') (h : B' ≤ A) : nv s (B .sub a b) = A - B' := by
  unfold nv at *; simp only [B, Exp.run, Op.run]; rw [tn_sub (by rw [ha, hb]; exact h), ha, hb]
theorem nv_mul (ha : nv s a = A) (hb : nv s b = B') (h : A * B' < 2 ^ 64) : nv s (B .mul a b) = A * B' := by
  unfold nv at *; simp only [B, Exp.run, Op.run]; rw [BitVec.toNat_mul, ha, hb, Nat.mod_eq_of_lt h]
theorem nv_shr (ha : nv s a = A) (hb : nv s b = B') : nv s (B .shr a b) = A / 2 ^ B' := by
  unfold nv at *; simp only [B, Exp.run, Op.run]; rw [tn_shr, ha, hb]
theorem nv_shl (ha : nv s a = A) (hb : nv s b = B') (h : A * 2 ^ B' < 2 ^ 64) : nv s (B .shl a b) = A * 2 ^ B' := by
  unfold nv at *; simp only [B, Exp.run, Op.run]; rw [tn_shl, ha, hb, Nat.mod_eq_of_lt h]
theorem nv_mask (ha : nv s a = A) (k : ℕ) (hk : 2 ^ k - 1 < 2 ^ 64) : nv s (B .and a (l (2 ^ k - 1))) = A % 2 ^ k := by
  unfold nv at *; simp only [B, l, Exp.run, Op.run]; rw [tn_mask, ha]
theorem nv_lt' (ha : nv s a = A) (hb : nv s b = B') : nv s (B .lt a b) = if A < B' then 1 else 0 := by
  unfold nv at *; simp only [B, Exp.run, Op.run]; rw [tn_bit (by norm_num), ha, hb]; by_cases h : A < B' <;> simp [h]
theorem nv_eq (ha : nv s a = A) (hb : nv s b = B') : nv s (B .eq a b) = if A = B' then 1 else 0 := by
  unfold nv at *; simp only [B, Exp.run, Op.run]; rw [tn_bit (by norm_num)]
  by_cases h : A = B'
  · have : a.run 1 s = b.run 1 s := BitVec.eq_of_toNat_eq (by rw [ha, hb, h])
    simp [this, h]
  · have : a.run 1 s ≠ b.run 1 s := fun e => h (by rw [← ha, ← hb, e])
    simp [this, h]
theorem nv_div (ha : nv s a = A) (hb : nv s b = B') : nv s (B .div a b) = A / B' := by
  unfold nv at *; simp only [B, Exp.run, Op.run]; rw [BitVec.toNat_udiv, ha, hb]
theorem nv_sel (hc : nv s c = C) : nv s (.sel c a b) = if C ≠ 0 then nv s a else nv s b := by
  unfold nv at *; simp only [Exp.run]; rw [tn_ite, hc]
theorem nv_and01 (ha : nv s a = A) (hb : nv s b = B') (h1 : A ≤ 1) (h2 : B' ≤ 1) : nv s (B .and a b) = A * B' := by
  unfold nv at *; simp only [B, Exp.run, Op.run]; rw [BitVec.toNat_and, ha, hb]
  interval_cases A <;> interval_cases B' <;> rfl
theorem nv_or01 (ha : nv s a = A) (hb : nv s b = B') (h1 : A ≤ 1) (h2 : B' ≤ 1) : nv s (B .or a b) = max A B' := by
  unfold nv at *; simp only [B, Exp.run, Op.run]; rw [BitVec.toNat_or, ha, hb]
  interval_cases A <;> interval_cases B' <;> rfl
theorem nv_and_one (ha : nv s a = A) : nv s (B .and a (l 1)) = A % 2 := by
  have := nv_mask (s := s) ha 1 (by norm_num); simpa using this
theorem nv_tsub (ha : nv s a = A) (hb : nv s b = B') : nv s (tsub a b) = A - B' := by
  unfold tsub; rw [nv_sel (nv_lt' ha hb)]
  by_cases h : A < B'
  · rw [if_pos (by simp [h]), nv_lit _ (by norm_num)]; omega
  · rw [if_neg (by simp [h]), nv_sub ha hb (by omega)]

/-! ## Statements -/

theorem run_set (i : ℕ) (e : Exp) (s : S) : (Stm.set i e).run 1 s = s.setV i (e.run 1 s) := rfl
theorem run_seq (p q : Stm) (s : S) : (Stm.seq p q).run 1 s = q.run 1 (p.run 1 s) := rfl

/-- the variables a statement may write -/
def wr : Stm → ℕ → Bool
  | .skip, _ => false
  | .set i _, j => i == j
  | .put _ _, _ => false
  | .seq a b, j => wr a j || wr b j
  | .loop i _ b, j => i == j || wr b j

theorem run_other (b : Stm) (j : ℕ) (h : wr b j = false) (s : S) : (b.run 1 s).v j = s.v j := by
  induction b generalizing s with
  | skip => rfl
  | set i e => simp [wr] at h; simp [Stm.run]; intro h'; exact absurd h'.symm h
  | put a e => simp only [Stm.run]; split <;> rfl
  | seq a b iha ihb => simp [wr] at h; simp only [Stm.run]; rw [ihb h.2, iha h.1]
  | loop i n b ih =>
    simp [wr] at h; simp only [Stm.run]
    induction n with
    | zero => rfl
    | succ n ihn => rw [times_succ, ih h.2]; simp; rw [if_neg (fun e => h.1 e.symm)]; exact ihn

theorem loop_inv (i n : ℕ) (b : Stm) (P : ℕ → S → Prop) (s : S) (h0 : P 0 s)
    (hs : ∀ k < n, ∀ s, P k s → P (k + 1) (b.run 1 (s.setV i (BitVec.ofNat 64 k)))) : P n ((Stm.loop i n b).run 1 s) := by
  simp only [Stm.run]
  suffices ∀ m ≤ n, P m (times m (fun k s => b.run 1 (s.setV i (BitVec.ofNat 64 k))) s) from this n le_rfl
  intro m hm; induction m with
  | zero => exact h0
  | succ m ih => rw [times_succ]; exact hs m (by omega) _ (ih (by omega))

theorem set_same (s : S) (i : ℕ) (e : Exp) : (((Stm.set i e).run 1 s).v i).toNat = nv s e := by
  simp [run_set]; rfl
theorem set_other (s : S) {i j : ℕ} (e : Exp) (h : j ≠ i) : ((Stm.set i e).run 1 s).v j = s.v j := by
  simp [run_set, h]
theorem nvv {s : S} {i n : ℕ} (h : (s.v i).toNat = n) : nv s (v i) = n := h

/-! ## Bringing m 2^(e - 2^17) into [2^60, 2^62) -/

open One.F32 in
theorem down_spec (m e act : ℕ) (upper : Bool) (hme : m ≠ e) (hm4 : m ≠ 44) (he4 : e ≠ 44) (ha4 : act ≠ 44) (hae : act ≠ e) (ham : act ≠ m)
    (s : S) (A M E : ℕ) (ha : (s.v act).toNat = A) (hA : A ≤ 1) (hm : (s.v m).toNat = M) (he : (s.v e).toNat = E)
    (hM : M + 1 < 2 ^ 64) (hE : E + 1 < 2 ^ 64) :
    let t := (down m e act upper).run 1 s
    ((t.v m).toNat, (t.v e).toNat) = (if A = 1 then (if upper then nU1 else nL1) (M, E) else (M, E)) ∧
      (t.v act).toNat = A ∧ ∀ j, j ≠ m → j ≠ e → j ≠ 44 → t.v j = s.v j := by
  intro t
  simp only [t, down, sq, run_seq]
  generalize hs1 : (Stm.set 44 (B .and (v act) (B .lt (l (2 ^ 62 - 1)) (v m)))).run 1 s = s1
  generalize hs2 : (Stm.set e (Exp.sel (v 44) (B .add (v e) (l 1)) (v e))).run 1 s1 = s2
  have k1 : (s1.v 44).toNat = A * (if 2 ^ 62 - 1 < M then 1 else 0) := by
    rw [← hs1, set_same]; exact nv_and01 (nvv ha) (nv_lt' (nv_lit _ (by norm_num)) (nvv hm)) hA (by split <;> omega)
  have k1m : (s1.v m).toNat = M := by rw [← hs1, set_other _ _ hm4]; exact hm
  have k1e : (s1.v e).toNat = E := by rw [← hs1, set_other _ _ he4]; exact he
  have k1a : (s1.v act).toNat = A := by rw [← hs1, set_other _ _ ha4]; exact ha
  have k2 : (s2.v e).toNat = if A * (if 2 ^ 62 - 1 < M then 1 else 0) ≠ 0 then E + 1 else E := by
    rw [← hs2, set_same, nv_sel (nvv k1), nv_add (nvv k1e) (nv_lit _ (by norm_num)) hE, nvv k1e]
  have k2m : (s2.v m).toNat = M := by rw [← hs2, set_other _ _ hme]; exact k1m
  have k244 : (s2.v 44).toNat = A * (if 2 ^ 62 - 1 < M then 1 else 0) := by rw [← hs2, set_other _ _ (Ne.symm he4)]; exact k1
  have k2a : (s2.v act).toNat = A := by rw [← hs2, set_other _ _ hae]; exact k1a
  have hsh : nv s2 (B .shr (if upper then B .add (v m) (l 1) else v m) (l 1)) = (if upper then M + 1 else M) / 2 := by
    rw [nv_shr (A := if upper then M + 1 else M) (B' := 1) ?_ (nv_lit _ (by norm_num))]; · simp
    cases upper
    · simpa using nvv k2m
    · simpa using nv_add (nvv k2m) (nv_lit _ (by norm_num)) hM
  refine ⟨?_, ?_, ?_⟩
  · rw [set_same, nv_sel (nvv k244), hsh, nvv k2m, set_other _ _ (Ne.symm hme), k2]
    rcases (show A = 0 ∨ A = 1 by omega) with h0 | h0 <;> rw [h0]
    · simp
    · cases upper <;> by_cases hc : 2 ^ 62 ≤ M
      · rw [if_pos (show 2 ^ 62 - 1 < M by omega)]; simp [nL1, hc] <;> omega
      · rw [if_neg (show ¬ 2 ^ 62 - 1 < M by omega)]; simp [nL1, hc] <;> omega
      · rw [if_pos (show 2 ^ 62 - 1 < M by omega)]; simp [nU1, hc] <;> omega
      · rw [if_neg (show ¬ 2 ^ 62 - 1 < M by omega)]; simp [nU1, hc] <;> omega
  · rw [set_other _ _ ham]; exact k2a
  · intro j h1 h2 h3; rw [set_other _ _ h1, ← hs2, set_other _ _ h2, ← hs1, set_other _ _ h3]

def leftB (m e act : ℕ) : Stm := sq [
    .set 44 (B .and (v act) (B .and (B .lt (v m) (l (2 ^ 60))) (B .lt (l 0) (v e)))),
    .set m (.sel (v 44) (B .shl (v m) (l 1)) (v m)),
    .set e (.sel (v 44) (B .sub (v e) (l 1)) (v e))]

theorem norm_eq (m e act j : ℕ) (upper : Bool) :
    norm m e act j upper = sq [down m e act upper, down m e act upper, .loop j 62 (leftB m e act)] := rfl

open One.F32 in
theorem left_spec (m e act : ℕ) (hme : m ≠ e) (hm4 : m ≠ 44) (he4 : e ≠ 44) (ha4 : act ≠ 44) (hae : act ≠ e) (ham : act ≠ m)
    (s : S) (A M E : ℕ) (ha : (s.v act).toNat = A) (hA : A ≤ 1) (hm : (s.v m).toNat = M) (he : (s.v e).toNat = E) :
    let t := (leftB m e act).run 1 s
    ((t.v m).toNat, (t.v e).toNat) = (if A = 1 then nLeft (M, E) else (M, E)) ∧ (t.v act).toNat = A := by
  intro t
  simp only [t, leftB, sq, run_seq]
  generalize hs1 : (Stm.set 44 (B .and (v act) (B .and (B .lt (v m) (l (2 ^ 60))) (B .lt (l 0) (v e))))).run 1 s = s1
  generalize hs2 : (Stm.set m (Exp.sel (v 44) (B .shl (v m) (l 1)) (v m))).run 1 s1 = s2
  have c : ℕ := 0
  have k1 : (s1.v 44).toNat = A * ((if M < 2 ^ 60 then 1 else 0) * (if 0 < E then 1 else 0)) := by
    rw [← hs1, set_same]
    exact nv_and01 (nvv ha) (nv_and01 (nv_lt' (nvv hm) (nv_lit _ (by norm_num))) (nv_lt' (nv_lit _ (by norm_num)) (nvv he))
      (by split <;> omega) (by split <;> omega)) hA (by split <;> split <;> omega)
  have k1m : (s1.v m).toNat = M := by rw [← hs1, set_other _ _ hm4]; exact hm
  have k1e : (s1.v e).toNat = E := by rw [← hs1, set_other _ _ he4]; exact he
  have k1a : (s1.v act).toNat = A := by rw [← hs1, set_other _ _ ha4]; exact ha
  have k2 : (s2.v m).toNat = if A * ((if M < 2 ^ 60 then 1 else 0) * (if 0 < E then 1 else 0)) ≠ 0 then nv s1 (B .shl (v m) (l 1)) else M := by
    rw [← hs2, set_same, nv_sel (nvv k1), nvv k1m]
  have k2e : (s2.v e).toNat = E := by rw [← hs2, set_other _ _ (Ne.symm hme)]; exact k1e
  have k244 : (s2.v 44).toNat = A * ((if M < 2 ^ 60 then 1 else 0) * (if 0 < E then 1 else 0)) := by
    rw [← hs2, set_other _ _ (Ne.symm hm4)]; exact k1
  have k2a : (s2.v act).toNat = A := by rw [← hs2, set_other _ _ ham]; exact k1a
  refine ⟨?_, ?_⟩
  · rw [set_other _ _ hme, k2, set_same, nv_sel (nvv k244)]
    rcases (show A = 0 ∨ A = 1 by omega) with h0 | h0 <;> rw [h0]
    · simp [nvv k2e]
    · rw [if_pos rfl]; unfold nLeft
      by_cases hc : M < 2 ^ 60 ∧ 1 ≤ E
      · rw [if_pos (by simp; omega), if_pos (by simp; omega), nv_shl (nvv k1m) (nv_lit _ (by norm_num)) (by omega),
          nv_sub (nvv k2e) (nv_lit _ (by norm_num)) (by omega), if_pos hc]
        refine Prod.ext ?_ ?_ <;> simp <;> omega
      · rw [if_neg (by by_cases h1 : M < 2 ^ 60 <;> by_cases h2 : 0 < E <;> simp [h1, h2] <;> omega),
          if_neg (by by_cases h1 : M < 2 ^ 60 <;> by_cases h2 : 0 < E <;> simp [h1, h2] <;> omega), nvv k2e, if_neg hc]
  · rw [set_other _ _ hae, k2a]

theorem norm_frame (m e act j : ℕ) (upper : Bool) (k : ℕ) (h1 : k ≠ m) (h2 : k ≠ e) (h3 : k ≠ 44) (h4 : k ≠ j) (s : S) :
    ((norm m e act j upper).run 1 s).v k = s.v k := by
  apply run_other
  simp [norm, down, sq, wr, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]

theorem down_frame (m e act : ℕ) (upper : Bool) (k : ℕ) (h1 : k ≠ m) (h2 : k ≠ e) (h3 : k ≠ 44) (s : S) :
    ((down m e act upper).run 1 s).v k = s.v k := by
  apply run_other
  simp [down, sq, wr, Ne.symm h1, Ne.symm h2, Ne.symm h3]

open One.F32 in
/-- **the program's `norm` is `normL` / `normU`** (when `act` is 1; nothing when it is 0) -/
theorem norm_spec (m e act j : ℕ) (upper : Bool) (hme : m ≠ e) (hm4 : m ≠ 44) (he4 : e ≠ 44) (ha4 : act ≠ 44) (hae : act ≠ e)
    (ham : act ≠ m) (hjm : j ≠ m) (hje : j ≠ e) (hja : j ≠ act) (hj4 : j ≠ 44)
    (s : S) (A M E : ℕ) (ha : (s.v act).toNat = A) (hA : A ≤ 1) (hm : (s.v m).toNat = M) (he : (s.v e).toNat = E)
    (hM : M + 2 < 2 ^ 64) (hE : E + 2 < 2 ^ 64) :
    let t := (norm m e act j upper).run 1 s
    ((t.v m).toNat, (t.v e).toNat) = (if A = 1 then (if upper then normU else normL) (M, E) else (M, E)) ∧ (t.v act).toNat = A := by
  intro t
  simp only [t, norm_eq, sq, run_seq]
  obtain ⟨d1, d1a, _⟩ := down_spec m e act upper hme hm4 he4 ha4 hae ham s A M E ha hA hm he (by omega) (by omega)
  generalize hs1 : (down m e act upper).run 1 s = s1 at d1 d1a
  have q1 := congrArg Prod.fst d1
  have q2 := congrArg Prod.snd d1
  simp only at q1 q2
  -- the second step
  have b1 : (s1.v m).toNat + 1 < 2 ^ 64 ∧ (s1.v e).toNat + 1 < 2 ^ 64 := by
    rw [q1, q2]
    split
    · cases upper <;> simp only [nL1, nU1, if_true, Bool.false_eq_true, if_false] <;> split <;> simp <;> omega
    · simp; omega
  obtain ⟨d2, d2a, _⟩ := down_spec m e act upper hme hm4 he4 ha4 hae ham s1 A _ _ d1a hA rfl rfl b1.1 b1.2
  generalize hs2 : (down m e act upper).run 1 s1 = s2 at d2 d2a
  -- the loop
  have L := loop_inv j 62 (leftB m e act)
    (fun k t => (t.v act).toNat = A ∧ ((t.v m).toNat, (t.v e).toNat) = (if A = 1 then nLeft^[k] ((s2.v m).toNat, (s2.v e).toNat) else ((s2.v m).toNat, (s2.v e).toNat)))
    s2 ⟨d2a, by split <;> rfl⟩ (by
      intro k _ t ⟨ta, tp⟩
      have ta' : ((t.setV j (BitVec.ofNat 64 k)).v act).toNat = A := by rw [setV_v, if_neg (Ne.symm hja)]; exact ta
      obtain ⟨l1, l2⟩ := left_spec m e act hme hm4 he4 ha4 hae ham _ A _ _ ta' hA rfl rfl
      refine ⟨l2, ?_⟩
      rw [l1]; simp only [setV_v, if_neg (Ne.symm hjm), if_neg (Ne.symm hje)]
      rw [tp]; split
      · rw [Function.iterate_succ_apply']
      · rfl)
  obtain ⟨La, Lp⟩ := L
  refine ⟨?_, La⟩
  refine Lp.trans ?_
  rcases (show A = 0 ∨ A = 1 by omega) with h0 | h0 <;> subst h0
  · simp only [show (0:ℕ) ≠ 1 by omega, if_false] at d1 d2 ⊢
    exact d2.trans d1
  · simp only [if_true] at d1 d2 ⊢
    rw [d2, d1]
    cases upper
    · simp only [Bool.false_eq_true, if_false]; unfold normL; rfl
    · simp only [if_true]; unfold normU; rfl

/-! ## Whole-number pieces: the product by M and the square -/

theorem mulq_arith (M P t : ℕ) (ht : 25 ≤ t) :
    (M * (P / 2 ^ 31) * 2 ^ 6 + M * (P % 2 ^ 31) / 2 ^ 25) / 2 ^ (t - 25) = M * P / 2 ^ t := by
  have e1 : M * P = M * (P % 2 ^ 31) + (M * (P / 2 ^ 31) * 2 ^ 6) * 2 ^ 25 := by
    have := Nat.div_add_mod P (2 ^ 31)
    calc M * P = M * (2 ^ 31 * (P / 2 ^ 31) + P % 2 ^ 31) := by rw [this]
      _ = _ := by ring
  have e2 : M * P / 2 ^ 25 = M * (P / 2 ^ 31) * 2 ^ 6 + M * (P % 2 ^ 31) / 2 ^ 25 := by
    rw [e1, Nat.add_mul_div_right _ _ (by positivity)]; ring
  rw [← e2, Nat.div_div_eq_div_mul, ← pow_add, show 25 + (t - 25) = t by omega]

theorem nv_mulq {s : S} {Me Pe te : Exp} {M P t : ℕ} (hM : nv s Me = M) (hP : nv s Pe = P) (ht : nv s te = t)
    (hM2 : M < 2 ^ 24) (hP2 : P < 2 ^ 63) (ht2 : 25 ≤ t) : nv s (mulq Me Pe te) = M * P / 2 ^ t := by
  have ha : P / 2 ^ 31 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hP2)
  have hb : P % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by positivity)
  have h1 : M * (P / 2 ^ 31) < 2 ^ 56 := lt_of_lt_of_le (Nat.mul_lt_mul'' hM2 ha) (by norm_num)
  have h2 : M * (P % 2 ^ 31) < 2 ^ 55 := lt_of_lt_of_le (Nat.mul_lt_mul'' hM2 hb) (by norm_num)
  have h3 : M * (P % 2 ^ 31) / 2 ^ 25 < 2 ^ 30 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact h2)
  unfold mulq
  rw [nv_shr (nv_add (nv_shl (nv_mul hM (nv_shr hP (nv_lit _ (by norm_num))) (by omega)) (nv_lit _ (by norm_num)) (by omega))
    (nv_shr (nv_mul hM (nv_mask hP 31 (by norm_num)) (by omega)) (nv_lit _ (by norm_num))) (by omega))
    (nv_sub ht (nv_lit _ (by norm_num)) ht2)]
  exact mulq_arith M P t ht2

theorem sqfl_arith (h l : ℕ) :
    (h * 2 ^ 31 + l) * (h * 2 ^ 31 + l) / 2 ^ 61 = 2 * (h * h) + (2 * (h * l) + l * l / 2 ^ 31) / 2 ^ 30 := by
  have e : (h * 2 ^ 31 + l) * (h * 2 ^ 31 + l) = (2 * (h * l) * 2 ^ 31 + l * l) + 2 * (h * h) * 2 ^ 61 := by ring
  have e2 : (2 * (h * l) * 2 ^ 31 + l * l) / 2 ^ 61 = (2 * (h * l) + l * l / 2 ^ 31) / 2 ^ 30 := by
    rw [show (2:ℕ) ^ 61 = 2 ^ 31 * 2 ^ 30 by norm_num, ← Nat.div_div_eq_div_mul, Nat.add_comm,
      Nat.add_mul_div_right _ _ (by positivity), Nat.add_comm]
  rw [e, Nat.add_mul_div_right _ _ (by positivity), e2]; exact Nat.add_comm _ _

theorem nv_sqfl {s : S} {He Le : Exp} {H L : ℕ} (hH : nv s He = H) (hL : nv s Le = L) (hH2 : H ≤ 2 ^ 31) (hL2 : L < 2 ^ 31) :
    nv s (sqfl He Le) = (H * 2 ^ 31 + L) * (H * 2 ^ 31 + L) / 2 ^ 61 := by
  have hHH : H * H ≤ 2 ^ 62 := le_trans (Nat.mul_le_mul hH2 hH2) (by norm_num)
  have hHL : H * L < 2 ^ 62 := lt_of_le_of_lt (Nat.mul_le_mul_right L hH2) (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hL2 (by positivity)) (by norm_num))
  have hLL : L * L < 2 ^ 62 := lt_of_lt_of_le (Nat.mul_lt_mul'' hL2 hL2) (by norm_num)
  have hLL2 : L * L / 2 ^ 31 < 2 ^ 31 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hLL)
  have hx : (2 * (H * L) + L * L / 2 ^ 31) / 2 ^ 30 < 2 ^ 34 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; omega)
  unfold sqfl
  rw [nv_add (nv_mul (nv_lit _ (by norm_num)) (nv_mul hH hH (by omega)) (by omega))
    (nv_shr (nv_add (nv_mul (nv_lit _ (by norm_num)) (nv_mul hH hL (by omega)) (by omega))
      (nv_shr (nv_mul hL hL (by omega)) (nv_lit _ (by norm_num))) (by omega)) (nv_lit _ (by norm_num))) (by omega)]
  exact (sqfl_arith H L).symm

/-! ## The fields of x -/

open One.F32 in
theorem frac_lt (x : BitVec 32) : F32.frac x < 2 ^ 23 := by unfold F32.frac; omega
open One.F32 in
theorem e1_lt (x : BitVec 32) : e1 x < 256 := by have := x.isLt; unfold e1 F32.expo; omega
open One.F32 in
theorem sg_eq (x : BitVec 32) : x.toNat / 2 ^ 31 = sgN x := by
  have := x.isLt; unfold sgN F32.neg; split <;> simp_all <;> omega
open One.F32 in
theorem mant_eq (x : BitVec 32) : (if F32.expo x ≠ 0 then F32.frac x + 8388608 else F32.frac x) = emant x := by
  unfold emant; split_ifs <;> omega
open One.F32 in
theorem e1_eq (x : BitVec 32) : (if F32.expo x ≠ 0 then F32.expo x else 1) = e1 x := by
  unfold e1; split_ifs <;> omega

open One.F32 in
theorem pre_spec (s : S) (x : BitVec 32) (h0 : (s.v 0).toNat = x.toNat) :
    let t := pre.run 1 s
    (t.v 2).toNat = F32.expo x ∧ (t.v 3).toNat = F32.frac x ∧ (t.v 4).toNat = sgN x ∧ (t.v 5).toNat = emant x ∧
    (t.v 6).toNat = e1 x ∧ (t.v 7).toNat = sN x ∧ (t.v 8).toNat = tN x ∧ (t.v 9).toNat = F ∧ (t.v 10).toNat = F := by
  intro t
  simp only [t, pre, sq, run_seq]
  generalize pe1 : (Stm.set 2 (B .and (B .shr (v 0) (l 23)) (l 255))).run 1 s = p1
  have p1_2 : (p1.v 2).toNat = F32.expo x := by rw [← pe1, set_same]; exact nv_mask (k := 8) (nv_shr (nvv h0) (nv_lit _ (by norm_num))) (by norm_num)
  have p1_0 : (p1.v 0).toNat = x.toNat := by rw [← pe1, set_other _ _ (by decide)]; exact h0
  generalize pe2 : (Stm.set 3 (B .and (v 0) (l 8388607))).run 1 p1 = p2
  have p2_3 : (p2.v 3).toNat = F32.frac x := by rw [← pe2, set_same]; exact nv_mask (k := 23) (nvv p1_0) (by norm_num)
  have p2_2 : (p2.v 2).toNat = F32.expo x := by rw [← pe2, set_other _ _ (by decide)]; exact p1_2
  have p2_0 : (p2.v 0).toNat = x.toNat := by rw [← pe2, set_other _ _ (by decide)]; exact p1_0
  generalize pe3 : (Stm.set 4 (B .shr (v 0) (l 31))).run 1 p2 = p3
  have p3_4 : (p3.v 4).toNat = sgN x := by rw [← pe3, set_same]; exact (nv_shr (nvv p2_0) (nv_lit _ (by norm_num))).trans (sg_eq x)
  have p3_3 : (p3.v 3).toNat = F32.frac x := by rw [← pe3, set_other _ _ (by decide)]; exact p2_3
  have p3_2 : (p3.v 2).toNat = F32.expo x := by rw [← pe3, set_other _ _ (by decide)]; exact p2_2
  generalize pe4 : (Stm.set 5 (.sel (v 2) (B .add (v 3) (l 8388608)) (v 3))).run 1 p3 = p4
  have p4_5 : (p4.v 5).toNat = emant x := by rw [← pe4, set_same]; exact by rw [nv_sel (nvv p3_2), nv_add (nvv p3_3) (nv_lit _ (by norm_num)) (by have := frac_lt x; omega), nvv p3_3]; exact mant_eq x
  have p4_4 : (p4.v 4).toNat = sgN x := by rw [← pe4, set_other _ _ (by decide)]; exact p3_4
  have p4_3 : (p4.v 3).toNat = F32.frac x := by rw [← pe4, set_other _ _ (by decide)]; exact p3_3
  have p4_2 : (p4.v 2).toNat = F32.expo x := by rw [← pe4, set_other _ _ (by decide)]; exact p3_2
  generalize pe5 : (Stm.set 6 (.sel (v 2) (v 2) (l 1))).run 1 p4 = p5
  have p5_6 : (p5.v 6).toNat = e1 x := by rw [← pe5, set_same]; exact by rw [nv_sel (nvv p4_2), nvv p4_2, nv_lit _ (by norm_num)]; exact e1_eq x
  have p5_5 : (p5.v 5).toNat = emant x := by rw [← pe5, set_other _ _ (by decide)]; exact p4_5
  have p5_4 : (p5.v 4).toNat = sgN x := by rw [← pe5, set_other _ _ (by decide)]; exact p4_4
  have p5_3 : (p5.v 3).toNat = F32.frac x := by rw [← pe5, set_other _ _ (by decide)]; exact p4_3
  have p5_2 : (p5.v 2).toNat = F32.expo x := by rw [← pe5, set_other _ _ (by decide)]; exact p4_2
  generalize pe6 : (Stm.set 7 (tsub (v 6) (l 125))).run 1 p5 = p6
  have p6_7 : (p6.v 7).toNat = sN x := by rw [← pe6, set_same]; exact nv_tsub (nvv p5_6) (nv_lit _ (by norm_num))
  have p6_6 : (p6.v 6).toNat = e1 x := by rw [← pe6, set_other _ _ (by decide)]; exact p5_6
  have p6_5 : (p6.v 5).toNat = emant x := by rw [← pe6, set_other _ _ (by decide)]; exact p5_5
  have p6_4 : (p6.v 4).toNat = sgN x := by rw [← pe6, set_other _ _ (by decide)]; exact p5_4
  have p6_3 : (p6.v 3).toNat = F32.frac x := by rw [← pe6, set_other _ _ (by decide)]; exact p5_3
  have p6_2 : (p6.v 2).toNat = F32.expo x := by rw [← pe6, set_other _ _ (by decide)]; exact p5_2
  generalize pe7 : (Stm.set 8 (B .sub (B .add (l 150) (v 7)) (v 6))).run 1 p6 = p7
  have p7_8 : (p7.v 8).toNat = tN x := by rw [← pe7, set_same]; exact nv_sub (nv_add (nv_lit _ (by norm_num)) (nvv p6_7) (by have := e1_lt x; unfold sN; omega)) (nvv p6_6) (by have := e1_lt x; unfold sN; omega)
  have p7_7 : (p7.v 7).toNat = sN x := by rw [← pe7, set_other _ _ (by decide)]; exact p6_7
  have p7_6 : (p7.v 6).toNat = e1 x := by rw [← pe7, set_other _ _ (by decide)]; exact p6_6
  have p7_5 : (p7.v 5).toNat = emant x := by rw [← pe7, set_other _ _ (by decide)]; exact p6_5
  have p7_4 : (p7.v 4).toNat = sgN x := by rw [← pe7, set_other _ _ (by decide)]; exact p6_4
  have p7_3 : (p7.v 3).toNat = F32.frac x := by rw [← pe7, set_other _ _ (by decide)]; exact p6_3
  have p7_2 : (p7.v 2).toNat = F32.expo x := by rw [← pe7, set_other _ _ (by decide)]; exact p6_2
  generalize pe8 : (Stm.set 9 (l F)).run 1 p7 = p8
  have p8_9 : (p8.v 9).toNat = F := by rw [← pe8, set_same]; exact nv_lit _ (by unfold F; norm_num)
  have p8_8 : (p8.v 8).toNat = tN x := by rw [← pe8, set_other _ _ (by decide)]; exact p7_8
  have p8_7 : (p8.v 7).toNat = sN x := by rw [← pe8, set_other _ _ (by decide)]; exact p7_7
  have p8_6 : (p8.v 6).toNat = e1 x := by rw [← pe8, set_other _ _ (by decide)]; exact p7_6
  have p8_5 : (p8.v 5).toNat = emant x := by rw [← pe8, set_other _ _ (by decide)]; exact p7_5
  have p8_4 : (p8.v 4).toNat = sgN x := by rw [← pe8, set_other _ _ (by decide)]; exact p7_4
  have p8_3 : (p8.v 3).toNat = F32.frac x := by rw [← pe8, set_other _ _ (by decide)]; exact p7_3
  have p8_2 : (p8.v 2).toNat = F32.expo x := by rw [← pe8, set_other _ _ (by decide)]; exact p7_2
  generalize pe9 : (Stm.set 10 (l F)).run 1 p8 = sf
  have p9_10 : (sf.v 10).toNat = F := by rw [← pe9, set_same]; exact nv_lit _ (by unfold F; norm_num)
  have p9_9 : (sf.v 9).toNat = F := by rw [← pe9, set_other _ _ (by decide)]; exact p8_9
  have p9_8 : (sf.v 8).toNat = tN x := by rw [← pe9, set_other _ _ (by decide)]; exact p8_8
  have p9_7 : (sf.v 7).toNat = sN x := by rw [← pe9, set_other _ _ (by decide)]; exact p8_7
  have p9_6 : (sf.v 6).toNat = e1 x := by rw [← pe9, set_other _ _ (by decide)]; exact p8_6
  have p9_5 : (sf.v 5).toNat = emant x := by rw [← pe9, set_other _ _ (by decide)]; exact p8_5
  have p9_4 : (sf.v 4).toNat = sgN x := by rw [← pe9, set_other _ _ (by decide)]; exact p8_4
  have p9_3 : (sf.v 3).toNat = F32.frac x := by rw [← pe9, set_other _ _ (by decide)]; exact p8_3
  have p9_2 : (sf.v 2).toNat = F32.expo x := by rw [← pe9, set_other _ _ (by decide)]; exact p8_2
  exact ⟨p9_2, p9_3, p9_4, p9_5, p9_6, p9_7, p9_8, p9_9, p9_10⟩

/-! ## Seventeen Horner steps -/

def hc (M t sg : ℕ) (k : ℕ) : ℕ × ℕ := times k (fun k p => One.F32.cstep M t sg p (17 - k)) (F, F)

theorem chain_hc (M t sg : ℕ) : One.F32.chain M t sg = hc M t sg 17 := rfl

theorem half_le (M P t : ℕ) (h : 2 * M ≤ 2 ^ t) : M * P / 2 ^ t ≤ P / 2 := by
  have a : M * P / 2 ^ t * 2 ^ t ≤ M * P := Nat.div_mul_le_self _ _
  have b : (M * P / 2 ^ t * 2) * 2 ^ t ≤ P * 2 ^ t := by nlinarith
  have c : M * P / 2 ^ t * 2 ≤ P := Nat.le_of_mul_le_mul_right b (by positivity)
  exact (Nat.le_div_iff_mul_le (by norm_num)).2 c

theorem q_lt (M P t i : ℕ) (hM : M < 2 ^ 24) (hP : P < 2 ^ 63) (ht : 25 ≤ t) : M * P / 2 ^ t / i < 2 ^ 62 := by
  have a : M * P < 2 ^ 25 * 2 ^ 62 := lt_of_lt_of_le (Nat.mul_lt_mul'' hM hP) (by norm_num)
  have b : M * P / 2 ^ t ≤ M * P / 2 ^ 25 := Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) ht) (by positivity)
  have c : M * P / 2 ^ 25 < 2 ^ 62 := Nat.div_lt_of_lt_mul a
  exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt b c)

theorem hc_bound (M t sg : ℕ) (h : 2 * M ≤ 2 ^ t) :
    ∀ k ≤ 16, (hc M t sg k).1 ≤ 3 * 2 ^ 61 ∧ (hc M t sg k).2 ≤ 3 * 2 ^ 61 := by
  intro k hk
  induction k with
  | zero => simp [hc, F]
  | succ k ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    rw [show hc M t sg (k + 1) = One.F32.cstep M t sg (hc M t sg k) (17 - k) from rfl]
    generalize hc M t sg k = P at *
    have l1 : M * P.1 / 2 ^ t / (17 - k) ≤ P.1 / 2 / 2 :=
      le_trans (Nat.div_le_div_right (half_le M P.1 t h)) (Nat.div_le_div_left (by omega) (by norm_num))
    have l2 : M * P.2 / 2 ^ t / (17 - k) ≤ P.2 / 2 / 2 :=
      le_trans (Nat.div_le_div_right (half_le M P.2 t h)) (Nat.div_le_div_left (by omega) (by norm_num))
    unfold One.F32.cstep; split
    · simp only; unfold F at *; omega
    · constructor <;> exact le_trans (Nat.sub_le _ _) (by norm_num)

theorem hc_17 (M t sg : ℕ) (h : 2 * M ≤ 2 ^ t) : (hc M t sg 17).1 < 2 ^ 63 ∧ (hc M t sg 17).2 < 2 ^ 63 := by
  obtain ⟨i1, i2⟩ := hc_bound M t sg h 16 le_rfl
  rw [show hc M t sg 17 = One.F32.cstep M t sg (hc M t sg 16) (17 - 16) from rfl]
  generalize hc M t sg 16 = P at *
  have l1 : M * P.1 / 2 ^ t / (17 - 16) ≤ P.1 / 2 := by simpa using half_le M P.1 t h
  have l2 : M * P.2 / 2 ^ t / (17 - 16) ≤ P.2 / 2 := by simpa using half_le M P.2 t h
  unfold One.F32.cstep; split
  · simp only; unfold F at *; omega
  · constructor <;> exact lt_of_le_of_lt (Nat.sub_le _ _) (by norm_num)

theorem horner_spec (s : S) (k sg M t L U : ℕ) (hk : k < 17) (hsg : sg ≤ 1) (hM : M < 2 ^ 24) (ht : 25 ≤ t)
    (hL : L < 2 ^ 63) (hU : U < 2 ^ 63)
    (h4 : (s.v 4).toNat = sg) (h5 : (s.v 5).toNat = M) (h8 : (s.v 8).toNat = t) (h9 : (s.v 9).toNat = L)
    (h10 : (s.v 10).toNat = U) (h11 : (s.v 11).toNat = k) :
    let r := horner.run 1 s
    ((r.v 9).toNat, (r.v 10).toNat) = One.F32.cstep M t sg (L, U) (17 - k) := by
  intro r
  have hqL := q_lt M L t (17 - k) hM hL ht
  have hqU := q_lt M U t (17 - k) hM hU ht
  simp only [r, horner, sq, run_seq]
  generalize qe1 : (Stm.set 12 (B .sub (l 17) (v 11))).run 1 s = q1
  have q1_12 : (q1.v 12).toNat = 17 - k := by rw [← qe1, set_same]; exact nv_sub (nv_lit _ (by norm_num)) (nvv h11) (by omega)
  have q1_4 : (q1.v 4).toNat = sg := by rw [← qe1, set_other _ _ (by decide)]; exact h4
  have q1_5 : (q1.v 5).toNat = M := by rw [← qe1, set_other _ _ (by decide)]; exact h5
  have q1_8 : (q1.v 8).toNat = t := by rw [← qe1, set_other _ _ (by decide)]; exact h8
  have q1_9 : (q1.v 9).toNat = L := by rw [← qe1, set_other _ _ (by decide)]; exact h9
  have q1_10 : (q1.v 10).toNat = U := by rw [← qe1, set_other _ _ (by decide)]; exact h10
  generalize qe2 : (Stm.set 13 (B .div (mulq (v 5) (v 9) (v 8)) (v 12))).run 1 q1 = q2
  have q2_13 : (q2.v 13).toNat = M * L / 2 ^ t / (17 - k) := by rw [← qe2, set_same]; exact nv_div (nv_mulq (nvv q1_5) (nvv q1_9) (nvv q1_8) hM hL ht) (nvv q1_12)
  have q2_12 : (q2.v 12).toNat = 17 - k := by rw [← qe2, set_other _ _ (by decide)]; exact q1_12
  have q2_4 : (q2.v 4).toNat = sg := by rw [← qe2, set_other _ _ (by decide)]; exact q1_4
  have q2_5 : (q2.v 5).toNat = M := by rw [← qe2, set_other _ _ (by decide)]; exact q1_5
  have q2_8 : (q2.v 8).toNat = t := by rw [← qe2, set_other _ _ (by decide)]; exact q1_8
  have q2_9 : (q2.v 9).toNat = L := by rw [← qe2, set_other _ _ (by decide)]; exact q1_9
  have q2_10 : (q2.v 10).toNat = U := by rw [← qe2, set_other _ _ (by decide)]; exact q1_10
  generalize qe3 : (Stm.set 14 (B .div (mulq (v 5) (v 10) (v 8)) (v 12))).run 1 q2 = q3
  have q3_14 : (q3.v 14).toNat = M * U / 2 ^ t / (17 - k) := by rw [← qe3, set_same]; exact nv_div (nv_mulq (nvv q2_5) (nvv q2_10) (nvv q2_8) hM hU ht) (nvv q2_12)
  have q3_13 : (q3.v 13).toNat = M * L / 2 ^ t / (17 - k) := by rw [← qe3, set_other _ _ (by decide)]; exact q2_13
  have q3_4 : (q3.v 4).toNat = sg := by rw [← qe3, set_other _ _ (by decide)]; exact q2_4
  have q3_9 : (q3.v 9).toNat = L := by rw [← qe3, set_other _ _ (by decide)]; exact q2_9
  have q3_10 : (q3.v 10).toNat = U := by rw [← qe3, set_other _ _ (by decide)]; exact q2_10
  generalize qe4 : (Stm.set 15 (.sel (v 4) (tsub (l F) (B .add (v 14) (l 1))) (B .add (l F) (v 13)))).run 1 q3 = q4
  have q4_15 : (q4.v 15).toNat = if sg ≠ 0 then F - (M * U / 2 ^ t / (17 - k) + 1) else F + M * L / 2 ^ t / (17 - k) := by rw [← qe4, set_same]; exact by rw [nv_sel (nvv q3_4), nv_tsub (nv_lit _ (by unfold F; norm_num)) (nv_add (nvv q3_14) (nv_lit _ (by norm_num)) (by unfold F at *; omega)), nv_add (nv_lit _ (by unfold F; norm_num)) (nvv q3_13) (by unfold F at *; omega)]
  have q4_14 : (q4.v 14).toNat = M * U / 2 ^ t / (17 - k) := by rw [← qe4, set_other _ _ (by decide)]; exact q3_14
  have q4_13 : (q4.v 13).toNat = M * L / 2 ^ t / (17 - k) := by rw [← qe4, set_other _ _ (by decide)]; exact q3_13
  have q4_4 : (q4.v 4).toNat = sg := by rw [← qe4, set_other _ _ (by decide)]; exact q3_4
  have q4_9 : (q4.v 9).toNat = L := by rw [← qe4, set_other _ _ (by decide)]; exact q3_9
  have q4_10 : (q4.v 10).toNat = U := by rw [← qe4, set_other _ _ (by decide)]; exact q3_10
  generalize qe5 : (Stm.set 10 (.sel (v 4) (tsub (l F) (v 13)) (B .add (B .add (l F) (v 14)) (l 1)))).run 1 q4 = q5
  have q5_10 : (q5.v 10).toNat = if sg ≠ 0 then F - M * L / 2 ^ t / (17 - k) else F + M * U / 2 ^ t / (17 - k) + 1 := by rw [← qe5, set_same]; exact by rw [nv_sel (nvv q4_4), nv_tsub (nv_lit _ (by unfold F; norm_num)) (nvv q4_13), nv_add (nv_add (nv_lit _ (by unfold F; norm_num)) (nvv q4_14) (by unfold F at *; omega)) (nv_lit _ (by norm_num)) (by unfold F at *; omega)]
  have q5_15 : (q5.v 15).toNat = if sg ≠ 0 then F - (M * U / 2 ^ t / (17 - k) + 1) else F + M * L / 2 ^ t / (17 - k) := by rw [← qe5, set_other _ _ (by decide)]; exact q4_15
  have q5_9 : (q5.v 9).toNat = L := by rw [← qe5, set_other _ _ (by decide)]; exact q4_9
  generalize qe6 : (Stm.set 9 (v 15)).run 1 q5 = sf
  have q6_9 : (sf.v 9).toNat = if sg ≠ 0 then F - (M * U / 2 ^ t / (17 - k) + 1) else F + M * L / 2 ^ t / (17 - k) := by rw [← qe6, set_same]; exact nvv q5_15
  have q6_10 : (sf.v 10).toNat = if sg ≠ 0 then F - M * L / 2 ^ t / (17 - k) else F + M * U / 2 ^ t / (17 - k) + 1 := by rw [← qe6, set_other _ _ (by decide)]; exact q5_10
  rw [q6_9, q6_10]
  unfold One.F32.cstep F
  rcases (show sg = 0 ∨ sg = 1 by omega) with h | h <;> subst h <;> simp

theorem hloop_spec (s : S) (sg M t : ℕ) (hsg : sg ≤ 1) (hM : M < 2 ^ 24) (ht : 25 ≤ t) (hMt : 2 * M ≤ 2 ^ t)
    (h4 : (s.v 4).toNat = sg) (h5 : (s.v 5).toNat = M) (h8 : (s.v 8).toNat = t) (h9 : (s.v 9).toNat = F)
    (h10 : (s.v 10).toNat = F) :
    let r := (Stm.loop 11 17 horner).run 1 s
    ((r.v 9).toNat, (r.v 10).toNat) = hc M t sg 17 := by
  intro r
  have L := loop_inv 11 17 horner
    (fun k r => (r.v 4 = s.v 4 ∧ r.v 5 = s.v 5 ∧ r.v 8 = s.v 8) ∧ ((r.v 9).toNat, (r.v 10).toNat) = hc M t sg k) s
    ⟨⟨rfl, rfl, rfl⟩, by rw [h9, h10]; rfl⟩ (by
      intro k hk r ⟨⟨f4, f5, f8⟩, fp⟩
      obtain ⟨b1, b2⟩ := hc_bound M t sg hMt k (by omega)
      have e9 : (r.v 9).toNat = (hc M t sg k).1 := by rw [← fp]
      have e10 : (r.v 10).toNat = (hc M t sg k).2 := by rw [← fp]
      have := horner_spec (r.setV 11 (BitVec.ofNat 64 k)) k sg M t (hc M t sg k).1 (hc M t sg k).2 hk hsg hM ht (by omega) (by omega)
        (by simp [f4, h4]) (by simp [f5, h5]) (by simp [f8, h8]) (by simp [e9]) (by simp [e10])
        (by simp; omega)
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [run_other horner 4 (by decide)]; simp [f4]
      · rw [run_other horner 5 (by decide)]; simp [f5]
      · rw [run_other horner 8 (by decide)]; simp [f8]
      · rw [this]; rfl)
  exact L.2

/-! ## After Horner: m 2^(e - 2^17) for both sides -/

theorem post_spec (s : S) (L U : ℕ) (h9 : (s.v 9).toNat = L) (h10 : (s.v 10).toNat = U) (hL : L < 2 ^ 63) (hU : U < 2 ^ 63) :
    let r := post.run 1 s
    ((r.v 16).toNat, (r.v 17).toNat) = One.F32.normL (L - 1, Bs - 62) ∧
    ((r.v 18).toNat, (r.v 19).toNat) = One.F32.normU (U + 1, Bs - 62) ∧ (r.v 22).toNat = 0 := by
  intro r
  simp only [r, post, sq, run_seq]
  generalize oe1 : (Stm.set 16 (tsub (v 9) (l 1))).run 1 s = o1
  have o1_16 : (o1.v 16).toNat = L - 1 := by rw [← oe1, set_same]; exact nv_tsub (nvv h9) (nv_lit _ (by norm_num))
  have o1_10 : (o1.v 10).toNat = U := by rw [← oe1, set_other _ _ (by decide)]; exact h10
  generalize oe2 : (Stm.set 17 (l (Bs - 62))).run 1 o1 = o2
  have o2_17 : (o2.v 17).toNat = Bs - 62 := by rw [← oe2, set_same]; exact nv_lit _ (by unfold Bs; norm_num)
  have o2_16 : (o2.v 16).toNat = L - 1 := by rw [← oe2, set_other _ _ (by decide)]; exact o1_16
  have o2_10 : (o2.v 10).toNat = U := by rw [← oe2, set_other _ _ (by decide)]; exact o1_10
  generalize oe3 : (Stm.set 18 (B .add (v 10) (l 1))).run 1 o2 = o3
  have o3_18 : (o3.v 18).toNat = U + 1 := by rw [← oe3, set_same]; exact nv_add (nvv o2_10) (nv_lit _ (by norm_num)) (by omega)
  have o3_17 : (o3.v 17).toNat = Bs - 62 := by rw [← oe3, set_other _ _ (by decide)]; exact o2_17
  have o3_16 : (o3.v 16).toNat = L - 1 := by rw [← oe3, set_other _ _ (by decide)]; exact o2_16
  generalize oe4 : (Stm.set 19 (l (Bs - 62))).run 1 o3 = o4
  have o4_19 : (o4.v 19).toNat = Bs - 62 := by rw [← oe4, set_same]; exact nv_lit _ (by unfold Bs; norm_num)
  have o4_18 : (o4.v 18).toNat = U + 1 := by rw [← oe4, set_other _ _ (by decide)]; exact o3_18
  have o4_17 : (o4.v 17).toNat = Bs - 62 := by rw [← oe4, set_other _ _ (by decide)]; exact o3_17
  have o4_16 : (o4.v 16).toNat = L - 1 := by rw [← oe4, set_other _ _ (by decide)]; exact o3_16
  generalize oe5 : (Stm.set 23 (l 1)).run 1 o4 = o5
  have o5_23 : (o5.v 23).toNat = 1 := by rw [← oe5, set_same]; exact nv_lit _ (by norm_num)
  have o5_19 : (o5.v 19).toNat = Bs - 62 := by rw [← oe5, set_other _ _ (by decide)]; exact o4_19
  have o5_18 : (o5.v 18).toNat = U + 1 := by rw [← oe5, set_other _ _ (by decide)]; exact o4_18
  have o5_17 : (o5.v 17).toNat = Bs - 62 := by rw [← oe5, set_other _ _ (by decide)]; exact o4_17
  have o5_16 : (o5.v 16).toNat = L - 1 := by rw [← oe5, set_other _ _ (by decide)]; exact o4_16
  have bb : Bs - 62 + 2 < 2 ^ 64 := by unfold Bs; norm_num
  obtain ⟨d1, a1⟩ := norm_spec 16 17 23 21 false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    o5 1 _ _ o5_23 le_rfl o5_16 o5_17 (by omega) bb
  have f18 := norm_frame 16 17 23 21 false 18 (by decide) (by decide) (by decide) (by decide) o5
  have f19 := norm_frame 16 17 23 21 false 19 (by decide) (by decide) (by decide) (by decide) o5
  generalize ho6 : (norm 16 17 23 21 false).run 1 o5 = o6 at d1 a1 f18 f19
  have g18 : (o6.v 18).toNat = U + 1 := by rw [f18]; exact o5_18
  have g19 : (o6.v 19).toNat = Bs - 62 := by rw [f19]; exact o5_19
  obtain ⟨d2, a2⟩ := norm_spec 18 19 23 21 true (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    o6 1 _ _ a1 le_rfl g18 g19 (by omega) bb
  have f16 := norm_frame 18 19 23 21 true 16 (by decide) (by decide) (by decide) (by decide) o6
  have f17 := norm_frame 18 19 23 21 true 17 (by decide) (by decide) (by decide) (by decide) o6
  generalize ho7 : (norm 18 19 23 21 true).run 1 o6 = o7 at d2 a2 f16 f17
  refine ⟨?_, ?_, ?_⟩
  · rw [set_other _ _ (by decide), set_other _ _ (by decide), f16, f17, d1]; rfl
  · rw [set_other _ _ (by decide), set_other _ _ (by decide), d2]; rfl
  · rw [set_same]; exact nv_lit _ (by norm_num)

/-! ## Eight rounds of squaring -/

theorem sq_le (M : ℕ) (hM : M ≤ 2 ^ 62) : M * M / 2 ^ 61 ≤ 2 ^ 63 :=
  Nat.div_le_of_le_mul (le_trans (Nat.mul_le_mul hM hM) (by norm_num))

theorem nv_sqfl' {s : S} {He Le : Exp} {M : ℕ} (hH : nv s He = M / 2 ^ 31) (hL : nv s Le = M % 2 ^ 31) (hM : M < 2 ^ 62 + 2) :
    nv s (sqfl He Le) = M * M / 2 ^ 61 := by
  rw [nv_sqfl hH hL (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))) (Nat.mod_lt _ (by norm_num)), Nat.div_add_mod']

open One.F32 in
theorem squareL_spec (s : S) (A M E : ℕ) (ha : (s.v 23).toNat = A) (hA : A ≤ 1) (hm : (s.v 16).toNat = M) (he : (s.v 17).toNat = E)
    (hM : M ≤ 2 ^ 62) (hE : E < 2 ^ 40) :
    let r := (square 16 17 23 21 false).run 1 s
    ((r.v 16).toNat, (r.v 17).toNat) = (if A = 1 then sqL (M, E) else (M, E)) := by
  intro r
  have h16 := hm; have h17 := he; have h23 := ha
  simp only [r, square, sq, run_seq, Bool.false_eq_true, ↓reduceIte]
  generalize we1 : (Stm.set 24 (B .shr (v 16) (l 31))).run 1 s = w1
  have w1_24 : (w1.v 24).toNat = M / 2 ^ 31 := by rw [← we1, set_same]; exact nv_shr (nvv h16) (nv_lit _ (by norm_num))
  have w1_16 : (w1.v 16).toNat = M := by rw [← we1, set_other _ _ (by decide)]; exact h16
  have w1_17 : (w1.v 17).toNat = E := by rw [← we1, set_other _ _ (by decide)]; exact h17
  have w1_23 : (w1.v 23).toNat = A := by rw [← we1, set_other _ _ (by decide)]; exact h23
  generalize we2 : (Stm.set 25 (B .and (v 16) (l (2 ^ 31 - 1)))).run 1 w1 = w2
  have w2_25 : (w2.v 25).toNat = M % 2 ^ 31 := by rw [← we2, set_same]; exact nv_mask (nvv w1_16) 31 (by norm_num)
  have w2_24 : (w2.v 24).toNat = M / 2 ^ 31 := by rw [← we2, set_other _ _ (by decide)]; exact w1_24
  have w2_16 : (w2.v 16).toNat = M := by rw [← we2, set_other _ _ (by decide)]; exact w1_16
  have w2_17 : (w2.v 17).toNat = E := by rw [← we2, set_other _ _ (by decide)]; exact w1_17
  have w2_23 : (w2.v 23).toNat = A := by rw [← we2, set_other _ _ (by decide)]; exact w1_23
  generalize we3 : (Stm.set 16 (.sel (v 23) (sqfl (v 24) (v 25)) (v 16))).run 1 w2 = w3
  have w3_16 : (w3.v 16).toNat = if A ≠ 0 then M * M / 2 ^ 61 else M := by rw [← we3, set_same]; exact by rw [nv_sel (nvv w2_23), nv_sqfl' (nvv w2_24) (nvv w2_25) (by have := sq_le M hM; omega), nvv w2_16]
  have w3_17 : (w3.v 17).toNat = E := by rw [← we3, set_other _ _ (by decide)]; exact w2_17
  have w3_23 : (w3.v 23).toNat = A := by rw [← we3, set_other _ _ (by decide)]; exact w2_23
  generalize we4 : (Stm.set 17 (.sel (v 23) (tsub (B .add (B .mul (l 2) (v 17)) (l 61)) (l Bs)) (v 17))).run 1 w3 = w4
  have w4_17 : (w4.v 17).toNat = if A ≠ 0 then 2 * E + 61 - Bs else E := by rw [← we4, set_same]; exact by rw [nv_sel (nvv w3_23), nv_tsub (nv_add (nv_mul (nv_lit _ (by norm_num)) (nvv w3_17) (by omega)) (nv_lit _ (by norm_num)) (by omega)) (nv_lit _ (by unfold Bs; norm_num)), nvv w3_17]
  have w4_16 : (w4.v 16).toNat = if A ≠ 0 then M * M / 2 ^ 61 else M := by rw [← we4, set_other _ _ (by decide)]; exact w3_16
  have w4_23 : (w4.v 23).toNat = A := by rw [← we4, set_other _ _ (by decide)]; exact w3_23
  have hb : (if A ≠ 0 then M * M / 2 ^ 61 else M) + 2 < 2 ^ 64 := by have := sq_le M hM; split <;> omega
  have hb2 : (if A ≠ 0 then 2 * E + 61 - Bs else E) + 2 < 2 ^ 64 := by split <;> omega
  obtain ⟨d, _⟩ := norm_spec 16 17 23 21 false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    w4 A _ _ w4_23 hA w4_16 w4_17 hb hb2
  rw [d]
  rcases (show A = 0 ∨ A = 1 by omega) with h | h <;> subst h
  · simp
  · simp only [if_true, show (1:ℕ) ≠ 0 by omega, if_true, sqL]; rfl

open One.F32 in
theorem squareU_spec (s : S) (A M E : ℕ) (ha : (s.v 23).toNat = A) (hA : A ≤ 1) (hm : (s.v 18).toNat = M) (he : (s.v 19).toNat = E)
    (hM : M ≤ 2 ^ 62) (hE : E < 2 ^ 40) :
    let r := (square 18 19 23 21 true).run 1 s
    ((r.v 18).toNat, (r.v 19).toNat) = (if A = 1 then sqU (M, E) else (M, E)) := by
  intro r
  have h18 := hm; have h19 := he; have h23 := ha
  simp only [r, square, sq, run_seq, Bool.false_eq_true, ↓reduceIte]
  generalize we1 : (Stm.set 24 (B .shr (v 18) (l 31))).run 1 s = w1
  have w1_24 : (w1.v 24).toNat = M / 2 ^ 31 := by rw [← we1, set_same]; exact nv_shr (nvv h18) (nv_lit _ (by norm_num))
  have w1_18 : (w1.v 18).toNat = M := by rw [← we1, set_other _ _ (by decide)]; exact h18
  have w1_19 : (w1.v 19).toNat = E := by rw [← we1, set_other _ _ (by decide)]; exact h19
  have w1_23 : (w1.v 23).toNat = A := by rw [← we1, set_other _ _ (by decide)]; exact h23
  generalize we2 : (Stm.set 25 (B .and (v 18) (l (2 ^ 31 - 1)))).run 1 w1 = w2
  have w2_25 : (w2.v 25).toNat = M % 2 ^ 31 := by rw [← we2, set_same]; exact nv_mask (nvv w1_18) 31 (by norm_num)
  have w2_24 : (w2.v 24).toNat = M / 2 ^ 31 := by rw [← we2, set_other _ _ (by decide)]; exact w1_24
  have w2_18 : (w2.v 18).toNat = M := by rw [← we2, set_other _ _ (by decide)]; exact w1_18
  have w2_19 : (w2.v 19).toNat = E := by rw [← we2, set_other _ _ (by decide)]; exact w1_19
  have w2_23 : (w2.v 23).toNat = A := by rw [← we2, set_other _ _ (by decide)]; exact w1_23
  generalize we3 : (Stm.set 18 (.sel (v 23) (B .add (sqfl (v 24) (v 25)) (l 1)) (v 18))).run 1 w2 = w3
  have w3_18 : (w3.v 18).toNat = if A ≠ 0 then M * M / 2 ^ 61 + 1 else M := by rw [← we3, set_same]; exact by rw [nv_sel (nvv w2_23), nv_add (nv_sqfl' (nvv w2_24) (nvv w2_25) (by have := sq_le M hM; omega)) (nv_lit _ (by norm_num)) (by have := sq_le M hM; omega), nvv w2_18]
  have w3_19 : (w3.v 19).toNat = E := by rw [← we3, set_other _ _ (by decide)]; exact w2_19
  have w3_23 : (w3.v 23).toNat = A := by rw [← we3, set_other _ _ (by decide)]; exact w2_23
  generalize we4 : (Stm.set 19 (.sel (v 23) (tsub (B .add (B .mul (l 2) (v 19)) (l 61)) (l Bs)) (v 19))).run 1 w3 = w4
  have w4_19 : (w4.v 19).toNat = if A ≠ 0 then 2 * E + 61 - Bs else E := by rw [← we4, set_same]; exact by rw [nv_sel (nvv w3_23), nv_tsub (nv_add (nv_mul (nv_lit _ (by norm_num)) (nvv w3_19) (by omega)) (nv_lit _ (by norm_num)) (by omega)) (nv_lit _ (by unfold Bs; norm_num)), nvv w3_19]
  have w4_18 : (w4.v 18).toNat = if A ≠ 0 then M * M / 2 ^ 61 + 1 else M := by rw [← we4, set_other _ _ (by decide)]; exact w3_18
  have w4_23 : (w4.v 23).toNat = A := by rw [← we4, set_other _ _ (by decide)]; exact w3_23
  have hb : (if A ≠ 0 then M * M / 2 ^ 61 + 1 else M) + 2 < 2 ^ 64 := by have := sq_le M hM; split <;> omega
  have hb2 : (if A ≠ 0 then 2 * E + 61 - Bs else E) + 2 < 2 ^ 64 := by split <;> omega
  obtain ⟨d, _⟩ := norm_spec 18 19 23 21 true (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    w4 A _ _ w4_23 hA w4_18 w4_19 hb hb2
  rw [d]
  rcases (show A = 0 ∨ A = 1 by omega) with h | h <;> subst h
  · simp
  · simp only [if_true, show (1:ℕ) ≠ 0 by omega, if_true, sqU]; rfl

theorem ite_le1 {p : Prop} [Decidable p] : (if p then 1 else 0 : ℕ) ≤ 1 := by split <;> omega
theorem le1_mul {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) : a * b ≤ 1 := by
  interval_cases a <;> interval_cases b <;> norm_num

theorem bad_eq (b : Bool) (k sn E1 E2 : ℕ) :
    max b.toNat ((if k < sn then 1 else 0) * max (if 2 * E1 + 61 < Bs then 1 else 0) (if 2 * E2 + 61 < Bs then 1 else 0)) =
    (b || (decide (k < sn) && (decide (2 * E1 + 61 < 2 ^ 17) || decide (2 * E2 + 61 < 2 ^ 17)))).toNat := by
  unfold Bs; rw [show (2:ℕ) ^ 17 = 131072 by norm_num]
  cases b <;> by_cases h1 : k < sn <;> by_cases h2 : 2 * E1 + 61 < 131072 <;> by_cases h3 : 2 * E2 + 61 < 131072 <;> simp [h1, h2, h3]

def obs (r : S) : ℕ × ℕ × ℕ × ℕ × ℕ := ((r.v 16).toNat, (r.v 17).toNat, (r.v 18).toNat, (r.v 19).toNat, (r.v 22).toNat)
def sobs (st : (ℕ × ℕ) × (ℕ × ℕ) × Bool) : ℕ × ℕ × ℕ × ℕ × ℕ := (st.1.1, st.1.2, st.2.1.1, st.2.1.2, st.2.2.toNat)

open One.F32 in
theorem squares_spec (s : S) (k sn : ℕ) (st : (ℕ × ℕ) × (ℕ × ℕ) × Bool)
    (h20 : (s.v 20).toNat = k) (h7 : (s.v 7).toNat = sn) (ho : obs s = sobs st)
    (b1 : st.1.1 ≤ 2 ^ 62) (b2 : st.2.1.1 ≤ 2 ^ 62) (b3 : st.1.2 < 2 ^ 40) (b4 : st.2.1.2 < 2 ^ 40) :
    obs (squares.run 1 s) = sobs (if k < sn then sqs st else st) := by
  simp only [obs, sobs, Prod.mk.injEq] at ho
  obtain ⟨h16, h17, h18, h19, h22⟩ := ho
  simp only [squares, sq, run_seq]
  generalize ue1 : (Stm.set 23 (B .lt (v 20) (v 7))).run 1 s = u1
  have u1_23 : (u1.v 23).toNat = if k < sn then 1 else 0 := by rw [← ue1, set_same]; exact nv_lt' (nvv h20) (nvv h7)
  have u1_16 : (u1.v 16).toNat = st.1.1 := by rw [← ue1, set_other _ _ (by decide)]; exact h16
  have u1_17 : (u1.v 17).toNat = st.1.2 := by rw [← ue1, set_other _ _ (by decide)]; exact h17
  have u1_18 : (u1.v 18).toNat = st.2.1.1 := by rw [← ue1, set_other _ _ (by decide)]; exact h18
  have u1_19 : (u1.v 19).toNat = st.2.1.2 := by rw [← ue1, set_other _ _ (by decide)]; exact h19
  have u1_22 : (u1.v 22).toNat = st.2.2.toNat := by rw [← ue1, set_other _ _ (by decide)]; exact h22
  generalize ue2 : (Stm.set 22 (B .or (v 22) (B .and (v 23) (B .or (B .lt (B .add (B .mul (l 2) (v 17)) (l 61)) (l Bs)) (B .lt (B .add (B .mul (l 2) (v 19)) (l 61)) (l Bs)))))).run 1 u1 = u2
  have u2_22 : (u2.v 22).toNat = (st.2.2 || (decide (k < sn) && (decide (2 * st.1.2 + 61 < 2 ^ 17) || decide (2 * st.2.1.2 + 61 < 2 ^ 17)))).toNat := by rw [← ue2, set_same]; exact by rw [nv_or01 (nvv u1_22) (nv_and01 (nvv u1_23) (nv_or01 (nv_lt' (nv_add (nv_mul (nv_lit _ (by norm_num)) (nvv u1_17) (by omega)) (nv_lit _ (by norm_num)) (by omega)) (nv_lit _ (by unfold Bs; norm_num))) (nv_lt' (nv_add (nv_mul (nv_lit _ (by norm_num)) (nvv u1_19) (by omega)) (nv_lit _ (by norm_num)) (by omega)) (nv_lit _ (by unfold Bs; norm_num))) ite_le1 ite_le1) ite_le1 (max_le ite_le1 ite_le1)) (Bool.toNat_le _) (le1_mul ite_le1 (max_le ite_le1 ite_le1))]; exact bad_eq _ _ _ _ _
  have u2_23 : (u2.v 23).toNat = if k < sn then 1 else 0 := by rw [← ue2, set_other _ _ (by decide)]; exact u1_23
  have u2_16 : (u2.v 16).toNat = st.1.1 := by rw [← ue2, set_other _ _ (by decide)]; exact u1_16
  have u2_17 : (u2.v 17).toNat = st.1.2 := by rw [← ue2, set_other _ _ (by decide)]; exact u1_17
  have u2_18 : (u2.v 18).toNat = st.2.1.1 := by rw [← ue2, set_other _ _ (by decide)]; exact u1_18
  have u2_19 : (u2.v 19).toNat = st.2.1.2 := by rw [← ue2, set_other _ _ (by decide)]; exact u1_19
  obtain d1 := squareL_spec u2 _ _ _ u2_23 ite_le1 u2_16 u2_17 b1 b3
  have f18 := run_other (square 16 17 23 21 false) 18 (by decide) u2
  have f19 := run_other (square 16 17 23 21 false) 19 (by decide) u2
  have f22 := run_other (square 16 17 23 21 false) 22 (by decide) u2
  have f23 := run_other (square 16 17 23 21 false) 23 (by decide) u2
  generalize hu3 : (square 16 17 23 21 false).run 1 u2 = u3 at d1 f18 f19 f22 f23
  obtain d2 := squareU_spec u3 _ _ _ (by rw [f23]; exact u2_23) ite_le1 (by rw [f18]; exact u2_18) (by rw [f19]; exact u2_19) b2 b4
  have g16 := run_other (square 18 19 23 21 true) 16 (by decide) u3
  have g17 := run_other (square 18 19 23 21 true) 17 (by decide) u3
  have g22 := run_other (square 18 19 23 21 true) 22 (by decide) u3
  generalize (square 18 19 23 21 true).run 1 u3 = u4 at d2 g16 g17 g22
  simp only [obs, sobs, g16, g17, g22, f22, u2_22]
  by_cases hk : k < sn
  · simp only [hk, if_true, decide_true, Bool.true_and] at d1 d2 ⊢
    simp only [Prod.mk.injEq]
    refine ⟨congrArg Prod.fst d1, congrArg Prod.snd d1, congrArg Prod.fst d2, congrArg Prod.snd d2, ?_⟩
    simp [sqs, badE, Bool.or_assoc]
  · simp only [hk, if_false, decide_false, Bool.false_and, Bool.or_false, show ¬ (0:ℕ) = 1 by omega] at d1 d2 ⊢
    try simp only [Prod.mk.injEq] at d1 d2
    simp only [d1.1, d1.2, d2.1, d2.2]

/-! ## Bounds along the squarings -/

open One.F32 in
theorem iterL (n : ℕ) (q : ℕ × ℕ) (h : q.1 ≤ 2 ^ 62) : (nLeft^[n] q).1 ≤ 2 ^ 62 ∧ (nLeft^[n] q).2 ≤ q.2 := by
  induction n with
  | zero => exact ⟨h, le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize nLeft^[n] q = w at ih
    unfold nLeft; split <;> (try simp only) <;> omega

open One.F32 in
theorem normL_b (p : ℕ × ℕ) (h : p.1 < 2 ^ 64) : (normL p).1 ≤ 2 ^ 62 ∧ (normL p).2 ≤ p.2 + 2 := by
  have a : (nL1 (nL1 p)).1 ≤ 2 ^ 62 ∧ (nL1 (nL1 p)).2 ≤ p.2 + 2 := by
    unfold nL1; split_ifs <;> (try simp only) <;> omega
  unfold normL
  obtain ⟨c1, c2⟩ := iterL 62 _ a.1
  exact ⟨c1, le_trans c2 a.2⟩

open One.F32 in
theorem normU_b (p : ℕ × ℕ) (h : p.1 < 2 ^ 64) : (normU p).1 ≤ 2 ^ 62 ∧ (normU p).2 ≤ p.2 + 2 := by
  have a : (nU1 (nU1 p)).1 ≤ 2 ^ 62 ∧ (nU1 (nU1 p)).2 ≤ p.2 + 2 := by
    unfold nU1; split_ifs <;> (try simp only) <;> omega
  unfold normU
  obtain ⟨c1, c2⟩ := iterL 62 _ a.1
  exact ⟨c1, le_trans c2 a.2⟩

def good (n : ℕ) (st : (ℕ × ℕ) × (ℕ × ℕ) × Bool) : Prop :=
  st.1.1 ≤ 2 ^ 62 ∧ st.2.1.1 ≤ 2 ^ 62 ∧ st.1.2 + 64 ≤ 2 ^ (18 + n) ∧ st.2.1.2 + 64 ≤ 2 ^ (18 + n)

open One.F32 in
theorem sqs_good (n : ℕ) (st : (ℕ × ℕ) × (ℕ × ℕ) × Bool) (h : good n st) : good (n + 1) (sqs st) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have p : 2 ^ (18 + (n + 1)) = 2 * 2 ^ (18 + n) := by rw [← add_assoc, pow_succ]; ring
  obtain ⟨a1, a2⟩ := normL_b (st.1.1 * st.1.1 / 2 ^ 61, 2 * st.1.2 + 61 - 2 ^ 17) (by have := sq_le _ h1; simp only; omega)
  obtain ⟨c1, c2⟩ := normU_b (st.2.1.1 * st.2.1.1 / 2 ^ 61 + 1, 2 * st.2.1.2 + 61 - 2 ^ 17) (by have := sq_le _ h2; simp only; omega)
  try simp only at a2 c2
  refine ⟨a1, c1, ?_, ?_⟩ <;> rw [p]
  · show (sqL st.1).2 + 64 ≤ _; unfold sqL; omega
  · show (sqU st.2.1).2 + 64 ≤ _; unfold sqU; omega

open One.F32 in
theorem iter_good (st : (ℕ × ℕ) × (ℕ × ℕ) × Bool) (h : good 0 st) (n : ℕ) : good n (sqs^[n] st) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact sqs_good n _ ih

open One.F32 in
theorem sloop_spec (s : S) (sn : ℕ) (hsn : sn ≤ 8) (st : (ℕ × ℕ) × (ℕ × ℕ) × Bool) (hg : good 0 st)
    (h7 : (s.v 7).toNat = sn) (ho : obs s = sobs st) :
    obs ((Stm.loop 20 8 squares).run 1 s) = sobs (sqs^[sn] st) := by
  have L := loop_inv 20 8 squares (fun k r => r.v 7 = s.v 7 ∧ obs r = sobs (sqs^[min k sn] st)) s
    ⟨rfl, by simpa using ho⟩ (by
      intro k hk r ⟨f7, fo⟩
      obtain ⟨g1, g2, g3, g4⟩ := iter_good st hg (min k sn)
      have hp : 2 ^ (18 + min k sn) ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have fo' : obs (r.setV 20 (BitVec.ofNat 64 k)) = sobs (sqs^[min k sn] st) := by
        rw [← fo]; simp [obs]
      have := squares_spec (r.setV 20 (BitVec.ofNat 64 k)) k sn _ (by simp; omega) (by simp [f7, h7]) fo' g1 g2
        (by omega) (by omega)
      refine ⟨?_, ?_⟩
      · rw [run_other squares 7 (by decide)]; simp [f7]
      · rw [this]; congr 1
        by_cases h : k < sn
        · rw [if_pos h, show min (k + 1) sn = min k sn + 1 by omega, Function.iterate_succ_apply']
        · rw [if_neg h, show min (k + 1) sn = min k sn by omega])
  simpa [show min 8 sn = sn by omega] using L.2

end One.G.EX
