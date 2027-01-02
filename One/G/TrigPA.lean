import One.Eval
import One.G.TrigProg
import One.G.Trig

/-!
# The sin/cos program computes `alg`: tools, the fields of x, the product M Cl and the window

Values of expressions as whole numbers (`nv`), the bounds that keep each operation inside 64 bits, and a way to follow a
straight run of statements (`Know`: what is known of the variables; `sq_set`, `sq_blk`).
-/

set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace One.G.TRP
open One

abbrev S := State 64

def nv (s : S) (e : Exp) : ℕ := (e.run 1 s).toNat

theorem nv_lt (s : S) (e : Exp) : nv s e < 2 ^ 64 := (e.run 1 s).isLt

theorem nv_lit (s : S) {n : ℕ} (h : n < 2 ^ 64) : nv s (l n) = n := tn_lit n h

section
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
theorem nv_shlm (ha : nv s a = A) (hb : nv s b = B') : nv s (B .shl a b) = A * 2 ^ B' % 2 ^ 64 := by
  unfold nv at *; simp only [B, Exp.run, Op.run]; rw [tn_shl, ha, hb]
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
theorem nv_xor01 (ha : nv s a = A) (hb : nv s b = B') (h1 : A ≤ 1) (h2 : B' ≤ 1) :
    nv s (B .xor a b) = if A = B' then 0 else 1 := by
  unfold nv at *; simp only [B, Exp.run, Op.run]; rw [BitVec.toNat_xor, ha, hb]
  interval_cases A <;> interval_cases B' <;> rfl
theorem nv_and_one (ha : nv s a = A) : nv s (B .and a (l 1)) = A % 2 := by
  have := nv_mask (s := s) ha 1 (by norm_num); simpa using this
theorem nv_tsub (ha : nv s a = A) (hb : nv s b = B') : nv s (tsub a b) = A - B' := by
  unfold tsub; rw [nv_sel (nv_lt' ha hb)]
  by_cases h : A < B'
  · rw [if_pos (by simp [h]), nv_lit _ (by norm_num)]; omega
  · rw [if_neg (by simp [h]), nv_sub ha hb (by omega)]
/-- or of a multiple of 2^k and a number below 2^k -/
theorem nv_or_hl (ha : nv s a = A) (hb : nv s b = B') (k : ℕ) (hA : 2 ^ k ∣ A) (hB : B' < 2 ^ k) :
    nv s (B .or a b) = A + B' := by
  unfold nv at *; simp only [B, Exp.run, Op.run]; rw [BitVec.toNat_or, ha, hb]
  obtain ⟨q, rfl⟩ := hA; exact (Nat.two_pow_add_eq_or_of_lt hB q).symm
theorem nv_or_lh (ha : nv s a = A) (hb : nv s b = B') (k : ℕ) (hB : 2 ^ k ∣ B') (hA : A < 2 ^ k) :
    nv s (B .or a b) = B' + A := by
  unfold nv at *; simp only [B, Exp.run, Op.run]; rw [BitVec.toNat_or, ha, hb, Nat.lor_comm]
  obtain ⟨q, rfl⟩ := hB; exact (Nat.two_pow_add_eq_or_of_lt hA q).symm
theorem nv_sub_wrap (ha : nv s a = A) (hb : nv s b = B') : nv s (B .sub a b) = (A + (2 ^ 64 - B')) % 2 ^ 64 := by
  unfold nv at *; simp only [B, Exp.run, Op.run]; rw [BitVec.toNat_sub, ha, hb]; omega
theorem nv_add_wrap (ha : nv s a = A) (hb : nv s b = B') : nv s (B .add a b) = (A + B') % 2 ^ 64 := by
  unfold nv at *; simp only [B, Exp.run, Op.run]; rw [BitVec.toNat_add, ha, hb]
end

theorem nv_eqv {s : S} {e : Exp} {A A' : ℕ} (h : nv s e = A) (h' : A = A') : nv s e = A' := h.trans h'

/-! ## What is known of the variables -/

def Know (s : S) (f : ℕ → Option ℕ) : Prop := ∀ j V, f j = some V → (s.v j).toNat = V
def upd (f : ℕ → Option ℕ) (i V : ℕ) : ℕ → Option ℕ := fun j => if j = i then some V else f j

def kf : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | (i, V) :: r, j => if j = i then some V else kf r j

def KL (s : S) : List (ℕ × ℕ) → Prop
  | [] => True
  | (j, V) :: r => (s.v j).toNat = V ∧ KL s r

theorem kl_know {s : S} : ∀ {L : List (ℕ × ℕ)}, KL s L → Know s (kf L)
  | [], _ => fun j V h => by simp [kf] at h
  | (i, W) :: r, h => fun j V hj => by
    unfold kf at hj; by_cases e : j = i
    · subst e; simp at hj; subst hj; exact h.1
    · rw [if_neg e] at hj; exact kl_know h.2 j V hj

theorem know_set {s : S} {f : ℕ → Option ℕ} {i : ℕ} {e : Exp} {V : ℕ} (H : Know s f) (hv : nv s e = V) :
    Know ((Stm.set i e).run 1 s) (upd f i V) := by
  intro j W h
  simp only [Stm.run, State.setV]
  unfold upd at h
  by_cases hj : j = i
  · subst hj; simp at h; subst h; simp; exact hv
  · rw [if_neg hj] at h; simp [Function.update_of_ne hj]; exact H j W h

theorem kg {s : S} {f : ℕ → Option ℕ} (H : Know s f) (j : ℕ) {V : ℕ} (h : f j = some V) : nv s (v j) = V := H j V h

theorem sq_set {s : S} {f : ℕ → Option ℕ} {i : ℕ} {e : Exp} {V : ℕ} {b : Stm} {r : List Stm} {P : S → Prop}
    (H : Know s f) (hv : nv s e = V) (k : ∀ t, Know t (upd f i V) → P ((sq (b :: r)).run 1 t)) :
    P ((sq (Stm.set i e :: b :: r)).run 1 s) := k _ (know_set H hv)
theorem sq_set1 {s : S} {f : ℕ → Option ℕ} {i : ℕ} {e : Exp} {V : ℕ} {P : S → Prop}
    (H : Know s f) (hv : nv s e = V) (k : ∀ t, Know t (upd f i V) → P t) :
    P ((sq [Stm.set i e]).run 1 s) := k _ (know_set H hv)
theorem sq_blk {s : S} {a b : Stm} {r : List Stm} {P : S → Prop} {f' : ℕ → Option ℕ}
    (h : Know (a.run 1 s) f') (k : ∀ t, Know t f' → P ((sq (b :: r)).run 1 t)) : P ((sq (a :: b :: r)).run 1 s) := k _ h
theorem sq_blk1 {s : S} {a : Stm} {P : S → Prop} {f' : ℕ → Option ℕ}
    (h : Know (a.run 1 s) f') (k : ∀ t, Know t f' → P t) : P ((sq [a]).run 1 s) := k _ h

/-- forget what is known of the variables in `ws` -/
def drop (f : ℕ → Option ℕ) (ws : List ℕ) : ℕ → Option ℕ := fun j => if j ∈ ws then none else f j
theorem know_drop {s : S} {f : ℕ → Option ℕ} (ws : List ℕ) (H : Know s f) : Know s (drop f ws) := by
  intro j V h; unfold drop at h; split at h
  · cases h
  · exact H j V h

/-! ## Statements that do not write a variable leave it -/

def wr : Stm → ℕ → Bool
  | .skip, _ => false
  | .set i _, j => i == j
  | .put _ _, _ => false
  | .seq a b, j => wr a j || wr b j
  | .loop i _ b, j => i == j || wr b j

theorem run_other (b : Stm) (j : ℕ) (h : wr b j = false) (s : S) : (b.run 1 s).v j = s.v j := by
  induction b generalizing s with
  | skip => rfl
  | set i e => simp [wr] at h; simp only [Stm.run, State.setV]; exact Function.update_of_ne (Ne.symm h) _ _
  | put a e => simp only [Stm.run]; split <;> rfl
  | seq a b iha ihb => simp [wr] at h; simp only [Stm.run]; rw [ihb h.2, iha h.1]
  | loop i n b ih =>
    simp [wr] at h; simp only [Stm.run]
    induction n with
    | zero => rfl
    | succ n ihn => rw [times_succ, ih h.2]; simp [State.setV]; rw [Function.update_of_ne (fun e => h.1 e.symm)]; exact ihn

theorem loop_inv (i n : ℕ) (b : Stm) (P : ℕ → S → Prop) (s : S) (h0 : P 0 s)
    (hs : ∀ k < n, ∀ s, P k s → P (k + 1) (b.run 1 (s.setV i (BitVec.ofNat 64 k)))) : P n ((Stm.loop i n b).run 1 s) := by
  simp only [Stm.run]
  suffices ∀ m ≤ n, P m (times m (fun k s => b.run 1 (s.setV i (BitVec.ofNat 64 k))) s) from this n le_rfl
  intro m hm; induction m with
  | zero => exact h0
  | succ m ih => rw [times_succ]; exact hs m (by omega) _ (ih (by omega))

/-- setting the loop variable: what is known of the others stays -/
theorem know_loopvar {s : S} {f : ℕ → Option ℕ} (i k : ℕ) (hk : k < 2 ^ 64) (H : Know s f) :
    Know (s.setV i (BitVec.ofNat 64 k)) (upd f i k) := by
  have := know_set (i := i) (e := l k) H (nv_lit s hk)
  simpa [Stm.run, l, Exp.run] using this

/-! ## The fields of x -/

open One.F32

theorem frac_lt (x : BitVec 32) : F32.frac x < 2 ^ 23 := by unfold F32.frac; omega
theorem e1_lt (x : BitVec 32) : e1 x < 256 := by have := x.isLt; unfold e1 F32.expo; omega
theorem e1_ge (x : BitVec 32) : 1 ≤ e1 x := by unfold e1; omega
theorem emant_lt' (x : BitVec 32) : emant x < 2 ^ 24 := by have := frac_lt x; unfold emant; split <;> omega
theorem mant_eq (x : BitVec 32) : (if F32.expo x ≠ 0 then F32.frac x + 8388608 else F32.frac x) = emant x := by
  unfold emant; split_ifs <;> omega
theorem e1_eq (x : BitVec 32) : (if F32.expo x ≠ 0 then F32.expo x else 1) = e1 x := by
  unfold e1; split_ifs <;> omega

def preL (x : BitVec 32) : List (ℕ × ℕ) :=
  [(2, F32.expo x), (3, F32.frac x), (4, x.toNat / 2 ^ 31), (5, emant x), (6, e1 x), (7, if e1 x < 126 then 1 else 0),
   (8, 280 - e1 x), (9, (280 - e1 x) / 2 ^ 5), (10, (280 - e1 x) % 2 ^ 5)]

theorem pre_spec (s : S) (x : BitVec 32) (h0 : (s.v 0).toNat = x.toNat) : KL (pre.run 1 s) (preL x) := by
  have H : Know s (kf [(0, x.toNat)]) := kl_know ⟨h0, trivial⟩
  have hf := frac_lt x; have he := e1_lt x; have he1 := e1_ge x
  unfold pre
  refine sq_set (P := fun t => KL t (preL x)) H (nv_mask (nv_shr (kg H 0 rfl) (nv_lit _ (by norm_num))) 8 (by norm_num)) fun s H => ?_
  refine sq_set (P := fun t => KL t (preL x)) H (nv_mask (kg H 0 rfl) 23 (by norm_num)) fun s H => ?_
  refine sq_set (P := fun t => KL t (preL x)) H (nv_shr (kg H 0 rfl) (nv_lit _ (by norm_num))) fun s H => ?_
  refine sq_set (P := fun t => KL t (preL x)) H
    (nv_eqv (A' := emant x) (nv_sel (kg H 2 rfl)) (by rw [nv_add (kg H 3 rfl) (nv_lit _ (by norm_num)) (by omega), kg H 3 rfl]; exact mant_eq x)) fun s H => ?_
  refine sq_set (P := fun t => KL t (preL x)) H
    (nv_eqv (A' := e1 x) (nv_sel (kg H 2 rfl)) (by rw [kg H 2 rfl, nv_lit _ (by norm_num)]; exact e1_eq x)) fun s H => ?_
  refine sq_set (P := fun t => KL t (preL x)) H (nv_lt' (kg H 6 rfl) (nv_lit _ (by norm_num))) fun s H => ?_
  refine sq_set (P := fun t => KL t (preL x)) H (nv_sub (nv_lit _ (by norm_num)) (kg H 6 rfl) (by omega)) fun s H => ?_
  refine sq_set (P := fun t => KL t (preL x)) H (nv_shr (kg H 8 rfl) (nv_lit _ (by norm_num))) fun s H => ?_
  refine sq_set1 (P := fun t => KL t (preL x)) H (nv_mask (kg H 8 rfl) 5 (by norm_num)) fun s H => ?_
  exact ⟨kg H 2 rfl, kg H 3 rfl, kg H 4 rfl, kg H 5 rfl, kg H 6 rfl, kg H 7 rfl, kg H 8 rfl, kg H 9 rfl, kg H 10 rfl, trivial⟩

end One.G.TRP
