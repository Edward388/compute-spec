import One.G.TrigPB

/-!
# The sin/cos program: the 128-bit product of two words, and the quadrant with the 41 doublings
-/

set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

namespace One.G.TRP
open One One.F32
open One.G.TR (nstep normA dOf mOf)

/-! ## Knowing less -/

def Le (g f : ℕ → Option ℕ) : Prop := ∀ j V, g j = some V → f j = some V

theorem know_le {s : S} {f g : ℕ → Option ℕ} (H : Know s f) (h : Le g f) : Know s g := fun j V hg => H j V (h j V hg)

theorem le_upd {g f : ℕ → Option ℕ} (h : Le g f) (i V : ℕ) : Le (upd g i V) (upd f i V) := by
  intro j W hj; unfold upd at *; by_cases e : j = i
  · rw [if_pos e] at hj ⊢; exact hj
  · rw [if_neg e] at hj ⊢; exact h j W hj

theorem le_drop {f g : ℕ → Option ℕ} (ws : List ℕ) (h : ∀ j, j ∉ ws → g j = f j) : Le (drop f ws) g := by
  intro j V hj; unfold drop at hj; split at hj
  · cases hj
  · rw [h j ‹_›]; exact hj

theorem ku {F : ℕ → Option ℕ} {i V j : ℕ} (h : j ≠ i) : upd F i V j = F j := by unfold upd; rw [if_neg h]

/-- what is known of the variables in a list stays known over a statement that writes none of them -/
theorem kl_frame {s : S} (b : Stm) : ∀ {L : List (ℕ × ℕ)}, KL s L → (∀ p ∈ L, wr b p.1 = false) → KL (b.run 1 s) L
  | [], _, _ => trivial
  | (j, V) :: r, h, hw => ⟨by rw [run_other b j (hw (j, V) (by simp)) s]; exact h.1,
      kl_frame b h.2 (fun p hp => hw p (by simp [hp]))⟩

/-! ## The 128-bit product -/

def ws48 : List ℕ := [40, 41, 42, 43, 44, 45, 46, 47, 48]

theorem mul_parts (A B p44 p45 p46 p47 : ℕ) (h44 : A % 2 ^ 32 * (B % 2 ^ 32) = p44) (h45 : A % 2 ^ 32 * (B / 2 ^ 32) = p45)
    (h46 : A / 2 ^ 32 * (B % 2 ^ 32) = p46) (h47 : A / 2 ^ 32 * (B / 2 ^ 32) = p47) :
    A * B % 2 ^ 64 = (p44 / 2 ^ 32 + p45 % 2 ^ 32 + p46 % 2 ^ 32) % 2 ^ 32 * 2 ^ 32 + p44 % 2 ^ 32 ∧
    A * B / 2 ^ 64 = p47 + p45 / 2 ^ 32 + p46 / 2 ^ 32 + (p44 / 2 ^ 32 + p45 % 2 ^ 32 + p46 % 2 ^ 32) / 2 ^ 32 := by
  have e : A * B = p47 * 2 ^ 64 + (p45 + p46) * 2 ^ 32 + p44 := by
    rw [← h44, ← h45, ← h46, ← h47]
    conv_lhs => rw [← Nat.div_add_mod A (2 ^ 32), ← Nat.div_add_mod B (2 ^ 32)]
    ring
  clear h44 h45 h46 h47
  generalize A * B = P at *
  constructor <;> omega

theorem pb {x y : ℕ} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : x * y < 2 ^ 64 := lt_of_lt_of_eq (mlt hx hy) (by norm_num)

theorem mul128_spec {s : S} {f : ℕ → Option ℕ} (a b : Exp) (h lo : ℕ) {A Bv : ℕ} (H : Know s f)
    (ra : ∀ {t : S} {g : ℕ → Option ℕ}, Know t g → (∀ j, (j < 40 ∨ 48 < j) → g j = f j) → nv t a = A)
    (rb : ∀ {t : S} {g : ℕ → Option ℕ}, Know t g → (∀ j, (j < 40 ∨ 48 < j) → g j = f j) → nv t b = Bv)
    (hA : A < 2 ^ 64) (hB : Bv < 2 ^ 64) (hh : h < 40 ∨ 48 < h) (hl : lo < 40 ∨ 48 < lo) (hne : h ≠ lo) :
    Know ((mul128 a b h lo).run 1 s) (upd (upd (drop f ws48) lo (A * Bv % 2 ^ 64)) h (A * Bv / 2 ^ 64)) := by
  have ha0 : A % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have ha1 : A / 2 ^ 32 < 2 ^ 32 := by omega
  have hb0 : Bv % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have hb1 : Bv / 2 ^ 32 < 2 ^ 32 := by omega
  obtain ⟨p44, h44⟩ : ∃ p, A % 2 ^ 32 * (Bv % 2 ^ 32) = p := ⟨_, rfl⟩
  obtain ⟨p45, h45⟩ : ∃ p, A % 2 ^ 32 * (Bv / 2 ^ 32) = p := ⟨_, rfl⟩
  obtain ⟨p46, h46⟩ : ∃ p, A / 2 ^ 32 * (Bv % 2 ^ 32) = p := ⟨_, rfl⟩
  obtain ⟨p47, h47⟩ : ∃ p, A / 2 ^ 32 * (Bv / 2 ^ 32) = p := ⟨_, rfl⟩
  have q44 : p44 < 2 ^ 64 := h44 ▸ pb ha0 hb0
  have q45 : p45 < 2 ^ 64 := h45 ▸ pb ha0 hb1
  have q46 : p46 < 2 ^ 64 := h46 ▸ pb ha1 hb0
  have q47 : p47 < 2 ^ 64 := h47 ▸ pb ha1 hb1
  have e := mul_parts A Bv p44 p45 p46 p47 h44 h45 h46 h47
  have hAB : A * Bv / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (mlt hA hB) (by norm_num))
  generalize A * Bv = P at e hAB ⊢
  let Q := fun t => Know t (upd (upd (drop f ws48) lo (P % 2 ^ 64)) h (P / 2 ^ 64))
  unfold mul128
  refine sq_set (P := Q) H (nv_shr (ra H (fun _ _ => rfl)) (nv_lit _ (by norm_num))) fun s H => ?_
  refine sq_set (P := Q) H (nv_mask (ra H (fun j hj => ku (by omega))) 32 (by norm_num)) fun s H => ?_
  refine sq_set (P := Q) H (nv_shr (rb H (fun j hj => by simp only [upd]; split_ifs <;> first | rfl | omega))
    (nv_lit _ (by norm_num))) fun s H => ?_
  refine sq_set (P := Q) H (nv_mask (rb H (fun j hj => by simp only [upd]; split_ifs <;> first | rfl | omega)) 32
    (by norm_num)) fun s H => ?_
  refine sq_set (P := Q) H (nv_eqv (nv_mul (kg H 41 rfl) (kg H 43 rfl) (pb ha0 hb0)) h44) fun s H => ?_
  refine sq_set (P := Q) H (nv_eqv (nv_mul (kg H 41 rfl) (kg H 42 rfl) (pb ha0 hb1)) h45) fun s H => ?_
  refine sq_set (P := Q) H (nv_eqv (nv_mul (kg H 40 rfl) (kg H 43 rfl) (pb ha1 hb0)) h46) fun s H => ?_
  refine sq_set (P := Q) H (nv_eqv (nv_mul (kg H 40 rfl) (kg H 42 rfl) (pb ha1 hb1)) h47) fun s H => ?_
  refine sq_set (P := Q) H (nv_add (nv_add (nv_shr (kg H 44 rfl) (nv_lit _ (by norm_num))) (nv_mask (kg H 45 rfl) 32 (by norm_num))
    (by omega)) (nv_mask (kg H 46 rfl) 32 (by norm_num)) (by omega)) fun s H => ?_
  refine sq_set (P := Q) H (nv_eqv (nv_or_lh (nv_mask (kg H 44 rfl) 32 (by norm_num))
    (nv_shl (nv_mask (kg H 48 rfl) 32 (by norm_num)) (nv_lit _ (by norm_num)) (by omega)) 32 (Dvd.intro_left _ rfl)
    (Nat.mod_lt _ (by norm_num))) e.1.symm) fun s H => ?_
  refine sq_set1 (P := Q) H (nv_eqv (nv_add (nv_add (nv_add (kg H 47 ((ku (by omega)).trans rfl))
    (nv_shr (kg H 45 ((ku (by omega)).trans rfl)) (nv_lit _ (by norm_num))) (by omega))
    (nv_shr (kg H 46 ((ku (by omega)).trans rfl)) (nv_lit _ (by norm_num))) (by omega))
    (nv_shr (kg H 48 ((ku (by omega)).trans rfl)) (nv_lit _ (by norm_num))) (by omega)) e.2.symm) fun s H => ?_
  refine know_le H (le_upd (le_upd (le_drop ws48 fun j hj => ?_) _ _) _ _)
  simp [ws48] at hj
  simp only [upd]; split_ifs <;> first | rfl | omega

/-- the value of a variable outside 40..48, or of a literal, is kept by the product's temporaries -/
theorem rd_v {f : ℕ → Option ℕ} {i A : ℕ} (hi : i < 40 ∨ 48 < i) (hf : f i = some A) :
    ∀ {t : S} {g : ℕ → Option ℕ}, Know t g → (∀ j, (j < 40 ∨ 48 < j) → g j = f j) → nv t (v i) = A :=
  fun H hg => kg H i ((hg i hi).trans hf)
theorem rd_l {f : ℕ → Option ℕ} {n : ℕ} (hn : n < 2 ^ 64) :
    ∀ {t : S} {g : ℕ → Option ℕ}, Know t g → (∀ j, (j < 40 ∨ 48 < j) → g j = f j) → nv t (l n) = n :=
  fun _ _ => nv_lit _ hn

/-! ## The quadrant: the window U = hi 2^64 + lo, below 2^128 -/

def kqU (U : ℕ) : ℕ := U / 2 ^ 126
def rbU (U : ℕ) : ℕ := U / 2 ^ 125 % 2
def FvU (U : ℕ) : ℕ := U % 2 ^ 126
def c1U (U : ℕ) : ℕ := if rbU U = 1 ∧ FvU U = 2 ^ 126 - 1 then 1 else 0
/-- the value of A in the two words; 2^128 - 1 when the reduction is flagged already -/
def AqU (U : ℕ) : ℕ := if rbU U = 1 ∧ FvU U = 2 ^ 126 - 1 then 2 ^ 128 - 1 else if rbU U = 0 then FvU U else 2 ^ 126 - FvU U - 2

def w32 (U : ℕ) : ℕ := if rbU U = 0 then U / 2 ^ 64 % 2 ^ 62 else
  if U % 2 ^ 64 = 2 ^ 64 - 1 then (2 ^ 62 - 1 - U / 2 ^ 64 % 2 ^ 62 + (2 ^ 64 - 1)) % 2 ^ 64 else 2 ^ 62 - 1 - U / 2 ^ 64 % 2 ^ 62
def w33 (U : ℕ) : ℕ := if rbU U = 0 then U % 2 ^ 64 else (2 ^ 64 - 1 - U % 2 ^ 64 + (2 ^ 64 - 1)) % 2 ^ 64

theorem pair_eq (U : ℕ) (hU : U < 2 ^ 128) : w32 U * 2 ^ 64 + w33 U = AqU U ∧ w32 U < 2 ^ 64 ∧ w33 U < 2 ^ 64 := by
  unfold w32 w33 AqU rbU FvU
  split_ifs <;> omega

theorem Aq_lt (U : ℕ) (hU : U < 2 ^ 128) : AqU U < 2 ^ 128 := by
  have := pair_eq U hU; omega

theorem nstep_bd (A : ℕ) (hA : A < 2 ^ 128) : ∀ k, (nstep^[k] (A, 0)).1 < 2 ^ 128 ∧ (nstep^[k] (A, 0)).2 ≤ k
  | 0 => by simpa using hA
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    have := nstep_bd A hA k
    generalize nstep^[k] (A, 0) = q at *
    unfold nstep; split <;> simp <;> omega

def loopL (U : ℕ) (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  [(28, kqU U), (29, rbU U), (31, c1U U), (34, if AqU U = 0 then 1 else 0), (32, p.1 / 2 ^ 64), (33, p.1 % 2 ^ 64), (35, p.2)]

def qbody : Stm := sq [
    .set 49 (B .lt (v 32) (l (2 ^ 63))),
    .set 32 (.sel (v 49) (B .or (B .shl (v 32) (l 1)) (B .shr (v 33) (l 63))) (v 32)),
    .set 33 (.sel (v 49) (B .shl (v 33) (l 1)) (v 33)),
    .set 35 (.sel (v 49) (B .add (v 35) (l 1)) (v 35))]

theorem qbody_step (U : ℕ) (p : ℕ × ℕ) (hp : p.1 < 2 ^ 128) (hp2 : p.2 ≤ 41) (t : S) (k : ℕ) (hk : k < 2 ^ 64)
    (h : KL t (loopL U p)) : KL (qbody.run 1 (t.setV 36 (BitVec.ofNat 64 k))) (loopL U (nstep p)) := by
  have H := know_loopvar 36 k hk (kl_know h)
  unfold loopL at H
  let Q := fun t => KL t (loopL U (nstep p))
  unfold qbody
  by_cases c : p.1 < 2 ^ 127
  · have c' : p.1 / 2 ^ 64 < 2 ^ 63 := by omega
    have en : nstep p = (2 * p.1, p.2 + 1) := by unfold nstep; rw [if_pos c]
    refine sq_set (P := Q) H (nv_lt' (kg H 32 rfl) (nv_lit _ (by norm_num))) fun s H => ?_
    refine sq_set (P := Q) (V := (2 * p.1) / 2 ^ 64) H ?_ fun s H => ?_
    · rw [nv_sel (kg H 49 rfl), if_pos (by rw [if_pos c']; decide), nv_or_hl (nv_shl (kg H 32 rfl) (nv_lit _ (by norm_num)) (by omega))
        (nv_shr (kg H 33 rfl) (nv_lit _ (by norm_num))) 1 (Dvd.intro_left _ rfl) (by omega)]
      omega
    refine sq_set (P := Q) (V := (2 * p.1) % 2 ^ 64) H ?_ fun s H => ?_
    · rw [nv_sel (kg H 49 rfl), if_pos (by rw [if_pos c']; decide), nv_shlm (kg H 33 rfl) (nv_lit _ (by norm_num))]
      omega
    refine sq_set1 (P := Q) (V := p.2 + 1) H ?_ fun s H => ?_
    · rw [nv_sel (kg H 49 rfl), if_pos (by rw [if_pos c']; decide), nv_add (kg H 35 rfl) (nv_lit _ (by norm_num)) (by omega)]
    show KL s (loopL U (nstep p))
    rw [en]
    exact ⟨kg H 28 rfl, kg H 29 rfl, kg H 31 rfl, kg H 34 rfl, kg H 32 rfl, kg H 33 rfl, kg H 35 rfl, trivial⟩
  · have c' : ¬ p.1 / 2 ^ 64 < 2 ^ 63 := by omega
    have en : nstep p = p := by unfold nstep; rw [if_neg c]
    refine sq_set (P := Q) H (nv_lt' (kg H 32 rfl) (nv_lit _ (by norm_num))) fun s H => ?_
    refine sq_set (P := Q) (V := p.1 / 2 ^ 64) H ?_ fun s H => ?_
    · rw [nv_sel (kg H 49 rfl), if_neg (by rw [if_neg c']; decide), kg H 32 rfl]
    refine sq_set (P := Q) (V := p.1 % 2 ^ 64) H ?_ fun s H => ?_
    · rw [nv_sel (kg H 49 rfl), if_neg (by rw [if_neg c']; decide), kg H 33 rfl]
    refine sq_set1 (P := Q) (V := p.2) H ?_ fun s H => ?_
    · rw [nv_sel (kg H 49 rfl), if_neg (by rw [if_neg c']; decide), kg H 35 rfl]
    show KL s (loopL U (nstep p))
    rw [en]
    exact ⟨kg H 28 rfl, kg H 29 rfl, kg H 31 rfl, kg H 34 rfl, kg H 32 rfl, kg H 33 rfl, kg H 35 rfl, trivial⟩

theorem quad_eq : quad = sq [
  .set 28 (B .shr (v 26) (l 62)),
  .set 29 (B .and (B .shr (v 26) (l 61)) (l 1)),
  .set 30 (B .and (v 26) (l (2 ^ 62 - 1))),
  .set 31 (B .and (v 29) (B .and (B .eq (v 30) (l (2 ^ 62 - 1))) (B .eq (v 27) (l (2 ^ 64 - 1))))),
  .set 38 (B .sub (l (2 ^ 62 - 1)) (v 30)),
  .set 39 (B .sub (l (2 ^ 64 - 1)) (v 27)),
  .set 32 (.sel (v 29) (.sel (B .lt (v 39) (l 1)) (B .sub (v 38) (l 1)) (v 38)) (v 30)),
  .set 33 (.sel (v 29) (B .sub (v 39) (l 1)) (v 27)),
  .set 34 (B .and (B .eq (v 32) (l 0)) (B .eq (v 33) (l 0))),
  .set 35 (l 0),
  .loop 36 41 qbody,
  .set 37 (v 32)] := rfl

def quadL (U : ℕ) : List (ℕ × ℕ) :=
  [(28, kqU U), (29, rbU U), (31, c1U U), (34, if AqU U = 0 then 1 else 0), (35, dOf (normA (AqU U))),
   (37, mOf (normA (AqU U)))]

theorem quad_spec (s : S) (U : ℕ) (hU : U < 2 ^ 128) (h : KL s [(26, U / 2 ^ 64), (27, U % 2 ^ 64)]) :
    KL (quad.run 1 s) (quadL U) := by
  have H := kl_know h
  have pe := pair_eq U hU
  let Q := fun t => KL t (quadL U)
  rw [quad_eq]
  refine sq_set (P := Q) H (nv_eqv (A' := kqU U) (nv_shr (kg H 26 rfl) (nv_lit _ (by norm_num))) (by unfold kqU; omega))
    fun s H => ?_
  refine sq_set (P := Q) H (nv_eqv (A' := rbU U) (nv_and_one (nv_shr (kg H 26 rfl) (nv_lit _ (by norm_num))))
    (by unfold rbU; omega)) fun s H => ?_
  refine sq_set (P := Q) H (nv_mask (kg H 26 rfl) 62 (by norm_num)) fun s H => ?_
  refine sq_set (P := Q) (V := c1U U) H ?_ fun s H => ?_
  · rw [nv_and01 (kg H 29 rfl) (nv_and01 (nv_eq (kg H 30 rfl) (nv_lit _ (by norm_num))) (nv_eq (kg H 27 rfl)
      (nv_lit _ (by norm_num))) (by split_ifs <;> omega) (by split_ifs <;> omega)) (by unfold rbU; omega)
      (by split_ifs <;> omega)]
    unfold c1U rbU FvU; split_ifs <;> omega
  refine sq_set (P := Q) H (nv_sub (nv_lit _ (by norm_num)) (kg H 30 rfl) (by omega)) fun s H => ?_
  refine sq_set (P := Q) H (nv_sub (nv_lit _ (by norm_num)) (kg H 27 rfl) (by omega)) fun s H => ?_
  refine sq_set (P := Q) (V := w32 U) H ?_ fun s H => ?_
  · rw [nv_sel (kg H 29 rfl), nv_sel (nv_lt' (kg H 39 rfl) (nv_lit _ (by norm_num))),
      nv_sub_wrap (kg H 38 rfl) (nv_lit _ (by norm_num)), kg H 38 rfl, kg H 30 rfl]
    unfold w32; split_ifs <;> omega
  refine sq_set (P := Q) (V := w33 U) H ?_ fun s H => ?_
  · rw [nv_sel (kg H 29 rfl), nv_sub_wrap (kg H 39 rfl) (nv_lit _ (by norm_num)), kg H 27 rfl]
    unfold w33; split_ifs <;> omega
  refine sq_set (P := Q) (V := if AqU U = 0 then 1 else 0) H ?_ fun s H => ?_
  · rw [nv_and01 (nv_eq (kg H 32 rfl) (nv_lit _ (by norm_num))) (nv_eq (kg H 33 rfl) (nv_lit _ (by norm_num)))
      (by split_ifs <;> omega) (by split_ifs <;> omega)]
    split_ifs <;> omega
  refine sq_set (P := Q) H (nv_lit _ (by norm_num)) fun s H => ?_
  have h0 : KL s (loopL U (nstep^[0] (AqU U, 0))) := by
    refine ⟨kg H 28 rfl, kg H 29 rfl, kg H 31 rfl, kg H 34 rfl, (kg H 32 rfl).trans ?_, (kg H 33 rfl).trans ?_,
      kg H 35 rfl, trivial⟩ <;> simp <;> omega
  have hl := loop_inv 36 41 qbody (fun k t => KL t (loopL U (nstep^[k] (AqU U, 0)))) s h0 (fun k hk t ht => by
    have b := nstep_bd (AqU U) (Aq_lt U hU) k
    have := qbody_step U _ b.1 (by omega) t k (by omega) ht
    rwa [← Function.iterate_succ_apply' nstep k] at this)
  refine sq_blk (P := Q) (kl_know hl) fun s H => ?_
  unfold loopL at H
  refine sq_set1 (P := Q) H (kg H 32 rfl) fun s H => ?_
  exact ⟨kg H 28 rfl, kg H 29 rfl, kg H 31 rfl, kg H 34 rfl, kg H 35 rfl, kg H 37 rfl, trivial⟩

end One.G.TRP
