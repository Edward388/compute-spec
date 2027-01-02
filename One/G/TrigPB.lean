import One.G.TrigPA

/-!
# The sin/cos program: the product M Cl in nine limbs, and the window of 128 bits at s = 280 - e1
-/

set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

namespace One.G.TRP
open One One.F32

theorem mlt {a b A B : ℕ} (ha : a < A) (hb : b < B) : a * b < A * B := Nat.mul_lt_mul'' ha hb

theorem prod_eq : prod = sq [.set 20 (l 0), limb 0 0xdebbc561, limb 1 0xfe5163ab, limb 2 0x3c439041, limb 3 0xdb629599,
    limb 4 0xf534ddc0, limb 5 0xfc2757d1, limb 6 0x4e441529, limb 7 0xa2f9836e, .set 19 (v 20)] := rfl

def limbF (f : ℕ → Option ℕ) (i c M C : ℕ) : ℕ → Option ℕ :=
  upd (upd (upd f 19 (M * c + C)) (11 + i) ((M * c + C) % 2 ^ 32)) 20 ((M * c + C) / 2 ^ 32)

theorem limb_spec {s : S} {f : ℕ → Option ℕ} (i c : ℕ) {M C : ℕ} (H : Know s f) (h5 : f 5 = some M) (h20 : f 20 = some C)
    (hi : i < 8) (hM : M < 2 ^ 24) (hc : c < 2 ^ 32) (hC : C < 2 ^ 32) : Know ((limb i c).run 1 s) (limbF f i c M C) := by
  have b1 : M * c < 2 ^ 56 := lt_of_lt_of_le (mlt hM hc) (by norm_num)
  have H1 := know_set (i := 19) H (nv_add (nv_mul (kg H 5 h5) (nv_lit (n := c) s (by omega)) (by omega)) (kg H 20 h20) (by omega))
  have H2 := know_set (i := 11 + i) H1 (nv_mask (kg H1 19 rfl) 32 (by norm_num))
  have H3 := know_set (i := 20) H2 (nv_shr (kg H2 19 (V := M * c + C) (by unfold upd; rw [if_neg (by omega)]; simp))
    (nv_lit (n := 32) _ (by norm_num)))
  exact H3

/-- one limb of M Cl: the digit and the carry -/
theorem chain_step (M Cl P : ℕ) (hP : 0 < P) :
    (M * (Cl / P % 2 ^ 32) + M * (Cl % P) / P) % 2 ^ 32 = M * Cl / P % 2 ^ 32 ∧
    (M * (Cl / P % 2 ^ 32) + M * (Cl % P) / P) / 2 ^ 32 = M * (Cl % (P * 2 ^ 32)) / (P * 2 ^ 32) := by
  have hm : Cl % (P * 2 ^ 32) = Cl % P + P * (Cl / P % 2 ^ 32) := Nat.mod_mul
  have e1 : M * (Cl % (P * 2 ^ 32)) / P = M * (Cl % P) / P + M * (Cl / P % 2 ^ 32) := by
    rw [hm, mul_add, show M * (P * (Cl / P % 2 ^ 32)) = M * (Cl / P % 2 ^ 32) * P by ring, Nat.add_mul_div_right _ _ hP]
  have e2 : M * Cl / P = M * (Cl % (P * 2 ^ 32)) / P + M * (Cl / (P * 2 ^ 32)) * 2 ^ 32 := by
    conv_lhs => rw [← Nat.mod_add_div Cl (P * 2 ^ 32)]
    rw [mul_add, show M * (P * 2 ^ 32 * (Cl / (P * 2 ^ 32))) = M * (Cl / (P * 2 ^ 32)) * 2 ^ 32 * P by ring,
      Nat.add_mul_div_right _ _ hP]
  constructor
  · rw [e2, Nat.add_mul_mod_self_right, e1, Nat.add_comm]
  · rw [Nat.add_comm, ← e1, Nat.div_div_eq_div_mul]

def carryV (M i : ℕ) : ℕ := M * (TR.Cl % 2 ^ (32 * i)) / 2 ^ (32 * i)

theorem limb_spec2 {s : S} {f : ℕ → Option ℕ} (i c : ℕ) {M : ℕ} (H : Know s f) (h5 : f 5 = some M)
    (h20 : f 20 = some (carryV M i)) (hi : i < 8) (hM : M < 2 ^ 24) (hc : c = TR.Cl / 2 ^ (32 * i) % 2 ^ 32) :
    Know ((limb i c).run 1 s) (upd (upd (upd f 19 (M * c + carryV M i)) (11 + i) (M * TR.Cl / 2 ^ (32 * i) % 2 ^ 32)) 20
      (carryV M (i + 1))) := by
  have hP : 0 < 2 ^ (32 * i) := by positivity
  have hC : carryV M i < 2 ^ 32 := by
    unfold carryV; apply Nat.div_lt_of_lt_mul
    calc M * (TR.Cl % 2 ^ (32 * i)) < 2 ^ 32 * 2 ^ (32 * i) := mlt (by omega) (Nat.mod_lt _ hP)
      _ = 2 ^ (32 * i) * 2 ^ 32 := Nat.mul_comm _ _
  have := limb_spec i c H h5 h20 hi hM (by rw [hc]; exact Nat.mod_lt _ (by norm_num)) hC
  unfold limbF at this
  have st := chain_step M TR.Cl _ hP
  rw [← hc] at st
  unfold carryV at this ⊢
  rw [st.1, st.2] at this
  rw [show 2 ^ (32 * (i + 1)) = 2 ^ (32 * i) * 2 ^ 32 by rw [mul_add, mul_one, pow_add]]
  exact this

def W (x : BitVec 32) : ℕ := emant x * TR.Cl

def prodL (x : BitVec 32) : List (ℕ × ℕ) :=
  [(11, W x / 2 ^ (32 * 0) % 2 ^ 32), (12, W x / 2 ^ (32 * 1) % 2 ^ 32), (13, W x / 2 ^ (32 * 2) % 2 ^ 32),
   (14, W x / 2 ^ (32 * 3) % 2 ^ 32), (15, W x / 2 ^ (32 * 4) % 2 ^ 32), (16, W x / 2 ^ (32 * 5) % 2 ^ 32),
   (17, W x / 2 ^ (32 * 6) % 2 ^ 32), (18, W x / 2 ^ (32 * 7) % 2 ^ 32), (19, W x / 2 ^ (32 * 8) % 2 ^ 32)]

theorem prod_spec (s : S) (x : BitVec 32) (h5 : (s.v 5).toNat = emant x) : KL (prod.run 1 s) (prodL x) := by
  have H : Know s (kf [(5, emant x)]) := kl_know ⟨h5, trivial⟩
  have hM := emant_lt' x
  rw [prod_eq]
  refine sq_set (P := fun t => KL t (prodL x)) H (nv_eqv (A' := carryV (emant x) 0) (nv_lit _ (by norm_num)) (by simp [carryV, Nat.mod_one]))
    fun s H => ?_
  refine sq_blk (P := fun t => KL t (prodL x)) (limb_spec2 0 0xdebbc561 H rfl rfl (by norm_num) hM (by unfold TR.Cl; norm_num)) fun s H => ?_
  refine sq_blk (P := fun t => KL t (prodL x)) (limb_spec2 1 0xfe5163ab H rfl rfl (by norm_num) hM (by unfold TR.Cl; norm_num)) fun s H => ?_
  refine sq_blk (P := fun t => KL t (prodL x)) (limb_spec2 2 0x3c439041 H rfl rfl (by norm_num) hM (by unfold TR.Cl; norm_num)) fun s H => ?_
  refine sq_blk (P := fun t => KL t (prodL x)) (limb_spec2 3 0xdb629599 H rfl rfl (by norm_num) hM (by unfold TR.Cl; norm_num)) fun s H => ?_
  refine sq_blk (P := fun t => KL t (prodL x)) (limb_spec2 4 0xf534ddc0 H rfl rfl (by norm_num) hM (by unfold TR.Cl; norm_num)) fun s H => ?_
  refine sq_blk (P := fun t => KL t (prodL x)) (limb_spec2 5 0xfc2757d1 H rfl rfl (by norm_num) hM (by unfold TR.Cl; norm_num)) fun s H => ?_
  refine sq_blk (P := fun t => KL t (prodL x)) (limb_spec2 6 0x4e441529 H rfl rfl (by norm_num) hM (by unfold TR.Cl; norm_num)) fun s H => ?_
  refine sq_blk (P := fun t => KL t (prodL x)) (limb_spec2 7 0xa2f9836e H rfl rfl (by norm_num) hM (by unfold TR.Cl; norm_num)) fun s H => ?_
  refine sq_set1 (P := fun t => KL t (prodL x)) H (kg H 20 rfl) fun s H => ?_
  have h8 : carryV (emant x) (7 + 1) = W x / 2 ^ (32 * 8) % 2 ^ 32 := by
    unfold carryV W
    have hc : TR.Cl % 2 ^ (32 * (7 + 1)) = TR.Cl := Nat.mod_eq_of_lt (by unfold TR.Cl; norm_num)
    rw [hc]; symm; apply Nat.mod_eq_of_lt; apply Nat.div_lt_of_lt_mul
    calc emant x * TR.Cl < 2 ^ 24 * 2 ^ 256 := mlt hM (by unfold TR.Cl; norm_num)
      _ ≤ 2 ^ (32 * 8) * 2 ^ 32 := by norm_num
  exact ⟨kg H 11 rfl, kg H 12 rfl, kg H 13 rfl, kg H 14 rfl, kg H 15 rfl, kg H 16 rfl, kg H 17 rfl, kg H 18 rfl,
    (kg H 19 rfl).trans h8, trivial⟩

/-! ## The window -/

/-- `pick i`: limb a + i, a the value of v 9 -/
theorem nv_foldr_sel {s : S} (g : ℕ → Exp) (a : ℕ) (h9 : nv s (v 9) = a) :
    ∀ as : List ℕ, (∀ a' ∈ as, a' < 2 ^ 64) →
      nv s (as.foldr (fun a' e => .sel (B .eq (v 9) (l a')) (g a') e) (l 0)) = if a ∈ as then nv s (g a) else 0
  | [], _ => by simp [nv_lit s (show 0 < 2 ^ 64 by norm_num)]
  | a' :: r, h => by
    simp only [List.foldr]
    rw [nv_sel (nv_eq h9 (nv_lit s (h a' (by simp))))]
    by_cases e : a = a'
    · subst e; simp
    · rw [if_neg (by simp [e]), nv_foldr_sel g a h9 r (fun b hb => h b (by simp [hb]))]
      simp [e]

theorem nv_pick {s : S} (i a Wv : ℕ) (h9 : nv s (v 9) = a) (ha : a ≤ 8) (hW : Wv < 2 ^ 288)
    (hD : ∀ j ≤ 8, nv s (v (11 + j)) = Wv / 2 ^ (32 * j) % 2 ^ 32) : nv s (pick i) = Wv / 2 ^ (32 * (a + i)) % 2 ^ 32 := by
  unfold pick
  rw [nv_foldr_sel (fun a => if i + a ≤ 8 then v (11 + i + a) else l 0) a h9 (List.range 9)
    (fun b hb => by simp at hb; omega)]
  rw [if_pos (by simp; omega)]
  by_cases h : i + a ≤ 8
  · simp only [if_pos h]; rw [show 11 + i + a = 11 + (a + i) by omega]; exact hD _ (by omega)
  · simp only [if_neg h]; rw [nv_lit s (by norm_num)]
    have : Wv / 2 ^ (32 * (a + i)) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hW (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [this]; simp

/-- one limb of the window: bits 32 k + b .. 32 k + b + 31 of Q 2^(32 k) -/
theorem win_digit (Q b : ℕ) (hb : b ≤ 32) :
    (Q / 2 ^ 32 % 2 ^ 32 * 2 ^ (32 - b) + Q % 2 ^ 32 / 2 ^ b) % 2 ^ 32 = Q / 2 ^ b % 2 ^ 32 := by
  have hP : (2 : ℕ) ^ 32 = 2 ^ (32 - b) * 2 ^ b := by rw [← pow_add]; congr 1; omega
  have hQ : Q = Q % 2 ^ 32 + Q / 2 ^ 32 * 2 ^ (32 - b) * 2 ^ b := by rw [mul_assoc, ← hP]; omega
  have e1 : Q / 2 ^ b = Q / 2 ^ 32 * 2 ^ (32 - b) + Q % 2 ^ 32 / 2 ^ b := by
    conv_lhs => rw [hQ]
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.add_comm]
  rw [e1]
  exact (((Nat.mod_modEq (Q / 2 ^ 32) (2 ^ 32)).mul_right _).add_right _)

theorem window_eq : window = sq [.set 21 (pick 0), .set 22 (pick 1), .set 23 (pick 2), .set 24 (pick 3), .set 25 (pick 4),
    .set 30 (B .and (B .or (B .shr (v 21) (v 10)) (B .shl (v 22) (B .sub (l 32) (v 10)))) (l M32)),
    .set 31 (B .and (B .or (B .shr (v 22) (v 10)) (B .shl (v 23) (B .sub (l 32) (v 10)))) (l M32)),
    .set 32 (B .and (B .or (B .shr (v 23) (v 10)) (B .shl (v 24) (B .sub (l 32) (v 10)))) (l M32)),
    .set 33 (B .and (B .or (B .shr (v 24) (v 10)) (B .shl (v 25) (B .sub (l 32) (v 10)))) (l M32)),
    .set 26 (B .or (B .shl (v 33) (l 32)) (v 32)), .set 27 (B .or (B .shl (v 31) (l 32)) (v 30))] := rfl

/-- the value of one limb of the window -/
theorem nv_wlimb {s : S} {f : ℕ → Option ℕ} (H : Know s f) (p q : ℕ) (X Y b : ℕ) (hp : f p = some X) (hq : f q = some Y)
    (h10 : f 10 = some b) (hb : b < 32) (hX : X < 2 ^ 32) (hY : Y < 2 ^ 32) :
    nv s (B .and (B .or (B .shr (v p) (v 10)) (B .shl (v q) (B .sub (l 32) (v 10)))) (l M32)) =
      (Y * 2 ^ (32 - b) + X / 2 ^ b) % 2 ^ 32 := by
  have hs : Y * 2 ^ (32 - b) < 2 ^ 64 :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hY (by positivity)) (by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
  have hx : X / 2 ^ b < 2 ^ (32 - b) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 32 - b + b = 32 by omega]; exact hX
  exact nv_mask (nv_or_lh (nv_shr (kg H p hp) (kg H 10 h10))
    (nv_shl (kg H q hq) (nv_sub (nv_lit _ (by norm_num)) (kg H 10 h10) (by omega)) hs) (32 - b) (Dvd.intro_left _ rfl) hx) 32 (by norm_num)

def sB (x : BitVec 32) : ℕ := 280 - e1 x
def Yw (x : BitVec 32) : ℕ := W x / 2 ^ sB x

theorem W_lt (x : BitVec 32) : W x < 2 ^ 280 := by
  unfold W; have := emant_lt' x
  calc emant x * TR.Cl < 2 ^ 24 * 2 ^ 256 := mlt this (by unfold TR.Cl; norm_num)
    _ = 2 ^ 280 := by norm_num

theorem Tv_eq (Wv a b i : ℕ) : Wv / 2 ^ (32 * (a + i)) / 2 ^ b = Wv / 2 ^ (32 * a + b) / 2 ^ (32 * i) := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add]; congr 2; ring

theorem hi_eq (Y : ℕ) : Y / 2 ^ (32 * 3) % 2 ^ 32 * 2 ^ 32 + Y / 2 ^ (32 * 2) % 2 ^ 32 = Y / 2 ^ 64 % 2 ^ 64 := by
  rw [show Y / 2 ^ (32 * 3) = Y / 2 ^ 64 / 2 ^ 32 by rw [Nat.div_div_eq_div_mul]; norm_num,
    show Y / 2 ^ (32 * 2) = Y / 2 ^ 64 by norm_num]
  generalize Y / 2 ^ 64 = Z; omega

theorem lo_eq (Y : ℕ) : Y / 2 ^ (32 * 1) % 2 ^ 32 * 2 ^ 32 + Y / 2 ^ (32 * 0) % 2 ^ 32 = Y % 2 ^ 64 := by
  rw [show Y / 2 ^ (32 * 0) = Y by simp, show Y / 2 ^ (32 * 1) = Y / 2 ^ 32 by norm_num]; omega

def winL (x : BitVec 32) : List (ℕ × ℕ) := [(26, Yw x / 2 ^ 64 % 2 ^ 64), (27, Yw x % 2 ^ 64)]

theorem window_spec (s : S) (x : BitVec 32) (h9 : (s.v 9).toNat = sB x / 2 ^ 5) (h10 : (s.v 10).toNat = sB x % 2 ^ 5)
    (hp : KL s (prodL x)) : KL (window.run 1 s) (winL x) := by
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, -⟩ := hp
  have hW := W_lt x
  have he := e1_lt x; have he1 := e1_ge x
  have ha : sB x / 2 ^ 5 ≤ 8 := by unfold sB; omega
  have hb : sB x % 2 ^ 5 < 32 := Nat.mod_lt _ (by norm_num)
  have H : Know s (kf ((9, sB x / 2 ^ 5) :: (10, sB x % 2 ^ 5) :: prodL x)) :=
    kl_know ⟨h9, h10, d0, d1, d2, d3, d4, d5, d6, d7, d8, trivial⟩
  unfold prodL at H
  generalize ea : sB x / 2 ^ 5 = a at *
  generalize eb : sB x % 2 ^ 5 = b at *
  have hsab : sB x = 32 * a + b := by omega
  -- the digits of the window
  have T : ∀ i, W x / 2 ^ (32 * (a + i)) / 2 ^ b % 2 ^ 32 = Yw x / 2 ^ (32 * i) % 2 ^ 32 := by
    intro i; rw [Tv_eq, ← hsab]; rfl
  have dig : ∀ i, (W x / 2 ^ (32 * (a + (i + 1))) % 2 ^ 32 * 2 ^ (32 - b) + W x / 2 ^ (32 * (a + i)) % 2 ^ 32 / 2 ^ b) % 2 ^ 32
      = Yw x / 2 ^ (32 * i) % 2 ^ 32 := by
    intro i
    have e : W x / 2 ^ (32 * (a + (i + 1))) = W x / 2 ^ (32 * (a + i)) / 2 ^ 32 := by
      rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; try ring
    rw [e, win_digit _ b (by omega), T]
  have lt32 : ∀ n, n % 2 ^ 32 < 2 ^ 32 := fun n => Nat.mod_lt _ (by norm_num)
  rw [window_eq]
  refine sq_set (P := fun t => KL t (winL x)) H (nv_pick 0 a (W x) (kg H 9 rfl) ha (hW.trans (by norm_num)) (fun j hj => kg H _ (by interval_cases j <;> rfl))) fun s H => ?_
  refine sq_set (P := fun t => KL t (winL x)) H (nv_pick 1 a (W x) (kg H 9 rfl) ha (hW.trans (by norm_num)) (fun j hj => kg H _ (by interval_cases j <;> rfl))) fun s H => ?_
  refine sq_set (P := fun t => KL t (winL x)) H (nv_pick 2 a (W x) (kg H 9 rfl) ha (hW.trans (by norm_num)) (fun j hj => kg H _ (by interval_cases j <;> rfl))) fun s H => ?_
  refine sq_set (P := fun t => KL t (winL x)) H (nv_pick 3 a (W x) (kg H 9 rfl) ha (hW.trans (by norm_num)) (fun j hj => kg H _ (by interval_cases j <;> rfl))) fun s H => ?_
  refine sq_set (P := fun t => KL t (winL x)) H (nv_pick 4 a (W x) (kg H 9 rfl) ha (hW.trans (by norm_num)) (fun j hj => kg H _ (by interval_cases j <;> rfl))) fun s H => ?_
  refine sq_set (P := fun t => KL t (winL x)) H ((nv_wlimb H 21 22 _ _ b rfl rfl rfl hb (lt32 _) (lt32 _)).trans (dig 0)) fun s H => ?_
  refine sq_set (P := fun t => KL t (winL x)) H ((nv_wlimb H 22 23 _ _ b rfl rfl rfl hb (lt32 _) (lt32 _)).trans (dig 1)) fun s H => ?_
  refine sq_set (P := fun t => KL t (winL x)) H ((nv_wlimb H 23 24 _ _ b rfl rfl rfl hb (lt32 _) (lt32 _)).trans (dig 2)) fun s H => ?_
  refine sq_set (P := fun t => KL t (winL x)) H ((nv_wlimb H 24 25 _ _ b rfl rfl rfl hb (lt32 _) (lt32 _)).trans (dig 3)) fun s H => ?_
  refine sq_set (P := fun t => KL t (winL x)) H
    (nv_or_hl (nv_shl (kg H 33 rfl) (nv_lit _ (by norm_num)) (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (lt32 _) (by positivity)) (by norm_num)))
      (kg H 32 rfl) 32 (Dvd.intro_left _ rfl) (lt32 _)) fun s H => ?_
  refine sq_set1 (P := fun t => KL t (winL x)) H
    (nv_or_hl (nv_shl (kg H 31 rfl) (nv_lit _ (by norm_num)) (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (lt32 _) (by positivity)) (by norm_num)))
      (kg H 30 rfl) 32 (Dvd.intro_left _ rfl) (lt32 _)) fun s H => ?_
  exact ⟨(kg H 26 rfl).trans (hi_eq _), (kg H 27 rfl).trans (lo_eq _), trivial⟩

end One.G.TRP
