import One.G.TrigPD

/-!
# The sin/cos program: z from R², which function of r, and the eleven Horner steps (`horner fn`)
-/

set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

namespace One.G.TRP
open One One.F32
open One.G.TR (gstep gch ks)

/-- g after k of the eleven steps -/
def gi (zl zu cf : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 => gstep zl zu cf (gi zl zu cf k) (11 - k)

theorem gi_eleven (zl zu cf : ℕ) : ks.foldl (gstep zl zu cf) (0, 0) = gi zl zu cf 11 := rfl

theorem c_ge (k cf : ℕ) (hk : k < 11) (hcf : cf ≤ 1) : 2 ≤ (2 * (11 - k) - cf) * (2 * (11 - k) - cf + 1) :=
  le_trans (by norm_num) (Nat.mul_le_mul (show 1 ≤ 2 * (11 - k) - cf by omega) (show 2 ≤ 2 * (11 - k) - cf + 1 by omega))

theorem gi_step (zl zu cf k : ℕ) (hk : k < 11) (hcf : cf ≤ 1) :
    (gi zl zu cf (k + 1)).1 ≤ zl ∧ (gi zl zu cf (k + 1)).2 ≤ zu / 2 + 1 := by
  show (gstep zl zu cf (gi zl zu cf k) (11 - k)).1 ≤ zl ∧ (gstep zl zu cf (gi zl zu cf k) (11 - k)).2 ≤ zu / 2 + 1
  unfold gstep
  have hc := c_ge k cf hk hcf
  generalize (2 * (11 - k) - cf) * (2 * (11 - k) - cf + 1) = c at *
  constructor
  · exact le_trans (Nat.div_le_self _ _) (by omega)
  · have := Nat.div_le_div_left (a := zu - zu * (gi zl zu cf k).1 / 2 ^ 64) hc (by norm_num)
    have : (zu - zu * (gi zl zu cf k).1 / 2 ^ 64) / 2 ≤ zu / 2 := Nat.div_le_div_right (by omega)
    simp only; omega

theorem gi_bd (zl zu cf : ℕ) (hl : zl < 2 ^ 64) (hu : zu < 2 ^ 64) (hcf : cf ≤ 1) :
    ∀ k, k ≤ 11 → (gi zl zu cf k).1 < 2 ^ 64 ∧ (gi zl zu cf k).2 < 2 ^ 64
  | 0, _ => by simp [gi]
  | k + 1, hk => by have := gi_step zl zu cf k (by omega) hcf; omega

def hbody : Stm := sq [
    .set 75 (B .sub (B .mul (l 2) (B .sub (l 11) (v 73))) (v 70)),
    .set 76 (B .mul (v 75) (B .add (v 75) (l 1))),
    mul128 (v 68) (v 72) 77 79,
    .set 77 (B .div (tsub (v 68) (B .add (v 77) (l 1))) (v 76)),
    mul128 (v 69) (v 71) 78 79,
    .set 78 (B .add (B .div (tsub (v 69) (v 78)) (v 76)) (l 1)),
    .set 71 (v 77), .set 72 (v 78)]

theorem horner_eq (fn : ℕ) : horner fn = sq [
  mul128 (v 60) (v 60) 68 79, .set 68 (B .shr (v 68) (v 67)),
  mul128 (v 61) (v 61) 69 79, .set 69 (B .add (B .shr (v 69) (v 67)) (l 1)),
  .set 70 (B .and (B .add (v 63) (l fn)) (l 1)),
  .set 71 (l 0), .set 72 (l 0),
  .loop 73 11 hbody,
  .set 71 (tsub (v 71) (l 1)),
  .set 72 (B .add (v 72) (l 1))] := rfl

def hL (zl zu cf : ℕ) (g : ℕ × ℕ) : List (ℕ × ℕ) := [(68, zl), (69, zu), (70, cf), (71, g.1), (72, g.2)]

/-- the product of two words is below 2^128, its high word at most 2^64 - 2 -/
theorem sq_hi (R : ℕ) (hR : R < 2 ^ 64) : R * R / 2 ^ 64 ≤ 2 ^ 64 - 2 := by
  have : R * R ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  generalize R * R = P at *; norm_num at this; omega

theorem mul_hi_le (a b : ℕ) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : a * b / 2 ^ 64 ≤ 2 ^ 64 - 2 := by
  have : a * b ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  generalize a * b = P at *; norm_num at this; omega

theorem hbody_step (zl zu cf : ℕ) (g : ℕ × ℕ) (hl : zl < 2 ^ 64) (hu : zu < 2 ^ 64) (hcf : cf ≤ 1)
    (hg1 : g.1 < 2 ^ 64) (hg2 : g.2 < 2 ^ 64) (t : S) (k : ℕ) (hk : k < 11)
    (h : KL t (hL zl zu cf g)) : KL (hbody.run 1 (t.setV 73 (BitVec.ofNat 64 k))) (hL zl zu cf (gstep zl zu cf g (11 - k))) := by
  have H := know_loopvar 73 k (by omega) (kl_know h)
  unfold hL at H
  let Q := fun t => KL t (hL zl zu cf (gstep zl zu cf g (11 - k)))
  have hc := c_ge k cf hk hcf
  unfold hbody
  refine sq_set (P := Q) H (nv_sub (nv_mul (nv_lit _ (by norm_num)) (nv_sub (nv_lit _ (by norm_num)) (kg H 73 rfl) (by omega))
    (by omega)) (kg H 70 rfl) (by omega)) fun s H => ?_
  refine sq_set (P := Q) H (nv_mul (kg H 75 rfl) (nv_add (kg H 75 rfl) (nv_lit _ (by norm_num)) (by omega))
    (lt_of_le_of_lt (Nat.mul_le_mul (show 2 * (11 - k) - cf ≤ 22 by omega) (show 2 * (11 - k) - cf + 1 ≤ 23 by omega))
      (by norm_num))) fun s H => ?_
  refine sq_blk (P := Q) (mul128_spec (v 68) (v 72) 77 79 H (fun H' hg => kg H' 68 ((hg 68 (by norm_num)).trans rfl))
    (fun H' hg => kg H' 72 ((hg 72 (by norm_num)).trans rfl)) hl hg2 (by norm_num) (by norm_num) (by norm_num)) fun s H => ?_
  have m1 := mul_hi_le zl g.2 hl hg2
  refine sq_set (P := Q) H (nv_div (nv_tsub (kg H 68 rfl) (nv_add (kg H 77 rfl) (nv_lit _ (by norm_num)) (by omega))) (kg H 76 rfl))
    fun s H => ?_
  refine sq_blk (P := Q) (mul128_spec (v 69) (v 71) 78 79 H (fun H' hg => kg H' 69 ((hg 69 (by norm_num)).trans rfl))
    (fun H' hg => kg H' 71 ((hg 71 (by norm_num)).trans rfl)) hu hg1 (by norm_num) (by norm_num) (by norm_num)) fun s H => ?_
  have d2 : (zu - zu * g.1 / 2 ^ 64) / ((2 * (11 - k) - cf) * (2 * (11 - k) - cf + 1)) ≤ zu / 2 :=
    le_trans (Nat.div_le_div_left hc (by norm_num)) (Nat.div_le_div_right (Nat.sub_le _ _))
  refine sq_set (P := Q) H (nv_add (nv_div (nv_tsub (kg H 69 rfl) (kg H 78 rfl)) (kg H 76 rfl)) (nv_lit _ (by norm_num))
    (by omega)) fun s H => ?_
  refine sq_set (P := Q) H (kg H 77 rfl) fun s H => ?_
  refine sq_set1 (P := Q) H (kg H 78 rfl) fun s H => ?_
  exact ⟨kg H 68 rfl, kg H 69 rfl, kg H 70 rfl, kg H 71 rfl, kg H 72 rfl, trivial⟩

def hIn (Rl Ru q shw : ℕ) : List (ℕ × ℕ) := [(60, Rl), (61, Ru), (63, q), (67, shw)]

def ZlP (Rl shw : ℕ) : ℕ := Rl * Rl / 2 ^ 64 / 2 ^ shw
def ZuP (Ru shw : ℕ) : ℕ := Ru * Ru / 2 ^ 64 / 2 ^ shw + 1

def hOut (fn Rl Ru q shw : ℕ) : List (ℕ × ℕ) :=
  [(68, ZlP Rl shw), (69, ZuP Ru shw), (70, (q + fn) % 2), (71, (gch (ZlP Rl shw) (ZuP Ru shw) ((q + fn) % 2)).1),
   (72, (gch (ZlP Rl shw) (ZuP Ru shw) ((q + fn) % 2)).2)]

theorem horner_spec (fn : ℕ) (hfn : fn ≤ 1) (s : S) (Rl Ru q shw : ℕ) (hRl : Rl < 2 ^ 64) (hRu : Ru < 2 ^ 64) (hq : q < 4)
    (h : KL s (hIn Rl Ru q shw)) : KL ((horner fn).run 1 s) (hOut fn Rl Ru q shw) := by
  have H := kl_know h
  unfold hIn at H
  let Q := fun t => KL t (hOut fn Rl Ru q shw)
  have hl1 : Rl * Rl / 2 ^ 64 ≤ 2 ^ 64 - 2 := sq_hi Rl hRl
  have hu1 : Ru * Ru / 2 ^ 64 ≤ 2 ^ 64 - 2 := sq_hi Ru hRu
  have hl2 : ZlP Rl shw < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hu2 : ZuP Ru shw < 2 ^ 64 := by
    have := Nat.div_le_self (Ru * Ru / 2 ^ 64) (2 ^ shw); unfold ZuP; omega
  rw [horner_eq]
  refine sq_blk (P := Q) (mul128_spec (v 60) (v 60) 68 79 H (fun H' hg => kg H' 60 ((hg 60 (by norm_num)).trans rfl))
    (fun H' hg => kg H' 60 ((hg 60 (by norm_num)).trans rfl)) hRl hRl (by norm_num) (by norm_num) (by norm_num)) fun s H => ?_
  refine sq_set (P := Q) (V := ZlP Rl shw) H (nv_shr (kg H 68 rfl) (kg H 67 rfl)) fun s H => ?_
  refine sq_blk (P := Q) (mul128_spec (v 61) (v 61) 69 79 H (fun H' hg => kg H' 61 ((hg 61 (by norm_num)).trans rfl))
    (fun H' hg => kg H' 61 ((hg 61 (by norm_num)).trans rfl)) hRu hRu (by norm_num) (by norm_num) (by norm_num)) fun s H => ?_
  refine sq_set (P := Q) (V := ZuP Ru shw) H (nv_add (nv_shr (kg H 69 rfl) (kg H 67 rfl)) (nv_lit _ (by norm_num))
    (by unfold ZuP at hu2; omega)) fun s H => ?_
  refine sq_set (P := Q) H (nv_and_one (nv_add (kg H 63 rfl) (nv_lit _ (by omega)) (by omega))) fun s H => ?_
  refine sq_set (P := Q) H (nv_lit _ (by norm_num)) fun s H => ?_
  refine sq_set (P := Q) H (nv_lit _ (by norm_num)) fun s H => ?_
  have hcf : (q + fn) % 2 ≤ 1 := by omega
  have h0 : KL s (hL (ZlP Rl shw) (ZuP Ru shw) ((q + fn) % 2) (gi (ZlP Rl shw) (ZuP Ru shw) ((q + fn) % 2) 0)) :=
    ⟨kg H 68 rfl, kg H 69 rfl, kg H 70 rfl, kg H 71 rfl, kg H 72 rfl, trivial⟩
  have hl := loop_inv 73 11 hbody (fun k t => KL t (hL (ZlP Rl shw) (ZuP Ru shw) ((q + fn) % 2)
      (gi (ZlP Rl shw) (ZuP Ru shw) ((q + fn) % 2) k))) s h0 (fun k hk t ht => by
    have b := gi_bd _ _ _ hl2 hu2 hcf k (by omega)
    exact hbody_step _ _ _ _ hl2 hu2 hcf b.1 b.2 t k hk ht)
  refine sq_blk (P := Q) (kl_know hl) fun s H => ?_
  unfold hL at H
  have b := gi_bd _ _ _ hl2 hu2 hcf 11 le_rfl
  refine sq_set (P := Q) H (nv_tsub (kg H 71 rfl) (nv_lit _ (by norm_num))) fun s H => ?_
  refine sq_set1 (P := Q) H (nv_add (kg H 72 rfl) (nv_lit _ (by norm_num)) ?_) fun s H => ?_
  · have := gi_step (ZlP Rl shw) (ZuP Ru shw) ((q + fn) % 2) 10 (by norm_num) hcf
    rw [show (10 : ℕ) + 1 = 11 from rfl] at this
    omega
  show KL s (hOut fn Rl Ru q shw)
  unfold hOut gch
  rw [gi_eleven]
  exact ⟨kg H 68 rfl, kg H 69 rfl, kg H 70 rfl, kg H 71 rfl, kg H 72 rfl, trivial⟩

end One.G.TRP
