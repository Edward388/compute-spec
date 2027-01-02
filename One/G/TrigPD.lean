import One.G.TrigPC

/-!
# The sin/cos program: R from below and above, the exponent, the quadrant and the flag (`rvals`)

The values are given for any m (the top word of the normalised A), d (its doublings) and the fields; which plan values they
are is settled in the last file.
-/

set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

namespace One.G.TRP
open One One.F32
open One.G.TR (nstep normA dOf mOf)

theorem Pl_val : Pl = 14488038916154245684 := rfl
theorem Pu_val : Pu = 14488038916154245685 := rfl

def jP (m : ℕ) : ℕ := if m * Pl / 2 ^ 64 < 2 ^ 63 - 2 ^ 32 then 1 else 0
theorem jP_le (m : ℕ) : jP m ≤ 1 := by unfold jP; split <;> omega

theorem jP_cond (m : ℕ) : jP m = 1 → m * Pl / 2 ^ 64 < 2 ^ 63 - 2 ^ 32 := by
  unfold jP; split_ifs with h <;> simp_all

def RlP (m : ℕ) : ℕ := if jP m = 1 then m * Pl / 2 ^ 63 else m * Pl / 2 ^ 64
def RuP (m : ℕ) : ℕ := (if jP m = 1 then (m + 2) * Pu / 2 ^ 63 else (m + 2) * Pu / 2 ^ 64) + 1
def RuW (m : ℕ) : ℕ :=
  ((if jP m = 1 then (m + 2) * Pu / 2 ^ 64 * 2 % 2 ^ 64 + (m + 2) * Pu % 2 ^ 64 / 2 ^ 63 else (m + 2) * Pu / 2 ^ 64) + 1) % 2 ^ 64
def flP (m : ℕ) : ℕ := if 2 ^ 64 ≤ RuP m then 1 else 0

theorem div63 (Q : ℕ) : Q / 2 ^ 63 = Q / 2 ^ 64 * 2 + Q % 2 ^ 64 / 2 ^ 63 := by omega

theorem RuW_eq (m : ℕ) (hm : m < 2 ^ 64) (h : RuP m < 2 ^ 64) : RuW m = RuP m := by
  unfold RuW RuP at *
  by_cases hj : jP m = 1
  · simp only [hj, if_true] at h ⊢
    rw [div63 ((m + 2) * Pu)] at h ⊢
    have hb : (m + 2) * Pu % 2 ^ 64 / 2 ^ 63 < 2 := by omega
    generalize (m + 2) * Pu / 2 ^ 64 = a at *
    generalize (m + 2) * Pu % 2 ^ 64 / 2 ^ 63 = b at *
    omega
  · simp only [hj, if_false] at h ⊢; omega

theorem v56_eq (m : ℕ) : ((m * Pu % 2 ^ 64) + (2 * Pu - 2 ^ 64)) % 2 ^ 64 = (m + 2) * Pu % 2 ^ 64 := by
  rw [show (m + 2) * Pu = m * Pu + 2 * Pu by ring]; generalize m * Pu = a; rw [Pu_val]; omega

theorem v54_lt (m : ℕ) (hm : m < 2 ^ 64) : m * Pu / 2 ^ 64 + 1 < 2 ^ 64 := by rw [Pu_val]; omega
theorem v54_lt2 (m : ℕ) (hm : m < 2 ^ 64) (c : ℕ) : m * Pu / 2 ^ 64 + 1 + (if c < m * Pu % 2 ^ 64 then 1 else 0) < 2 ^ 64 := by
  rw [Pu_val]; split_ifs <;> omega

theorem v57_eq (m : ℕ) : m * Pu / 2 ^ 64 + 1 + (if (m + 2) * Pu % 2 ^ 64 < m * Pu % 2 ^ 64 then 1 else 0) = (m + 2) * Pu / 2 ^ 64 := by
  rw [show (m + 2) * Pu = m * Pu + 2 * Pu by ring]; generalize m * Pu = a; rw [Pu_val]; split_ifs <;> omega

theorem fl_1 (Q : ℕ) : max (if 2 ^ 63 - 1 < Q / 2 ^ 64 then 1 else 0)
    ((if Q / 2 ^ 64 = 2 ^ 63 - 1 then 1 else 0) * (if 2 ^ 63 - 1 < Q % 2 ^ 64 then 1 else 0)) =
    if 2 ^ 64 ≤ Q / 2 ^ 63 + 1 then 1 else 0 := by
  rw [div63]
  have hb : Q % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  have hb2 : Q % 2 ^ 64 / 2 ^ 63 = if 2 ^ 63 - 1 < Q % 2 ^ 64 then 1 else 0 := by split_ifs <;> omega
  rw [hb2]
  generalize Q / 2 ^ 64 = a
  generalize Q % 2 ^ 64 = b at *
  split_ifs <;> omega

theorem fl_0 (Q : ℕ) (hQ : Q < 2 ^ 64) : (if Q = 2 ^ 64 - 1 then 1 else 0) = if 2 ^ 64 ≤ Q + 1 then 1 else 0 := by
  split_ifs <;> omega

def sel01 (c a b : ℕ) : ℕ := if c ≠ 0 then a else b

def erP (sm E d m : ℕ) : ℕ := sel01 sm (190 - E) (61 + jP m + d)

def rvIn (M E sm kq rb c1 z d m : ℕ) : List (ℕ × ℕ) :=
  [(5, M), (6, E), (7, sm), (28, kq), (29, rb), (31, c1), (34, z), (35, d), (37, m)]

def rvOut (M E sm kq rb c1 z d m : ℕ) : List (ℕ × ℕ) :=
  [(60, sel01 sm (M * 2 ^ 40) (RlP m)), (61, sel01 sm (M * 2 ^ 40) (RuW m)), (62, erP sm E d m),
   (63, sel01 sm 0 (sel01 rb ((kq + 1) % 4) kq)), (64, sel01 sm 0 rb), (65, sel01 sm 0 (max (max c1 z) (flP m))),
   (66, if 2 * erP sm E d m < 128 then 1 else 0), (67, (2 * erP sm E d m + (2 ^ 64 - 128)) % 2 ^ 64)]

theorem rvals_eq : rvals = sq [
  mul128 (v 37) (l Pl) 50 51,
  .set 52 (B .lt (v 50) (l (2 ^ 63 - 2 ^ 32))),
  .set 53 (.sel (v 52) (B .or (B .shl (v 50) (l 1)) (B .shr (v 51) (l 63))) (v 50)),
  mul128 (v 37) (l Pu) 54 55,
  .set 56 (B .add (v 55) (l (2 * Pu - 2 ^ 64))),
  .set 57 (B .add (B .add (v 54) (l 1)) (B .lt (v 56) (v 55))),
  .set 58 (B .add (.sel (v 52) (B .or (B .shl (v 57) (l 1)) (B .shr (v 56) (l 63))) (v 57)) (l 1)),
  .set 59 (.sel (v 52) (B .or (B .lt (l (2 ^ 63 - 1)) (v 57)) (B .and (B .eq (v 57) (l (2 ^ 63 - 1))) (B .lt (l (2 ^ 63 - 1)) (v 56))))
    (B .eq (v 57) (l (2 ^ 64 - 1)))),
  .set 60 (.sel (v 7) (B .shl (v 5) (l 40)) (v 53)),
  .set 61 (.sel (v 7) (B .shl (v 5) (l 40)) (v 58)),
  .set 62 (.sel (v 7) (B .sub (l 190) (v 6)) (B .add (B .add (l 61) (v 52)) (v 35))),
  .set 63 (.sel (v 7) (l 0) (.sel (v 29) (B .and (B .add (v 28) (l 1)) (l 3)) (v 28))),
  .set 64 (.sel (v 7) (l 0) (v 29)),
  .set 65 (.sel (v 7) (l 0) (B .or (B .or (v 31) (v 34)) (v 59))),
  .set 66 (B .lt (B .mul (l 2) (v 62)) (l 128)),
  .set 67 (B .sub (B .mul (l 2) (v 62)) (l 128))] := rfl

theorem nv_and3 {s : S} {a : Exp} {A : ℕ} (ha : nv s a = A) : nv s (B .and a (l 3)) = A % 4 := by
  have := nv_mask (s := s) ha 2 (by norm_num); simpa using this

theorem le1 {c : Prop} [Decidable c] : (if c then 1 else 0) ≤ 1 := by split <;> omega

theorem rvals_spec (s : S) (M E sm kq rb c1 z d m : ℕ) (hM : M < 2 ^ 24) (hE : E < 256)
    (hsm : sm = if E < 126 then 1 else 0) (hrb : rb ≤ 1) (hc1 : c1 ≤ 1) (hz : z ≤ 1) (hd : d ≤ 41) (hm : m < 2 ^ 64)
    (hkq : kq < 4) (h : KL s (rvIn M E sm kq rb c1 z d m)) : KL (rvals.run 1 s) (rvOut M E sm kq rb c1 z d m) := by
  have H := kl_know h
  unfold rvIn at H
  let Q := fun t => KL t (rvOut M E sm kq rb c1 z d m)
  have hPl : Pl < 2 ^ 64 := by rw [Pl_val]; norm_num
  have hPu : Pu < 2 ^ 64 := by (try simp only [Pu_val, Pl_val]); norm_num
  rw [rvals_eq]
  refine sq_blk (P := Q) (mul128_spec (v 37) (l Pl) 50 51 H ((fun H' hg => kg H' 37 ((hg 37 (by norm_num)).trans rfl))) (rd_l hPl) hm hPl (by norm_num)
    (by norm_num) (by norm_num)) fun s H => ?_
  refine sq_set (P := Q) (V := jP m) H (nv_lt' (kg H 50 rfl) (nv_lit _ (by norm_num))) fun s H => ?_
  refine sq_set (P := Q) (V := RlP m) H ?_ fun s H => ?_
  · rw [nv_sel (kg H 52 rfl)]
    split_ifs with hc
    · have hc' : m * Pl / 2 ^ 64 < 2 ^ 63 - 2 ^ 32 := by unfold jP at hc; split_ifs at hc with c <;> first | exact c | simp at hc
      rw [nv_or_hl (nv_shl (kg H 50 rfl) (nv_lit _ (by norm_num)) (by omega)) (nv_shr (kg H 51 rfl) (nv_lit _ (by norm_num))) 1
        (Dvd.intro_left _ rfl) (by omega)]
      unfold RlP jP; rw [if_pos hc', if_pos rfl]; omega
    · rw [kg H 50 rfl]; unfold RlP; rw [if_neg (by omega)]
  refine sq_blk (P := Q) (mul128_spec (v 37) (l Pu) 54 55 H ((fun H' hg => kg H' 37 ((hg 37 (by norm_num)).trans rfl))) (rd_l hPu) hm hPu (by norm_num)
    (by norm_num) (by norm_num)) fun s H => ?_
  have hQ : (m + 2) * Pu / 2 ^ 64 < 2 ^ 64 := by rw [Pu_val]; omega
  refine sq_set (P := Q) H (nv_eqv (nv_add_wrap (kg H 55 rfl) (nv_lit _ (by rw [Pu_val]; norm_num))) (v56_eq m)) fun s H => ?_
  refine sq_set (P := Q) H (nv_eqv (nv_add (nv_add (kg H 54 rfl) (nv_lit _ (by norm_num)) (v54_lt m hm))
    (nv_lt' (kg H 56 rfl) (kg H 55 rfl)) (v54_lt2 m hm _)) (v57_eq m)) fun s H => ?_
  refine sq_set (P := Q) (V := RuW m) H ?_ fun s H => ?_
  · rw [nv_add_wrap (nv_sel (kg H 52 rfl)) (nv_lit _ (by norm_num))]
    split_ifs with hc
    · rw [nv_or_hl (nv_shlm (kg H 57 rfl) (nv_lit _ (by norm_num))) (nv_shr (kg H 56 rfl) (nv_lit _ (by norm_num))) 1
        ((Nat.dvd_mod_iff (by norm_num)).2 (Dvd.intro_left _ rfl)) (by omega)]
      have hc' : jP m = 1 := by have := jP_le m; omega
      unfold RuW; rw [if_pos hc', pow_one]
    · rw [kg H 57 rfl]
      have hc' : ¬ jP m = 1 := by omega
      unfold RuW; rw [if_neg hc']
  refine sq_set (P := Q) (V := flP m) H ?_ fun s H => ?_
  · rw [nv_sel (kg H 52 rfl)]
    split_ifs with hc
    · rw [nv_or01 (nv_lt' (nv_lit _ (by norm_num)) (kg H 57 rfl)) (nv_and01 (nv_eq (kg H 57 rfl) (nv_lit _ (by norm_num)))
        (nv_lt' (nv_lit _ (by norm_num)) (kg H 56 rfl)) le1 le1) le1 (by split_ifs <;> omega)]
      have hc' : jP m = 1 := by have := jP_le m; omega
      unfold flP RuP; rw [if_pos hc']; exact fl_1 _
    · rw [nv_eq (kg H 57 rfl) (nv_lit _ (by norm_num))]
      have hc' : ¬ jP m = 1 := by omega
      unfold flP RuP; rw [if_neg hc']; exact fl_0 _ hQ
  have hsm1 : sm ≤ 1 := by rw [hsm]; exact le1
  have hRl : RlP m < 2 ^ 64 := by
    unfold RlP; split_ifs with c
    · have := jP_cond m c; rw [Pl_val] at this ⊢; omega
    · rw [Pl_val]; omega
  refine sq_set (P := Q) (V := sel01 sm (M * 2 ^ 40) (RlP m)) H ?_ fun s H => ?_
  · rw [nv_sel (kg H 7 rfl), nv_shl (kg H 5 rfl) (nv_lit _ (by norm_num)) (by omega), kg H 53 rfl]; rfl
  refine sq_set (P := Q) (V := sel01 sm (M * 2 ^ 40) (RuW m)) H ?_ fun s H => ?_
  · rw [nv_sel (kg H 7 rfl), nv_shl (kg H 5 rfl) (nv_lit _ (by norm_num)) (by omega), kg H 58 rfl]; rfl
  refine sq_set (P := Q) (V := erP sm E d m) H ?_ fun s H => ?_
  · rw [nv_sel (kg H 7 rfl)]; unfold erP sel01
    split_ifs with hc
    · exact nv_sub (nv_lit _ (by norm_num)) (kg H 6 rfl) (by split_ifs at hsm <;> omega)
    · exact nv_add (nv_add (nv_lit _ (by norm_num)) (kg H 52 rfl) (by unfold jP; split_ifs <;> omega)) (kg H 35 rfl)
        (by unfold jP; split_ifs <;> omega)
  have her : erP sm E d m ≤ 190 := by unfold erP sel01 jP; split_ifs <;> omega
  refine sq_set (P := Q) (V := sel01 sm 0 (sel01 rb ((kq + 1) % 4) kq)) H ?_ fun s H => ?_
  · rw [nv_sel (kg H 7 rfl), nv_sel (kg H 29 rfl), nv_and3 (nv_add (kg H 28 rfl) (nv_lit _ (by norm_num)) (by omega)), kg H 28 rfl, nv_lit _ (by norm_num)]; rfl
  refine sq_set (P := Q) (V := sel01 sm 0 rb) H ?_ fun s H => ?_
  · rw [nv_sel (kg H 7 rfl), kg H 29 rfl, nv_lit _ (by norm_num)]; rfl
  refine sq_set (P := Q) (V := sel01 sm 0 (max (max c1 z) (flP m))) H ?_ fun s H => ?_
  · rw [nv_sel (kg H 7 rfl), nv_or01 (nv_or01 (kg H 31 rfl) (kg H 34 rfl) hc1 hz) (kg H 59 rfl) (by omega)
      (by unfold flP; exact le1), nv_lit _ (by norm_num)]; rfl
  refine sq_set (P := Q) H (nv_lt' (nv_mul (nv_lit _ (by norm_num)) (kg H 62 rfl) (by omega)) (nv_lit _ (by norm_num)))
    fun s H => ?_
  refine sq_set1 (P := Q) H (nv_sub_wrap (nv_mul (nv_lit _ (by norm_num)) (kg H 62 rfl) (by omega)) (nv_lit _ (by norm_num)))
    fun s H => ?_
  exact ⟨kg H 60 rfl, kg H 61 rfl, kg H 62 rfl, kg H 63 rfl, kg H 64 rfl, kg H 65 rfl, kg H 66 rfl, kg H 67 rfl, trivial⟩

end One.G.TRP
