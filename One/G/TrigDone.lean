import One.G.TrigChain
import One.G.TrigLetters

/-!
# The sin/cos program computes `alg` (no hypothesis left)

`prog_is_alg_sin : ProgIsAlgSin`, `prog_is_alg_cos : ProgIsAlgCos`, and with them `letters_sin_right'` and
`letters_cos_right'`: the letters of sin32.c / cos32.c give sin / cos rounded once to fp32 whenever they do not give
0x7fc00001, with nothing assumed.
-/

set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

namespace One.G.TRP
open One One.F32
open One.G.TR (nstep normA dOf mOf gch)

def xorN (A B : ℕ) : ℕ := if A = B then 0 else 1
theorem xorN_le (A B : ℕ) : xorN A B ≤ 1 := by unfold xorN; split <;> omega
theorem ite01 (p : Prop) [Decidable p] : (if p then 1 else 0) ≤ 1 := by split <;> omega

/-- the sign bit that `sign fn` computes from v4 = n, v63 = q, v64 = g, v70 = c -/
def sgv (fn n q g c : ℕ) : ℕ :=
  xorN (if fn = 0 then xorN n (if 1 < q then 1 else 0) else max (if q = 1 then 1 else 0) (if q = 2 then 1 else 0))
    (g * (if c = 0 then 1 else 0))

theorem sgv_le (fn n q g c : ℕ) : sgv fn n q g c ≤ 1 := xorN_le _ _

theorem sgv_bool (fn q u : ℕ) (hfn : fn ≤ 1) (hq : q < 4) (hu : u ≤ 1) (a b : Bool) :
    sgv fn (if a then 1 else 0) q (if b then 1 else 0) u =
      if ((if fn = 0 then a ^^ decide (2 ≤ q) else decide (q = 1 ∨ q = 2)) ^^ (b && decide (u = 0))) then 1 else 0 := by
  interval_cases fn <;> interval_cases q <;> interval_cases u <;> cases a <;> cases b <;> decide

theorem res_val (fn : ℕ) (s : S) {E n q g a b c r1 r2 : ℕ}
    (h2 : nv s (v 2) = E) (h4 : nv s (v 4) = n) (h63 : nv s (v 63) = q) (h64 : nv s (v 64) = g) (h65 : nv s (v 65) = a)
    (h66 : nv s (v 66) = b) (h70 : nv s (v 70) = c) (h95 : nv s (v 95) = r1) (h115 : nv s (v 115) = r2)
    (hn : n ≤ 1) (hg : g ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1) (hr : r1 < 2 ^ 31) :
    nv s (res fn) = if E = 255 then 2143289344 else if max a b ≠ 0 then 2143289345
      else if r1 = r2 then sgv fn n q g c * 2 ^ 31 + r1 else 2143289345 := by
  have hA : nv s (if fn = 0 then B .xor (v 4) (B .lt (l 1) (v 63)) else B .or (B .eq (v 63) (l 1)) (B .eq (v 63) (l 2))) =
      (if fn = 0 then xorN n (if 1 < q then 1 else 0) else max (if q = 1 then 1 else 0) (if q = 2 then 1 else 0)) := by
    split
    · exact nv_xor01 h4 (nv_lt' (nv_lit _ (by norm_num)) h63) hn (ite01 _)
    · exact nv_or01 (nv_eq h63 (nv_lit _ (by norm_num))) (nv_eq h63 (nv_lit _ (by norm_num))) (ite01 _) (ite01 _)
  have hA1 : (if fn = 0 then xorN n (if 1 < q then 1 else 0) else max (if q = 1 then 1 else 0) (if q = 2 then 1 else 0)) ≤ 1 := by
    split
    · exact xorN_le _ _
    · exact max_le (ite01 _) (ite01 _)
  have hs : nv s (sign fn) = sgv fn n q g c := by
    unfold sign
    exact nv_xor01 hA (nv_and01 h64 (nv_eq h70 (nv_lit _ (by norm_num))) hg (ite01 _)) hA1 (mul_le1 hg (ite01 _))
  have hsl : nv s (B .shl (sign fn) (l 31)) = sgv fn n q g c * 2 ^ 31 :=
    nv_shl hs (nv_lit _ (by norm_num)) (by have := sgv_le fn n q g c; omega)
  unfold res
  rw [nv_sel (nv_eq h2 (nv_lit _ (by norm_num)))]
  by_cases hE : E = 255
  · rw [if_pos (show (if E = 255 then 1 else 0) ≠ 0 by simp [hE]), if_pos hE, nv_lit _ (by norm_num)]
  rw [if_neg (show ¬ (if E = 255 then 1 else 0) ≠ 0 by simp [hE]), if_neg hE, nv_sel (nv_or01 h65 h66 ha hb)]
  by_cases hm : max a b ≠ 0
  · rw [if_pos hm, if_pos hm, nv_lit _ (by norm_num)]
  rw [if_neg hm, if_neg hm, nv_sel (nv_eq h95 h115)]
  by_cases he : r1 = r2
  · rw [if_pos (show (if r1 = r2 then 1 else 0) ≠ 0 by simp [he]), if_pos he, nv_or_hl hsl h95 31 (dvd_mul_left _ _) hr]
  · rw [if_neg (show ¬ (if r1 = r2 then 1 else 0) ≠ 0 by simp [he]), if_neg he, nv_lit _ (by norm_num)]

theorem RlP_lt (m : ℕ) (hm : m < 2 ^ 64) : RlP m < 2 ^ 64 := by
  have hP : m * Pl < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hm (by rw [Pl_val]; norm_num)
  unfold RlP
  by_cases h : jP m = 1
  · rw [if_pos h]; unfold jP at h; split_ifs at h with hc
    · generalize m * Pl = P at hP hc ⊢; omega
  · rw [if_neg h]; generalize m * Pl = P at hP ⊢; exact Nat.div_lt_of_lt_mul hP

section
variable (fn : ℕ) (x : BitVec 32)

theorem RlV_lt : RlV x < 2 ^ 64 := by
  have := emant_lt' x; have := RlP_lt _ (m0_lt x)
  unfold RlV sel01; split_ifs <;> omega

theorem RuV_lt : RuV x < 2 ^ 64 := by
  have := emant_lt' x
  unfold RuV sel01 RuW; split_ifs
  all_goals first | omega | exact Nat.mod_lt _ (by norm_num)

/-- when the program sets no flag, its values are the plan's -/
theorem vals_good (hF : ¬ (TR.badR x || decide (2 * TR.er x < 128)) = true) :
    qV x = TR.qd x ∧ ngV x = (if TR.ngr x then 1 else 0) ∧ RlV x = TR.Rl x ∧ RuV x = TR.Ru x ∧ erV x = TR.er x ∧
      128 ≤ 2 * TR.er x := by
  have h128 : 128 ≤ 2 * TR.er x := by
    by_contra h; exact hF (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr (by omega))
  have hrb : TR.rb x < 2 := Nat.mod_lt _ (by norm_num)
  by_cases hs : TR.small x = true
  · have hsm := (small_sm x).1 hs
    refine ⟨?_, ?_, ?_, ?_, er_eq x (Or.inl hs), h128⟩
    · unfold qV sel01 TR.qd; rw [if_pos hsm, if_pos hs]
    · unfold ngV sel01 TR.ngr; rw [if_pos hsm, hs]; rfl
    · unfold RlV sel01 TR.Rl; rw [if_pos hsm, if_pos hs]
    · unfold RuV sel01 TR.Ru; rw [if_pos hsm, if_pos hs]
  · have hs' : TR.small x = false := by simpa using hs
    have hsm : ¬ sm x ≠ 0 := fun h => hs ((small_sm x).2 h)
    have hF' : ¬ max (f65V x) (f66V x) ≠ 0 := fun h => hF ((flag_iff x).1 h)
    have h65 : f65V x = 0 := by have := le_max_left (f65V x) (f66V x); omega
    unfold f65V sel01 at h65; rw [if_neg hsm] at h65
    have hc1 : c1U (U x) = 0 := by have := le_max_left (max (c1U (U x)) (zz x)) (flP (m0 x)); have := le_max_left (c1U (U x)) (zz x); omega
    have hfl : flP (m0 x) = 0 := by have := le_max_right (max (c1U (U x)) (zz x)) (flP (m0 x)); omega
    have hc : ¬ (rbU (U x) = 1 ∧ FvU (U x) = 2 ^ 126 - 1) := by
      intro h; unfold c1U at hc1; rw [if_pos h] at hc1; exact absurd hc1 (by norm_num)
    have hRu : RuP (m0 x) < 2 ^ 64 := by unfold flP at hfl; split_ifs at hfl with h; omega
    refine ⟨?_, ?_, ?_, ?_, er_eq x (Or.inr hc), h128⟩
    · unfold qV sel01 TR.qd; rw [if_neg hsm, if_neg (show ¬ TR.small x = true by simp [hs'])]
      show (if TR.rb x ≠ 0 then (TR.kq x + 1) % 4 else TR.kq x) = if TR.rb x = 0 then TR.kq x else (TR.kq x + 1) % 4
      by_cases h : TR.rb x = 0 <;> simp [h]
    · unfold ngV sel01 TR.ngr; rw [if_neg hsm, hs']
      show TR.rb x = if (!false && decide (TR.rb x ≠ 0)) = true then 1 else 0
      by_cases h : TR.rb x = 0 <;> simp [h] <;> omega
    · unfold RlV sel01; rw [if_neg hsm]; exact Rl_eq x hs' hc
    · unfold RuV sel01; rw [if_neg hsm, RuW_eq _ (m0_lt x) hRu]; exact Ru_eq x hs' hc

theorem sq_div_lt (R k : ℕ) (hR : R < 2 ^ 64) : R * R / 2 ^ 64 / 2 ^ k < 2 ^ 64 := by
  have h1 : R * R / 2 ^ 64 / 2 ^ k ≤ R * R / 2 ^ 64 := Nat.div_le_self _ _
  have h2 : R * R < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hR hR
  have h3 : R * R / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul h2
  omega

theorem G_bd (hl : TR.Rl x < 2 ^ 64) (hr : TR.Ru x < 2 ^ 64) : (TR.G fn x).1 ≤ 2 ^ 64 ∧ (TR.G fn x).2 ≤ 2 ^ 64 := by
  have hu : TR.uc fn x ≤ 1 := by unfold TR.uc; omega
  have g := gi_step (TR.Zl x) (TR.Zu x) (TR.uc fn x) 10 (by norm_num) hu
  rw [show (10 : ℕ) + 1 = 11 from rfl] at g
  have hZl : TR.Zl x < 2 ^ 64 := sq_div_lt _ _ hl
  have hZu : TR.Zu x ≤ 2 ^ 64 := by unfold TR.Zu; have := sq_div_lt _ (TR.sh x) hr; omega
  unfold TR.G; rw [gch_eq]; simp only
  constructor <;> omega

theorem ends_good (hF : ¬ (TR.badR x || decide (2 * TR.er x < 128)) = true) :
    m1V fn x * 2 ^ ccV fn x = TR.zL fn x ∧ m2V fn x * 2 ^ ccV fn x = TR.zU fn x := by
  obtain ⟨hq, -, hRl, hRu, he, h128⟩ := vals_good x hF
  have hle := erP_le x
  have hsh : shV x = TR.sh x := by unfold shV TR.sh; rw [he]; unfold erV at he; omega
  have hc : cfV fn x = TR.uc fn x := by unfold cfV TR.uc; rw [hq]
  have hG : GV fn x = TR.G fn x := by unfold GV TR.G TR.Zl TR.Zu ZlP ZuP; rw [hRl, hRu, hsh, hc]
  have hb := G_bd fn x (hRl ▸ RlV_lt x) (hRu ▸ RuV_lt x)
  unfold m1V m2V ccV TR.zL TR.zU; rw [hc, hG, hRl, hRu, he]
  by_cases hu : TR.uc fn x = 1
  · simp only [sel01, hu, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, pow_one]
    rw [half_lo _ hb.2, half_hi _ hb.1]; exact ⟨rfl, rfl⟩
  · have hu0 : TR.uc fn x = 0 := by have : TR.uc fn x < 2 := Nat.mod_lt _ (by norm_num); omega
    simp only [sel01, hu0, ne_eq, not_true_eq_false, ↓reduceIte, zero_ne_one]; constructor <;> first | rfl | trivial

theorem body_alg (hfn : fn ≤ 1) (s0 : S) (h0 : (s0.v 0).toNat = x.toNat) :
    nv ((sq [pre, prod, window, quad, rvals, horner fn, ends, round 80 85 95, round 81 105 115]).run 1 s0) (res fn) =
      TR.alg fn x := by
  have K := kl_know (chain fn hfn x s0 h0)
  unfold endL at K
  have hn : x.toNat / 2 ^ 31 ≤ 1 := by have := x.isLt; omega
  have hg : ngV x ≤ 1 := by unfold ngV sel01 rbU; split <;> omega
  have ha : f65V x ≤ 1 := by
    unfold f65V sel01 c1U zz flP; split_ifs <;> simp
  have hb : f66V x ≤ 1 := ite01 _
  have hr : F32.rz (m1V fn x * 2 ^ ccV fn x) < 2 ^ 31 := lt_of_le_of_lt (F32.rz_le _) (by norm_num)
  rw [res_val fn _ (kg K 2 rfl) (kg K 4 rfl) (kg K 63 rfl) (kg K 64 rfl) (kg K 65 rfl) (kg K 66 rfl) (kg K 70 rfl)
    (kg K 95 rfl) (kg K 115 rfl) hn hg ha hb hr]
  unfold TR.alg
  by_cases hE : F32.expo x = 255
  · rw [if_pos hE, if_pos hE]
  rw [if_neg hE, if_neg hE]
  by_cases hF : (TR.badR x || decide (2 * TR.er x < 128)) = true
  · rw [if_pos (show max (f65V x) (f66V x) ≠ 0 from (flag_iff x).2 hF), if_pos hF]; rfl
  rw [if_neg (show ¬ max (f65V x) (f66V x) ≠ 0 from fun h => hF ((flag_iff x).1 h)), if_neg hF]
  obtain ⟨e1', e2'⟩ := ends_good fn x hF
  obtain ⟨hq, hng, -, -, -, -⟩ := vals_good x hF
  rw [e1', e2']
  have hsg : sgv fn (x.toNat / 2 ^ 31) (qV x) (ngV x) (cfV fn x) = if TR.sgn fn x then 1 else 0 := by
    have hn' : x.toNat / 2 ^ 31 = if F32.neg x then 1 else 0 := by
      unfold F32.neg; have := x.isLt; split_ifs with h <;> simp at h <;> omega
    have hq4 : TR.qd x < 4 := by have hU : TR.Ub x < 2 ^ 128 := U_lt x; unfold TR.qd TR.kq; split_ifs <;> omega
    have hc : cfV fn x = TR.uc fn x := by unfold cfV TR.uc; rw [hq]
    rw [hn', hq, hng, hc, sgv_bool fn _ _ hfn hq4 (by unfold TR.uc; omega)]
    rfl
  rw [hsg]
  split_ifs <;> simp_all [F32.Rf]

end

theorem prog_is_alg (fn : ℕ) (hfn : fn ≤ 1) (x y : ℕ → BitVec 32) :
    (prog fn).answerW 64 32 x y 1 = BitVec.ofNat 32 (TR.alg fn (x 0)) := by
  rw [ans_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact congrArg (· % 2 ^ 32) (body_alg fn (x 0) hfn _ (start_v0 x y))

end One.G.TRP

namespace One.C

/-- **The program of sin32.c computes `alg 0`** (no hypothesis). -/
theorem prog_is_alg_sin : ProgIsAlgSin := One.G.TRP.prog_is_alg 0 (by norm_num)
/-- **The program of cos32.c computes `alg 1`** (no hypothesis). -/
theorem prog_is_alg_cos : ProgIsAlgCos := One.G.TRP.prog_is_alg 1 (by norm_num)

/-- **The letters of sin32.c give sin rounded once to fp32 whenever they do not give 0x7fc00001** (nothing assumed). -/
theorem letters_sin_right' (x y : ℕ → BitVec 32) :
    ∃ f r, readBackT .u32 .u32 (lettersT .u32 .u32 theSin) = some f ∧ f.answerW 64 32 32 x y 1 = some r ∧
      (r ≠ 0x7fc00001#32 → One.G.TR.SinDef (x 0) r) :=
  letters_sin_right prog_is_alg_sin x y

/-- **The letters of cos32.c give cos rounded once to fp32 whenever they do not give 0x7fc00001** (nothing assumed). -/
theorem letters_cos_right' (x y : ℕ → BitVec 32) :
    ∃ f r, readBackT .u32 .u32 (lettersT .u32 .u32 theCos) = some f ∧ f.answerW 64 32 32 x y 1 = some r ∧
      (r ≠ 0x7fc00001#32 → One.G.TR.CosDef (x 0) r) :=
  letters_cos_right prog_is_alg_cos x y

end One.C
