import One.G.TrigRed

/-!
# sin and cos: every answer of the plan other than 0x7fc00001 is the definition's answer

`alg_right_sin`: `alg 0 x ≠ Rf → SinDef x (alg 0 x)`; `alg_right_cos`: `alg 1 x ≠ Rf → CosDef x (alg 1 x)`.
From `reduce` (the quadrant and ρ), `gch_encl` (the series, Horner and its whole numbers) and `rounded_between`.
-/

set_option linter.all false
set_option maxRecDepth 20000
set_option exponentiation.threshold 600

namespace One.G.TR

open Real One.F32

/-! ## The quadrants -/

theorem sin_quad (K : ℕ) (w : ℝ) :
    sin (K * (π / 2) + w) = (if 2 ≤ K % 4 then -1 else 1) * (if K % 4 % 2 = 1 then cos w else sin w) := by
  have hK := Nat.div_add_mod K 4
  have e : (K : ℝ) * (π / 2) + w = (w + ((K % 4 : ℕ) : ℝ) * (π / 2)) + ((K / 4 : ℕ) : ℝ) * (2 * π) := by
    have : (K : ℝ) = 4 * ((K / 4 : ℕ) : ℝ) + ((K % 4 : ℕ) : ℝ) := by exact_mod_cast hK.symm
    rw [this]; ring
  rw [e, sin_add_nat_mul_two_pi]
  have h4 : K % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize K % 4 = q at *
  interval_cases q
  · simp
  · simp [sin_add_pi_div_two]
  · rw [show w + ((2 : ℕ) : ℝ) * (π / 2) = w + π by push_cast; ring, sin_add_pi]; simp
  · rw [show w + ((3 : ℕ) : ℝ) * (π / 2) = (w + π) + π / 2 by push_cast; ring, sin_add_pi_div_two, cos_add_pi]; simp

theorem cos_quad (K : ℕ) (w : ℝ) :
    cos (K * (π / 2) + w) = (if K % 4 = 1 ∨ K % 4 = 2 then -1 else 1) * (if K % 4 % 2 = 1 then sin w else cos w) := by
  have hK := Nat.div_add_mod K 4
  have e : (K : ℝ) * (π / 2) + w = (w + ((K % 4 : ℕ) : ℝ) * (π / 2)) + ((K / 4 : ℕ) : ℝ) * (2 * π) := by
    have : (K : ℝ) = 4 * ((K / 4 : ℕ) : ℝ) + ((K % 4 : ℕ) : ℝ) := by exact_mod_cast hK.symm
    rw [this]; ring
  rw [e, cos_add_nat_mul_two_pi]
  have h4 : K % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize K % 4 = q at *
  interval_cases q
  · simp
  · simp [cos_add_pi_div_two]
  · rw [show w + ((2 : ℕ) : ℝ) * (π / 2) = w + π by push_cast; ring, cos_add_pi]; simp
  · rw [show w + ((3 : ℕ) : ℝ) * (π / 2) = (w + π) + π / 2 by push_cast; ring, cos_add_pi_div_two, sin_add_pi]; simp

/-! ## The two ends -/

set_option simprocs false in
theorem zq_bounds (x : BitVec 32) (ρ : ℝ) (h0 : 0 ≤ ρ) (he : 128 ≤ 2 * er x) (hR1 : (Rl x : ℝ) ≤ ρ * 2 ^ er x)
    (hR2 : ρ * 2 ^ er x ≤ Ru x) : (Zl x : ℝ) ≤ 2 ^ 64 * ρ ^ 2 ∧ 2 ^ 64 * ρ ^ 2 ≤ Zu x := by
  have hsh : sh x + 64 + 64 = 2 * er x := by unfold sh; omega
  have hP : (2 : ℝ) ^ (2 * er x) = 2 ^ 64 * 2 ^ sh x * 2 ^ 64 := by rw [← hsh, pow_add, pow_add]; ring
  have hP' : (2 : ℝ) ^ er x * 2 ^ er x = 2 ^ 64 * 2 ^ sh x * 2 ^ 64 := by rw [← hP, ← pow_add]; ring_nf
  have hD : (0 : ℝ) < 2 ^ 64 * 2 ^ sh x := by positivity
  have hRl0 : (0 : ℝ) ≤ Rl x := by positivity
  constructor
  · unfold Zl; rw [Nat.div_div_eq_div_mul]
    obtain ⟨a, _⟩ := fl_bounds (Rl x * Rl x) (2 ^ 64 * 2 ^ sh x) (by positivity)
    push_cast at a
    have : (Rl x : ℝ) * Rl x ≤ (ρ * 2 ^ er x) * (ρ * 2 ^ er x) := mul_le_mul hR1 hR1 hRl0 (le_trans hRl0 hR1)
    have e : (ρ * 2 ^ er x) * (ρ * 2 ^ er x) = 2 ^ 64 * ρ ^ 2 * (2 ^ 64 * 2 ^ sh x) := by
      rw [show (ρ * 2 ^ er x) * (ρ * 2 ^ er x) = ρ ^ 2 * (2 ^ er x * 2 ^ er x) by ring, hP']; ring
    rw [e] at this
    have := le_trans a this
    exact le_of_mul_le_mul_right this hD
  · unfold Zu; rw [Nat.div_div_eq_div_mul]
    obtain ⟨_, b⟩ := fl_bounds (Ru x * Ru x) (2 ^ 64 * 2 ^ sh x) (by positivity)
    push_cast at b ⊢
    have : (ρ * 2 ^ er x) * (ρ * 2 ^ er x) ≤ (Ru x : ℝ) * Ru x := mul_le_mul hR2 hR2 (by positivity) (le_trans (by positivity) hR2)
    have e : (ρ * 2 ^ er x) * (ρ * 2 ^ er x) = 2 ^ 64 * ρ ^ 2 * (2 ^ 64 * 2 ^ sh x) := by
      rw [show (ρ * 2 ^ er x) * (ρ * 2 ^ er x) = ρ ^ 2 * (2 ^ er x * 2 ^ er x) by ring, hP']; ring
    rw [e] at this
    have := lt_of_le_of_lt this b
    exact (lt_of_mul_lt_mul_right this hD.le).le

theorem uc_le (fn : ℕ) (x : BitVec 32) : uc fn x ≤ 1 := by unfold uc; omega

set_option simprocs false in
/-- the value that the two ends hold: cos ρ or sin ρ, in units of 2^-298 -/
theorem ends_encl (fn : ℕ) (x : BitVec 32) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (he : 128 ≤ 2 * er x) (h298 : er x ≤ 298)
    (hR1 : (Rl x : ℝ) ≤ ρ * 2 ^ er x) (hR2 : ρ * 2 ^ er x ≤ Ru x) :
    (zL fn x : ℝ) ≤ (if uc fn x = 1 then cos ρ else sin ρ) * 2 ^ 298 ∧
      (if uc fn x = 1 then cos ρ else sin ρ) * 2 ^ 298 ≤ zU fn x := by
  obtain ⟨z1, z2⟩ := zq_bounds x ρ h0 he hR1 hR2
  have hz0 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hz1 : ρ ^ 2 ≤ 1 := pow_le_one₀ h0 h1.le
  have hcf := uc_le fn x
  obtain ⟨g1, g2⟩ := gch_encl (Zl x) (Zu x) (uc fn x) hcf (ρ ^ 2) hz0 hz1 (by linarith) (by linarith)
  have hS0 := ST_ge (uc fn x) hcf hz0 hz1
  have hS1 := ST_le (uc fn x) hcf hz0 hz1
  have hG : G fn x = gch (Zl x) (Zu x) (uc fn x) := by unfold G; rfl
  rw [← hG] at g1 g2
  set S := ST (uc fn x) (ρ ^ 2)
  by_cases hu : uc fn x = 1
  · have hc : cos ρ = S := by rw [cos_ST]; simp only [S, hu]
    simp only [zL, zU, if_pos hu]; rw [hc]
    have hG1 : (G fn x).1 ≤ 2 ^ 64 := by
      have : ((G fn x).1 : ℝ) ≤ 2 ^ 64 := by linarith
      exact_mod_cast this
    constructor
    · push_cast
      have hA : (((2 ^ 64 - (G fn x).2 : ℕ)) : ℝ) ≤ 2 ^ 64 * S := by
        apply cast_tsub_le _ _ _ (by positivity); push_cast; linarith
      generalize 2 ^ 64 - (G fn x).2 = Y at hA ⊢
      obtain ⟨a, _⟩ := fl_bounds Y 2 (by norm_num)
      have a2 : ((Y / 2 : ℕ) : ℝ) * 2 ≤ Y := by exact_mod_cast a
      have : ((Y / 2 : ℕ) : ℝ) ≤ 2 ^ 64 * S / 2 := by
        rw [le_div_iff₀ (by norm_num)]; linarith
      calc ((Y / 2 : ℕ) : ℝ) * 2 ^ 235 ≤ 2 ^ 64 * S / 2 * 2 ^ 235 := by gcongr
        _ = S * 2 ^ 298 := by ring
    · push_cast
      have hA : 2 ^ 64 * S ≤ (((2 ^ 64 - (G fn x).1 : ℕ)) : ℝ) := by
        refine le_trans ?_ (le_cast_tsub _ _); push_cast; linarith
      generalize 2 ^ 64 - (G fn x).1 = Y at hA ⊢
      have : 2 ^ 64 * S / 2 ≤ (((Y + 1) / 2 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]
        have hY : ((Y + 1) / 2 : ℕ) * 2 + 1 ≥ Y + 1 := by omega
        have hY' : (((Y + 1) / 2 : ℕ) : ℝ) * 2 + 1 ≥ (Y : ℝ) + 1 := by exact_mod_cast hY
        linarith
      calc S * 2 ^ 298 = 2 ^ 64 * S / 2 * 2 ^ 235 := by ring
        _ ≤ _ := by gcongr
  · have hu0 : uc fn x = 0 := by omega
    have hs : sin ρ = ρ * S := by rw [sin_ST]; simp only [S, hu0]
    simp only [zL, zU, if_neg hu]; rw [hs]
    have hW : ∀ t : ℝ, 0 ≤ t → t * 2 ^ er x * 2 ^ (298 - er x) = t * 2 ^ 298 := by
      intro t _; rw [mul_assoc, ← pow_add, show er x + (298 - er x) = 298 by omega]
    have hG1 : ((G fn x).1 : ℝ) / 2 ^ 64 ≤ 1 - S := by rw [div_le_iff₀ (by positivity)]; linarith
    have hG2 : 1 - S ≤ ((G fn x).2 : ℝ) / 2 ^ 64 := by rw [le_div_iff₀ (by positivity)]; linarith
    have hRl0 : (0 : ℝ) ≤ Rl x := by positivity
    constructor
    · push_cast
      obtain ⟨_, b⟩ := fl_bounds (Rl x * (G fn x).2) (2 ^ 64) (by positivity)
      push_cast at b
      have b' : (Rl x : ℝ) * (G fn x).2 / 2 ^ 64 < ((Rl x * (G fn x).2 / 2 ^ 64 : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      have hA : ((Rl x - (Rl x * (G fn x).2 / 2 ^ 64 + 1) : ℕ) : ℝ) ≤ ρ * 2 ^ er x * S := by
        apply cast_tsub_le _ _ _ (by positivity); push_cast
        have e : (Rl x : ℝ) - Rl x * (G fn x).2 / 2 ^ 64 = Rl x * (1 - (G fn x).2 / 2 ^ 64) := by ring
        rcases le_total ((G fn x).2 / 2 ^ 64 : ℝ) 1 with hg | hg
        · have : (Rl x : ℝ) * (1 - (G fn x).2 / 2 ^ 64) ≤ Rl x * S := mul_le_mul_of_nonneg_left (by linarith) hRl0
          have : (Rl x : ℝ) * S ≤ ρ * 2 ^ er x * S := mul_le_mul_of_nonneg_right hR1 hS0
          linarith
        · have : (Rl x : ℝ) * (1 - (G fn x).2 / 2 ^ 64) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hRl0 (by linarith)
          have : 0 ≤ ρ * 2 ^ er x * S := by positivity
          linarith
      calc (((Rl x - (Rl x * (G fn x).2 / 2 ^ 64 + 1) : ℕ) : ℝ)) * 2 ^ (298 - er x) ≤ ρ * 2 ^ er x * S * 2 ^ (298 - er x) := by
            gcongr
        _ = ρ * S * 2 ^ 298 := by rw [show ρ * 2 ^ er x * S = (ρ * S) * 2 ^ er x by ring, hW _ (by positivity)]
    · push_cast
      obtain ⟨a, _⟩ := fl_bounds (Ru x * (G fn x).1) (2 ^ 64) (by positivity)
      push_cast at a
      have a' : ((Ru x * (G fn x).1 / 2 ^ 64 : ℕ) : ℝ) ≤ (Ru x : ℝ) * (G fn x).1 / 2 ^ 64 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hA : ρ * 2 ^ er x * S ≤ ((Ru x - Ru x * (G fn x).1 / 2 ^ 64 : ℕ) : ℝ) := by
        refine le_trans ?_ (le_cast_tsub _ _)
        have e : (Ru x : ℝ) - Ru x * (G fn x).1 / 2 ^ 64 = Ru x * (1 - (G fn x).1 / 2 ^ 64) := by ring
        have : ρ * 2 ^ er x * S ≤ Ru x * S := mul_le_mul_of_nonneg_right hR2 hS0
        have : (Ru x : ℝ) * S ≤ Ru x * (1 - (G fn x).1 / 2 ^ 64) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      calc ρ * S * 2 ^ 298 = ρ * 2 ^ er x * S * 2 ^ (298 - er x) := by
            rw [show ρ * 2 ^ er x * S = (ρ * S) * 2 ^ er x by ring, hW _ (by positivity)]
        _ ≤ _ := by gcongr

/-! ## The answer -/

theorem rz_zero : rz 0 = 0 := by simp [rz, place]

theorem answer_bits (b : Bool) (v : ℕ) (hv : v ≤ 2139095040) :
    neg (BitVec.ofNat 32 ((if b then 2 ^ 31 else 0) + v)) = b ∧
      magB (BitVec.ofNat 32 ((if b then 2 ^ 31 else 0) + v)) = BitVec.ofNat 32 v := by
  cases b <;> simp only [neg, magB, BitVec.toNat_ofNat, if_true, if_false, Bool.false_eq_true] <;>
    refine ⟨?_, ?_⟩ <;> (try congr 1) <;> (try simp) <;> omega

theorem alg_eq (fn : ℕ) (x : BitVec 32) (hr : alg fn x ≠ Rf) (hf : F32.Finite x) :
    badR x = false ∧ ¬ (2 * er x < 128) ∧ rz (zL fn x) = rz (zU fn x) ∧
      alg fn x = (if sgn fn x then 2 ^ 31 else 0) + rz (zL fn x) := by
  have hE : expo x ≠ 255 := by unfold F32.Finite at hf; omega
  unfold alg at hr ⊢
  rw [if_neg hE] at hr ⊢
  by_cases h1 : (badR x || decide (2 * er x < 128)) = true
  · rw [if_pos h1] at hr; exact absurd rfl hr
  · rw [if_neg h1] at hr ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1
    have hb : badR x = false := by simpa using h1.1
    by_cases h2 : rz (zL fn x) = rz (zU fn x)
    · exact ⟨hb, h1.2, h2, by rw [if_pos h2]⟩
    · rw [if_neg h2] at hr; exact absurd rfl hr

theorem small_of_zero (x : BitVec 32) (hv : val x = 0) : small x = true ∧ expo x = 0 ∧ frac x = 0 := by
  have hs : size x = 0 := by
    unfold val at hv
    have hu : (units x : ℝ) = 0 := by
      rcases div_eq_zero_iff.1 hv with h | h
      · exact h
      · exact absurd h (by positivity)
    have hu' : units x = 0 := by exact_mod_cast hu
    unfold units at hu'; split at hu' <;> omega
  have he : expo x = 0 := by
    by_contra h; unfold size at hs; rw [if_neg h] at hs
    have : 0 < (2 ^ 23 + frac x) * 2 ^ (expo x - 1) := by positivity
    omega
  refine ⟨?_, he, ?_⟩
  · rw [small_iff]; unfold e1; omega
  · unfold size at hs; rw [if_pos he] at hs; exact hs

theorem pos_T (fn : ℕ) (x : BitVec 32) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hp : uc fn x = 0 → 0 < ρ) :
    0 < (if uc fn x = 1 then cos ρ else sin ρ) := by
  have hpi := pi_gt_three
  split
  · apply cos_pos_of_mem_Ioo; constructor <;> linarith
  · rename_i h; exact sin_pos_of_pos_of_lt_pi (hp (by have := uc_le fn x; omega)) (by linarith)

/-- from the magnitude and the sign to the definition's two parts -/
theorem finish (fn : ℕ) (x : BitVec 32) (v T : ℝ) (hT : 0 < T) (hv : v = if sgn fn x then -T else T)
    (hL : (zL fn x : ℝ) ≤ T * 2 ^ 298) (hU : T * 2 ^ 298 ≤ zU fn x) (heq : rz (zL fn x) = rz (zU fn x)) :
    neg (BitVec.ofNat 32 ((if sgn fn x then 2 ^ 31 else 0) + rz (zL fn x))) = decide (v < 0) ∧
      RoundedR (|v| * 2 ^ 298) (magB (BitVec.ofNat 32 ((if sgn fn x then 2 ^ 31 else 0) + rz (zL fn x)))) := by
  obtain ⟨b1, b2⟩ := answer_bits (sgn fn x) (rz (zL fn x)) (rz_le _)
  rw [b1, b2]
  have habs : |v| = T := by rw [hv]; split <;> simp [abs_of_pos hT]
  constructor
  · rw [hv]; cases sgn fn x <;> simp <;> linarith
  · rw [habs]
    have hL' := rz_rounded (zL fn x)
    have hU' := rz_rounded (zU fn x)
    rw [← heq] at hU'
    apply rounded_between hL' hU' (by positivity)
    · rw [Int.cast_natCast]; exact hL
    · rw [Int.cast_natCast]; exact hU

theorem sin_val (x : BitVec 32) : sin (val x) = (if neg x then -1 else 1) * sin |val x| := by
  conv_lhs => rw [val_sign x]
  split <;> simp [sin_neg]

/-- **Every answer of the plan for sin other than 0x7fc00001 is `SinDef`.** -/
theorem alg_right_sin (x : BitVec 32) (hr : alg 0 x ≠ Rf) : SinDef x (BitVec.ofNat 32 (alg 0 x)) := by
  refine ⟨fun hf hv => ?_, fun hf hv => ?_, fun hf => ?_⟩
  · obtain ⟨hb, he, heq, ha⟩ := alg_eq 0 x hr hf
    obtain ⟨K, ρ, hK, h0, h1, hR1, hR2, hval, hpos, hz, h298, _⟩ := reduce x hf hb he
    have hρ : 0 < ρ := lt_of_le_of_ne h0 (fun h => hv (hz h.symm))
    have hT := pos_T 0 x ρ h0 h1 (fun _ => hρ)
    obtain ⟨e1', e2'⟩ := ends_encl 0 x ρ h0 h1 (by omega) h298 hR1 hR2
    rw [ha]
    apply finish 0 x _ _ hT _ e1' e2' heq
    rw [sin_val, hval, sin_quad, hK]
    have hq4 : qd x < 4 := by rw [← hK]; exact Nat.mod_lt _ (by norm_num)
    unfold sgn uc
    generalize qd x = q at *
    cases hn : neg x <;> cases hg : ngr x <;> interval_cases q <;> simp [sin_neg, cos_neg]
  · have ⟨hsm, hex, hfr⟩ := small_of_zero x hv
    obtain ⟨hb, he, heq, ha⟩ := alg_eq 0 x hr hf
    obtain ⟨K, ρ, hK, h0, h1, hR1, hR2, hval, hpos, hz, h298, _⟩ := reduce x hf hb he
    have hng : ngr x = false := by unfold ngr; rw [hsm]; rfl
    have hq : qd x = 0 := by unfold qd; rw [if_pos hsm]
    rw [hng, hv, abs_zero] at hval; simp only [Bool.false_eq_true, if_false] at hval
    have hρ : ρ = 0 := by
      have : (0 : ℝ) ≤ K * (π / 2) := by positivity
      linarith
    have hu : uc 0 x = 0 := by unfold uc; rw [hq]
    obtain ⟨e1', _⟩ := ends_encl 0 x ρ h0 h1 (by omega) h298 hR1 hR2
    rw [if_neg (by omega), hρ, sin_zero, zero_mul] at e1'
    have hz0 : zL 0 x = 0 := by exact_mod_cast le_antisymm e1' (by positivity)
    have hs : sgn 0 x = neg x := by unfold sgn; rw [hq, hng]; simp
    rw [ha, hz0, rz_zero, hs]
    apply BitVec.eq_of_toNat_eq
    have hlt := x.isLt
    unfold expo at hex; unfold frac at hfr; unfold neg
    cases h : decide (2 ^ 31 ≤ x.toNat) <;> simp at h <;> simp [BitVec.toNat_ofNat, h] <;> omega
  · have hE : expo x = 255 := by unfold F32.Finite at hf; have := Nat.mod_lt (x.toNat / 2 ^ 23) (show 0 < 2 ^ 8 by norm_num); unfold expo at *; omega
    unfold alg; rw [if_pos hE]

theorem cos_val (x : BitVec 32) : cos (val x) = cos |val x| := (cos_abs _).symm

/-- **Every answer of the plan for cos other than 0x7fc00001 is `CosDef`.** -/
theorem alg_right_cos (x : BitVec 32) (hr : alg 1 x ≠ Rf) : CosDef x (BitVec.ofNat 32 (alg 1 x)) := by
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · obtain ⟨hb, he, heq, ha⟩ := alg_eq 1 x hr hf
    obtain ⟨K, ρ, hK, h0, h1, hR1, hR2, hval, hpos, hz, h298, _⟩ := reduce x hf hb he
    have hp : uc 1 x = 0 → 0 < ρ := by
      intro hu; apply hpos
      cases hs : small x
      · exact rfl
      · exfalso; unfold uc at hu; unfold qd at hu; rw [if_pos hs] at hu; simp at hu
    have hT := pos_T 1 x ρ h0 h1 hp
    obtain ⟨e1', e2'⟩ := ends_encl 1 x ρ h0 h1 (by omega) h298 hR1 hR2
    rw [ha]
    apply finish 1 x _ _ hT _ e1' e2' heq
    rw [cos_val, hval, cos_quad, hK]
    have hq4 : qd x < 4 := by rw [← hK]; exact Nat.mod_lt _ (by norm_num)
    unfold sgn uc
    generalize qd x = q at *
    cases hg : ngr x <;> interval_cases q <;> simp [sin_neg, cos_neg]
  · have hE : expo x = 255 := by unfold F32.Finite at hf; have := Nat.mod_lt (x.toNat / 2 ^ 23) (show 0 < 2 ^ 8 by norm_num); unfold expo at *; omega
    unfold alg; rw [if_pos hE]

theorem alg_lt (fn : ℕ) (x : BitVec 32) : alg fn x < 2 ^ 32 := by
  have := rz_le (zL fn x)
  unfold alg Rf; split_ifs <;> omega

end One.G.TR
