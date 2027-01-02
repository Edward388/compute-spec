import One.G.MeanMath
import One.G.RoundBD

/-!
# The end of softmax: arithmetic of natural numbers only

* `cutD`: the quotient e / t of an fp32 number e (whole number `A`, scale `sE`) by an fp64 number t (`T`, scale `c`):
  the floor of A' 2^60 / T with A' = A moved up to 53 bits, its rest as the sticky bit, rounded to fp64 as
  `One.F64.quot_from_sticky` asks (units 2^-1135);
* `cutE`: that fp64 number cut to bf16, subnormal numbers included (as `cutC` of the mean, for 7 bits of fraction).
-/

set_option linter.all false
set_option exponentiation.threshold 3000
set_option maxRecDepth 100000

namespace One.G.SM
open One

/-- **the quotient to fp64.** -/
theorem cutD {A sE lg T c Q R h p up mB : ℕ}
    (hA1 : 2 ^ lg ≤ A) (hA2 : A < 2 ^ (lg + 1)) (hlg : lg ≤ 23)
    (hT1 : 2 ^ 52 ≤ T) (hT2 : T < 2 ^ 53) (hc1 : 1022 ≤ c) (hc2 : c ≤ 1062) (hsE : sE ≤ 126)
    (hQ : Q = A * 2 ^ (52 - lg) * 2 ^ 60 / T) (hR : R = A * 2 ^ (52 - lg) * 2 ^ 60 % T)
    (hh : h = Q / 2 ^ 60) (hp : p = 7 + h)
    (hup : up = if Q / 2 ^ (p - 1) % 2 = 1 ∧ (Q / 2 ^ p % 2 = 1 ∨ Q % 2 ^ (p - 1) ≠ 0 ∨ R ≠ 0) then 1 else 0)
    (hmB : mB = (h + sE + lg + 1894 - c) * 2 ^ 52 + Q / 2 ^ p + up) :
    F64.Q61.Rounded (F64.stickyZ (((A * 2 ^ sE : ℕ) : ℤ) * 2 ^ 1999) (T * 2 ^ c)) (F64.Q61.pack false mB) ∧
      832 * 2 ^ 52 ≤ mB ∧ mB < 1025 * 2 ^ 52 := by
  have hTp : 0 < T := lt_of_lt_of_le (by norm_num) hT1
  set A' := A * 2 ^ (52 - lg) with hA'
  have a1 : 2 ^ 52 ≤ A' := by
    calc 2 ^ 52 = 2 ^ lg * 2 ^ (52 - lg) := by rw [← pow_add]; congr 1; omega
      _ ≤ A' := Nat.mul_le_mul_right _ hA1
  have a2 : A' < 2 ^ 53 := by
    calc A' < 2 ^ (lg + 1) * 2 ^ (52 - lg) := Nat.mul_lt_mul_of_pos_right hA2 (by positivity)
      _ = 2 ^ 53 := by rw [← pow_add]; congr 1; omega
  set X := A' * 2 ^ 60 with hX
  have hdm : X = Q * T + R := by rw [hQ, hR]; exact (Nat.div_add_mod' X T).symm
  have hRT : R < T := by rw [hR]; exact Nat.mod_lt _ hTp
  -- the size of Q
  have Q1 : 2 ^ 59 ≤ Q := by
    rw [hQ]; apply (Nat.le_div_iff_mul_le hTp).2
    calc 2 ^ 59 * T ≤ 2 ^ 59 * 2 ^ 53 := Nat.mul_le_mul_left _ hT2.le
      _ = 2 ^ 52 * 2 ^ 60 := by norm_num
      _ ≤ X := Nat.mul_le_mul_right _ a1
  have Q2 : Q < 2 ^ 61 := by
    rw [hQ]; apply (Nat.div_lt_iff_lt_mul hTp).2
    calc X < 2 ^ 53 * 2 ^ 60 := Nat.mul_lt_mul_of_pos_right a2 (by positivity)
      _ = 2 ^ 61 * 2 ^ 52 := by norm_num
      _ ≤ 2 ^ 61 * T := Nat.mul_le_mul_left _ hT1
  have hcase : (h = 0 ∧ Q < 2 ^ 60) ∨ (h = 1 ∧ 2 ^ 60 ≤ Q) := by
    have d1 : Q / 2 ^ 60 < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by norm_num at Q2 ⊢; omega)
    rcases Nat.lt_or_ge Q (2 ^ 60) with hq | hq
    · left; exact ⟨by rw [hh]; exact Nat.div_eq_of_lt hq, hq⟩
    · right; refine ⟨?_, hq⟩
      have d2 : 1 ≤ Q / 2 ^ 60 := (Nat.le_div_iff_mul_le (by positivity)).2 (by rw [one_mul]; exact hq)
      rw [hh]; omega
  have hh1 : h ≤ 1 := by rcases hcase with ⟨a, -⟩ | ⟨a, -⟩ <;> omega
  set l := 59 + h with hl
  have l1 : 2 ^ l ≤ Q := by
    rcases hcase with ⟨a, b⟩ | ⟨a, b⟩
    · rw [hl, a]; exact Q1
    · rw [hl, a]; exact b
  have l2 : Q < 2 ^ (l + 1) := by
    rcases hcase with ⟨a, b⟩ | ⟨a, b⟩
    · rw [hl, a]; exact b
    · rw [hl, a]; exact Q2
  -- the exact quotient in units 2^-1135
  set G := sE + 1947 + lg with hG
  set g := G - c with hg
  have hgc : G = g + c := by omega
  set u : ℤ := (((A * 2 ^ sE : ℕ) : ℤ) * 2 ^ 1999) with hu
  have hun : u.natAbs = A * 2 ^ (sE + 1999) := by
    rw [hu, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]; norm_num; ring
  have hX2 : u.natAbs * 2 ^ 60 = X * 2 ^ g * 2 ^ c := by
    rw [hun, hX, hA']
    calc A * 2 ^ (sE + 1999) * 2 ^ 60 = A * 2 ^ (sE + 1999 + 60) := by rw [mul_assoc, ← pow_add]
      _ = A * 2 ^ (52 - lg + 60 + g + c) := by rw [show sE + 1999 + 60 = 52 - lg + 60 + g + c by omega]
      _ = _ := by rw [pow_add, pow_add, pow_add]; ring
  have hcp : 0 < 2 ^ c := by positivity
  set n := T * 2 ^ c with hn
  have hnp : 0 < n := by positivity
  have hdiv : u.natAbs * 2 ^ 60 / n = (X * 2 ^ g) / T := by
    rw [hX2, hn]; exact Nat.mul_div_mul_right _ _ hcp
  have hmod : (u.natAbs * 2 ^ 60 % n = 0) ↔ ((X * 2 ^ g) % T = 0) := by
    rw [hX2, hn, Nat.mul_mod_mul_right]; constructor
    · intro h0; rcases Nat.mul_eq_zero.1 h0 with h0 | h0
      · exact h0
      · exact absurd h0 hcp.ne'
    · intro h0; rw [h0, zero_mul]
  have hXg : X * 2 ^ g = R * 2 ^ g + Q * 2 ^ g * T := by rw [hdm]; ring
  set x := R * 2 ^ g with hx
  have hxT : x / T < 2 ^ g := by
    rw [Nat.div_lt_iff_lt_mul hTp, hx, mul_comm (2 ^ g)]; exact Nat.mul_lt_mul_of_pos_right hRT (by positivity)
  set ρ := 2 * (x / T) + (if x % T = 0 then 0 else 1) with hρ
  have hsn : F64.stickyN u n = Q * 2 ^ (g + 1) + ρ := by
    unfold F64.stickyN; rw [hdiv]
    have e1 : X * 2 ^ g / T = x / T + Q * 2 ^ g := by rw [hXg, Nat.add_mul_div_right _ _ hTp]
    have e2 : (u.natAbs * 2 ^ 60 % n = 0) ↔ (x % T = 0) := by rw [hmod, hXg, Nat.add_mul_mod_self_right]
    rw [e1, hρ]
    by_cases hz : x % T = 0
    · rw [if_pos (e2.2 hz), if_pos hz]; ring
    · rw [if_neg (fun h' => hz (e2.1 h')), if_neg hz]; ring
  have hρ1 : ρ < 2 ^ (g + 1) := by rw [hρ, pow_succ]; split <;> omega
  have hg53 : 53 ≤ g := by omega
  have hρ0 : ρ = 0 ↔ R = 0 := by
    rw [hρ]; constructor
    · intro h0; by_contra h2
      have k1 : x / T = 0 := by split at h0 <;> omega
      have k2 : 2 ^ 53 ≤ x := by
        calc 2 ^ 53 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg53
          _ ≤ x := by rw [hx]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h2)
      have : T ≤ x := by omega
      have : 1 ≤ x / T := (Nat.le_div_iff_mul_le hTp).2 (by omega)
      omega
    · intro h0; rw [hx, h0]; simp
  have sn : SeenF 52 (F64.stickyN u n) 0 Q (g + 1) R := by
    refine ⟨⟨ρ, ?_, hρ1, hρ0.symm⟩, Or.inr (le_trans (by norm_num) Q1)⟩
    rw [pow_zero, mul_one, hsn]
  have hp' : p = if l + 1 < (61 + 0 - (g + 1)) + (52 + 1) then 61 + 0 - (g + 1) else l - 52 := by
    rw [if_neg (by omega)]; omega
  obtain ⟨-, -, k, hk, hk61, hn1, hn2, hq, hup'⟩ := cut_facts (f := 52) (E := 61) (l := l) (p := p) (by norm_num) sn (Or.inr l1) l2 hp' hup
  have hk' : k - 61 = h + sE + lg + 1894 - c := by omega
  have hpos := F64.stickyN_pos u n hnp (by
    intro h0; rw [h0, Int.natAbs_zero] at hun
    have : 0 < A * 2 ^ (sE + 1999) := Nat.mul_pos (lt_of_lt_of_le (by positivity) hA1) (by positivity)
    omega)
  have hzn : (F64.stickyZ u n).natAbs = F64.stickyN u n := MN.natAbs_stickyZ u n
  have hu0 : ¬ u < 0 := not_lt.2 (by rw [hu]; positivity)
  have hzs : decide (F64.stickyZ u n < 0) = false := by
    unfold F64.stickyZ; rw [if_neg hu0]
    have : (0:ℤ) ≤ (F64.stickyN u n : ℤ) := by positivity
    simp only [one_mul, decide_eq_false_iff_not, not_lt]; exact this
  have hq1 : Q / 2 ^ p < 2 ^ 53 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact lt_of_lt_of_le l2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hup1 : up ≤ 1 := by rw [hup]; split <;> omega
  have hF1 : h + sE + lg + 1894 - c ≤ 1022 := by omega
  have hF2 : 832 ≤ h + sE + lg + 1894 - c := by omega
  set F := h + sE + lg + 1894 - c with hF
  have hc : F * 2 ^ 52 ≤ 1022 * 2 ^ 52 := Nat.mul_le_mul_right _ hF1
  have hc' : 832 * 2 ^ 52 ≤ F * 2 ^ 52 := Nat.mul_le_mul_right _ hF2
  have hval : mB < 9218868437227405312 := by rw [hmB]; norm_num at hq1 hc ⊢; omega
  refine ⟨?_, ?_, ?_⟩
  · have r := F64.Q61.rounded_steps (z := F64.stickyZ u n) (p := k) (up := up) hk61 (by rw [hzn]; exact hn1) (by rw [hzn]; exact hn2) (by rw [hzn]; exact hup')
    have e3 : (k - 61) * 4503599627370496 + Q / 2 ^ p + up = mB := by rw [hmB, hk']; norm_num
    rwa [hzn, hq, e3, min_eq_left hval.le, hzs] at r
  · rw [hmB]; exact le_trans hc' (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  · rw [hmB]; norm_num at hq1 hc ⊢; omega

/-- **fp64 to bf16.** `u` with |u| = qb 2^kb (units 2^-1074); the place `p` of the cut (subnormal numbers below 896). -/
theorem cutE {u : ℤ} {qb kb p up : ℕ} (hu : u.natAbs = qb * 2 ^ kb) (hqb1 : 2 ^ 52 ≤ qb) (hqb2 : qb < 2 ^ 53)
    (hp : p = if kb < 896 then 941 - kb else 45)
    (hup : up = if qb / 2 ^ (p - 1) % 2 = 1 ∧ (qb / 2 ^ p % 2 = 1 ∨ qb % 2 ^ (p - 1) ≠ 0 ∨ 0 ≠ 0) then 1 else 0) :
    B16.D.Rounded u (B16.D.pack (decide (u < 0)) (min ((p + kb - 941) * 2 ^ 7 + qb / 2 ^ p + up) 32640)) := by
  have sn : SeenF 7 (qb * 2 ^ kb) 0 qb kb 0 := ⟨⟨0, by simp, by positivity, by simp⟩, Or.inr (le_trans (by norm_num) hqb1)⟩
  have hp' : p = if 52 + 1 < (941 + 0 - kb) + (7 + 1) then 941 + 0 - kb else 52 - 7 := by
    rw [hp]; by_cases h : kb < 896
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  obtain ⟨-, -, k, hk, hk941, hn1, hn2, hq, hup'⟩ := cut_facts (f := 7) (E := 941) (l := 52) (by norm_num) sn (Or.inr hqb1) hqb2 hp' hup
  have r := B16.D.rounded_steps (z := u) (p := k) (up := up) hk941 (by rw [hu]; exact hn1) (by rw [hu]; exact hn2) (by rw [hu]; exact hup')
  have e3 : (k - 941) * 128 = (p + kb - 941) * 2 ^ 7 := by rw [show k - 941 = p + kb - 941 by omega]; norm_num
  rwa [hu, hq, e3] at r

theorem bd_zero : B16.D.Rounded 0 (B16.D.pack false 0) := by
  have := B16.D.rounded_steps (z := 0) (p := 941) (up := 0) le_rfl (by norm_num) (Or.inl rfl) (by norm_num)
  simpa using this

end One.G.SM
