import One.G.TrigMath

/-!
# sin and cos: the reduction

`reduce`: for a finite x that the plan does not flag, |val x| = K π/2 ± ρ with K mod 4 the quadrant `qd x`, the sign
`ngr x`, and ρ 2^er between the whole numbers `Rl x` and `Ru x`; ρ > 0 unless x is ±0, and ρ < 1.
The two pieces: |x| < 1/2 (no reduction, ρ = |x| exactly), and the reduction by Cl = ⌊2^257/π⌋ and Pl = ⌊π 2^62⌋,
whose nearness to 2^257/π and π 2^62 is proved in One/G/TrigPi.lean from Mathlib's bounds of π.
-/

set_option linter.all false
set_option maxRecDepth 20000
set_option exponentiation.threshold 600

namespace One.G.TR

open Real One.F32

theorem emant_lt (x : BitVec 32) : emant x < 2 ^ 24 := by
  unfold emant; have := Nat.mod_lt x.toNat (show 0 < 2 ^ 23 by norm_num); unfold frac; split <;> omega

theorem abs_val (x : BitVec 32) : |val x| = (emant x : ℝ) * 2 ^ (e1 x - 1) / 2 ^ 149 := by
  have hs := exp_size_eq x
  unfold val units; split
  · push_cast; rw [abs_div, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ size x), abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 149), hs]; push_cast; ring
  · rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((size x : ℤ) : ℝ)), abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 149), hs]; push_cast; ring

theorem val_sign (x : BitVec 32) : val x = (if neg x then -1 else 1) * |val x| := by
  unfold val units; split
  · push_cast; rw [abs_div, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ size x), abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 149)]; ring
  · rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((size x : ℤ) : ℝ)), abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 149)]; ring

theorem norm_iter (n a d : ℕ) : (nstep^[n] (a, d)).1 = a * 2 ^ ((nstep^[n] (a, d)).2 - d) ∧ d ≤ (nstep^[n] (a, d)).2 ∧
    (nstep^[n] (a, d)).2 ≤ d + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2, h3⟩ := ih
    generalize nstep^[n] (a, d) = p at h1 h2 h3 ⊢
    obtain ⟨p1, p2⟩ := p
    simp only at h1 h2 h3
    unfold nstep; simp only; split
    · simp only; refine ⟨?_, by omega, by omega⟩
      rw [h1, show p2 + 1 - d = (p2 - d) + 1 by omega, pow_succ]; ring
    · exact ⟨h1, h2, by omega⟩

theorem normA_eq (A : ℕ) : (normA A).1 = A * 2 ^ (normA A).2 ∧ (normA A).2 ≤ 41 := by
  obtain ⟨h1, _, h3⟩ := norm_iter 41 A 0
  unfold normA; exact ⟨by simpa using h1, by simpa using h3⟩

/-- the reduction, with the whole numbers written out -/
theorem nat_parts (x : BitVec 32) :
    Fv x = emant x * Cl / 2 ^ (280 - e1 x) % 2 ^ 126 ∧
    kq x = emant x * Cl / 2 ^ (280 - e1 x) / 2 ^ 126 % 4 ∧
    (rb x = 0 ↔ Fv x < 2 ^ 125) := by
  have e128 : (2 : ℕ) ^ 128 = 2 ^ 126 * 4 := by norm_num
  have e126 : (2 : ℕ) ^ 126 = 2 ^ 125 * 2 := by norm_num
  set N := emant x * Cl / 2 ^ (280 - e1 x)
  have hF : Fv x = N % 2 ^ 126 := by
    unfold Fv Ub; exact Nat.mod_mod_of_dvd _ ⟨4, e128⟩
  refine ⟨hF, ?_, ?_⟩
  · unfold kq Ub; rw [e128, Nat.mod_mul_right_div_self]
  · have : rb x = Fv x / 2 ^ 125 := by
      rw [hF]; unfold rb Ub
      rw [show (2 : ℕ) ^ 128 = 2 ^ 125 * 8 by norm_num, Nat.mod_mul_right_div_self, e126, Nat.mod_mul_right_div_self,
        Nat.mod_mod_of_dvd _ (by norm_num : (2 : ℕ) ∣ 8)]
    rw [this, Nat.div_eq_zero_iff]; simp

theorem dOf_eq (p : ℕ × ℕ) : dOf p = p.2 := rfl
theorem mOf_eq (p : ℕ × ℕ) : mOf p = p.1 / 2 ^ 64 := rfl
theorem dB_eq (x : BitVec 32) : dB x = (normA (Al x)).2 := by rw [dB, dOf_eq]
theorem mB_eq (x : BitVec 32) : mB x = (normA (Al x)).1 / 2 ^ 64 := by rw [mB, mOf_eq]

/-- the arithmetic of the reduction, for one A between Al and Al + 2 -/
theorem core (Al d m j : ℕ) (A ρ : ℝ) (hA1 : (Al : ℝ) ≤ A) (hA2 : A ≤ Al + 2) (hρ : ρ = A * π / 2 ^ 127)
    (hm1 : m * 2 ^ 64 ≤ Al * 2 ^ d) (hm2 : Al * 2 ^ d < (m + 1) * 2 ^ 64) (hd : d ≤ 41) (hj : j ≤ 1) :
    ((m * Pl / 2 ^ (64 - j) : ℕ) : ℝ) ≤ ρ * 2 ^ (61 + j + d) ∧
      ρ * 2 ^ (61 + j + d) ≤ (((m + 2) * Pu / 2 ^ (64 - j) + 1 : ℕ) : ℝ) := by
  have hp := pi_pos
  have hpl := pl_le
  have hpu := pu_ge
  have key : ρ * 2 ^ (61 + j + d) = (A * 2 ^ d / 2 ^ 64) * (π * 2 ^ 62) / 2 ^ (64 - j) := by
    have h2 : (2 : ℝ) ^ (61 + j + d) * (2 ^ 64 * 2 ^ (64 - j)) = 2 ^ d * 2 ^ 62 * 2 ^ 127 := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have hx : (2 : ℝ) ^ (61 + j + d) = 2 ^ d * 2 ^ 62 * 2 ^ 127 / (2 ^ 64 * 2 ^ (64 - j)) := by
      rw [eq_div_iff (by positivity), h2]
    rw [hρ, hx]; ring
  have hm1' : (m : ℝ) * 2 ^ 64 ≤ Al * 2 ^ d := by exact_mod_cast hm1
  have hm2' : (Al : ℝ) * 2 ^ d < (m + 1) * 2 ^ 64 := by exact_mod_cast hm2
  have hA0 : (0 : ℝ) ≤ A := le_trans (by positivity) hA1
  have hd' : (2 : ℝ) ^ d ≤ 2 ^ 41 := pow_le_pow_right₀ (by norm_num) hd
  have h2d : (0 : ℝ) ≤ 2 ^ d := by positivity
  have lo : (m : ℝ) ≤ A * 2 ^ d / 2 ^ 64 := by
    rw [le_div_iff₀ (by positivity)]; exact le_trans hm1' (mul_le_mul_of_nonneg_right hA1 h2d)
  have hi : A * 2 ^ d / 2 ^ 64 ≤ (m : ℝ) + 2 := by
    rw [div_le_iff₀ (by positivity)]
    have a := mul_le_mul_of_nonneg_right hA2 h2d
    have e : ((Al : ℝ) + 2) * 2 ^ d = Al * 2 ^ d + 2 * 2 ^ d := by ring
    have e2 : ((m : ℝ) + 2) * 2 ^ 64 = (m + 1) * 2 ^ 64 + 2 ^ 64 := by ring
    have : (2 : ℝ) * 2 ^ d ≤ 2 ^ 64 := by
      have : (2 : ℝ) * 2 ^ 41 ≤ 2 ^ 64 := by norm_num
      linarith
    linarith
  have hP : (0 : ℝ) < 2 ^ (64 - j) := by positivity
  rw [key]
  constructor
  · obtain ⟨a, _⟩ := fl_bounds (m * Pl) (2 ^ (64 - j)) (by positivity)
    push_cast at a
    have : ((m * Pl / 2 ^ (64 - j) : ℕ) : ℝ) ≤ (m : ℝ) * Pl / 2 ^ (64 - j) := by rw [le_div_iff₀ hP]; exact a
    refine le_trans this ?_
    apply div_le_div_of_nonneg_right _ hP.le
    exact mul_le_mul lo hpl (by positivity) (by positivity)
  · obtain ⟨_, b⟩ := fl_bounds ((m + 2) * Pu) (2 ^ (64 - j)) (by positivity)
    push_cast at b ⊢
    have : ((m : ℝ) + 2) * Pu / 2 ^ (64 - j) ≤ ((((m + 2) * Pu / 2 ^ (64 - j) : ℕ) : ℝ)) + 1 := by
      rw [div_le_iff₀ hP]; push_cast; linarith
    refine le_trans ?_ this
    apply div_le_div_of_nonneg_right _ hP.le
    have hPu : π * 2 ^ 62 ≤ (Pu : ℝ) := by unfold Pu; push_cast; linarith
    exact mul_le_mul hi hPu (by positivity) (by positivity)

theorem small_iff (x : BitVec 32) : small x = true ↔ e1 x ≤ 125 := by unfold small; simp

/-- **the reduction** -/
theorem reduce (x : BitVec 32) (hf : Finite x) (hb : badR x = false) (he : ¬ (2 * er x < 128)) :
    ∃ K : ℕ, ∃ ρ : ℝ, K % 4 = qd x ∧ 0 ≤ ρ ∧ ρ < 1 ∧ (Rl x : ℝ) ≤ ρ * 2 ^ er x ∧ ρ * 2 ^ er x ≤ Ru x ∧
      |val x| = K * (π / 2) + (if ngr x then -ρ else ρ) ∧ (small x = false → 0 < ρ) ∧ (ρ = 0 → val x = 0) ∧
      er x ≤ 298 ∧ Ru x < 2 ^ 64 := by
  have hM := emant_lt x
  have hE : expo x < 255 := hf
  by_cases hs : small x = true
  · have h125 := (small_iff x).1 hs
    have hRl : Rl x = emant x * 2 ^ 40 := by unfold Rl; rw [if_pos hs]
    have hRu : Ru x = emant x * 2 ^ 40 := by unfold Ru; rw [if_pos hs]
    have hEr : er x = 190 - e1 x := by unfold er; rw [if_pos hs]
    have hq : qd x = 0 := by unfold qd; rw [if_pos hs]
    have hn : ngr x = false := by unfold ngr; rw [hs]; rfl
    have h1 : 1 ≤ e1 x := le_max_right _ _
    have key : |val x| * 2 ^ er x = (emant x : ℝ) * 2 ^ 40 := by
      rw [abs_val, hEr]
      have : (2 : ℝ) ^ (e1 x - 1) * 2 ^ (190 - e1 x) = 2 ^ 149 * 2 ^ 40 := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc (emant x : ℝ) * 2 ^ (e1 x - 1) / 2 ^ 149 * 2 ^ (190 - e1 x)
          = (emant x : ℝ) * (2 ^ (e1 x - 1) * 2 ^ (190 - e1 x)) / 2 ^ 149 := by ring
        _ = (emant x : ℝ) * (2 ^ 149 * 2 ^ 40) / 2 ^ 149 := by rw [this]
        _ = (emant x : ℝ) * 2 ^ 40 := by field_simp
    have hRu64 : Ru x < 2 ^ 64 := by rw [hRu]; calc emant x * 2 ^ 40 < 2 ^ 24 * 2 ^ 40 := by gcongr
                                                      _ = 2 ^ 64 := by norm_num
    have hEr64 : (2 : ℝ) ^ 64 ≤ 2 ^ er x := pow_le_pow_right₀ (by norm_num) (by omega)
    refine ⟨0, |val x|, by simp [hq], abs_nonneg _, ?_, ?_, ?_, ?_, (fun h => by rw [hs] at h; cases h), ?_, by omega, hRu64⟩
    · have : (emant x : ℝ) * 2 ^ 40 < 2 ^ 64 := by
        have hM' : (emant x : ℝ) < 2 ^ 24 := by exact_mod_cast hM
        calc (emant x : ℝ) * 2 ^ 40 < 2 ^ 24 * 2 ^ 40 := by gcongr
          _ = 2 ^ 64 := by norm_num
      by_contra hc; push_neg at hc
      have := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ 2 ^ er x by positivity)
      linarith
    · rw [key, hRl]; push_cast; norm_num
    · rw [key, hRu]; push_cast; norm_num
    · simp [hn]
    · intro h; exact abs_eq_zero.1 h
  · have hs' : small x = false := by simpa using hs
    have h126 : 126 ≤ e1 x := by have := (small_iff x).not.1 hs; omega
    have h254 : e1 x ≤ 254 := by unfold e1; omega
    obtain ⟨hF, hK, hR⟩ := nat_parts x
    set s := 280 - e1 x with hsdef
    set N := emant x * Cl / 2 ^ s with hNdef
    set V : ℝ := (emant x : ℝ) * (2 ^ 257 / π) / 2 ^ s with hV
    have hp := pi_pos
    have hy : |val x| = V * π / 2 ^ 127 := by
      rw [abs_val, hV]
      have : (2 : ℝ) ^ (e1 x - 1) * 2 ^ s = 2 ^ 130 * 2 ^ 149 := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have e : (emant x : ℝ) * (2 ^ 257 / π) / 2 ^ s * π / 2 ^ 127 = (emant x : ℝ) * 2 ^ 257 / (2 ^ s * 2 ^ 127) := by
        field_simp
      rw [e, div_eq_div_iff (by positivity) (by positivity)]
      calc (emant x : ℝ) * 2 ^ (e1 x - 1) * (2 ^ s * 2 ^ 127) = (emant x : ℝ) * (2 ^ (e1 x - 1) * 2 ^ s) * 2 ^ 127 := by ring
        _ = (emant x : ℝ) * (2 ^ 130 * 2 ^ 149) * 2 ^ 127 := by rw [this]
        _ = (emant x : ℝ) * 2 ^ 257 * 2 ^ 149 := by ring
    have hs26 : 26 ≤ s := by omega
    have hN1 : (N : ℝ) ≤ V := by
      obtain ⟨a, _⟩ := fl_bounds (emant x * Cl) (2 ^ s) (by positivity)
      push_cast at a
      rw [hV, le_div_iff₀ (by positivity)]
      calc (N : ℝ) * 2 ^ s ≤ (emant x : ℝ) * Cl := a
        _ ≤ (emant x : ℝ) * (2 ^ 257 / π) := mul_le_mul_of_nonneg_left cl_le (by positivity)
    have hN2 : V < (N : ℝ) + 2 := by
      obtain ⟨_, b⟩ := fl_bounds (emant x * Cl) (2 ^ s) (by positivity)
      push_cast at b
      have hMs : (emant x : ℝ) < 2 ^ s := by
        have : emant x < 2 ^ s := lt_of_lt_of_le hM (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact_mod_cast this
      rw [hV, div_lt_iff₀ (by positivity)]
      calc (emant x : ℝ) * (2 ^ 257 / π) ≤ (emant x : ℝ) * (Cl + 1) := mul_le_mul_of_nonneg_left cl_ge (by positivity)
        _ = (emant x : ℝ) * Cl + emant x := by ring
        _ < ((N : ℝ) + 1) * 2 ^ s + 2 ^ s := by linarith
        _ = ((N : ℝ) + 2) * 2 ^ s := by ring
    have hsplit : (N : ℝ) = 2 ^ 126 * ((N / 2 ^ 126 : ℕ) : ℝ) + (Fv x : ℝ) := by
      rw [hF]; have := Nat.div_add_mod N (2 ^ 126); exact_mod_cast this.symm
    have hFlt : Fv x < 2 ^ 126 := by rw [hF]; exact Nat.mod_lt _ (by positivity)
    have hbad : ¬ (rb x ≠ 0 ∧ 2 ^ 126 < Fv x + 2) ∧ Al x ≠ 0 ∧ Ru x < 2 ^ 64 := by
      unfold badR at hb; rw [hs'] at hb; simp at hb
      obtain ⟨⟨h1, h2⟩, h3⟩ := hb
      exact ⟨fun h => by have := h1 h.1; omega, h2, by omega⟩
    obtain ⟨hb1, hb2, hb3⟩ := hbad
    have hq : qd x = if rb x = 0 then kq x else (kq x + 1) % 4 := by unfold qd; rw [if_neg hs]
    have hng : ngr x = decide (rb x ≠ 0) := by unfold ngr; rw [hs', Bool.not_false, Bool.true_and]
    have hRl : Rl x = mB x * Pl / 2 ^ (64 - jB x) := by unfold Rl; rw [if_neg hs]
    have hRu : Ru x = (mB x + 2) * Pu / 2 ^ (64 - jB x) + 1 := by unfold Ru; rw [if_neg hs]
    have hEr : er x = 61 + jB x + dB x := by unfold er; rw [if_neg hs]
    have hj : jB x ≤ 1 := by unfold jB; split <;> omega
    obtain ⟨hn1, hn2⟩ := normA_eq (Al x)
    have hd : dB x ≤ 41 := by rw [dB_eq]; exact hn2
    have hm1 : mB x * 2 ^ 64 ≤ Al x * 2 ^ dB x := by
      rw [mB_eq, dB_eq, ← hn1]; exact Nat.div_mul_le_self _ _
    have hm2 : Al x * 2 ^ dB x < (mB x + 1) * 2 ^ 64 := by
      rw [mB_eq, dB_eq, ← hn1]; have := Nat.lt_div_mul_add (a := (normA (Al x)).1) (show 0 < 2 ^ 64 by positivity)
      rw [add_mul, one_mul]; exact this
    have hAl1 : 1 ≤ Al x := Nat.one_le_iff_ne_zero.2 hb2
    -- the true A, and ρ
    have main : ∃ K : ℕ, ∃ A : ℝ, K % 4 = qd x ∧ (Al x : ℝ) ≤ A ∧ A ≤ Al x + 2 ∧
        |val x| = K * (π / 2) + (if ngr x then -(A * π / 2 ^ 127) else A * π / 2 ^ 127) := by
      by_cases hr : rb x = 0
      · have hA : Al x = Fv x := by unfold Al; rw [if_pos hr]
        refine ⟨N / 2 ^ 126, Fv x + (V - N), ?_, ?_, ?_, ?_⟩
        · rw [hq, if_pos hr, hK]
        · rw [hA]; linarith
        · rw [hA]; linarith
        · rw [hng, hr]; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
          rw [hy]; field_simp; rw [hsplit]; ring
      · have hF2 : Fv x + 2 ≤ 2 ^ 126 := by
          by_contra hc; exact hb1 ⟨hr, by omega⟩
        have hA : (Al x : ℝ) = 2 ^ 126 - Fv x - 2 := by
          have h1 : Al x + Fv x + 2 = 2 ^ 126 := by unfold Al; rw [if_neg hr]; omega
          have : ((Al x + Fv x + 2 : ℕ) : ℝ) = ((2 ^ 126 : ℕ) : ℝ) := by rw [h1]
          push_cast at this; linarith
        refine ⟨N / 2 ^ 126 + 1, 2 ^ 126 - Fv x - (V - N), ?_, ?_, ?_, ?_⟩
        · rw [hq, if_neg hr, hK]; omega
        · rw [hA]; linarith
        · rw [hA]; linarith
        · rw [hng]; simp only [ne_eq, hr, not_false_eq_true, decide_true, if_true]
          rw [hy]; push_cast; field_simp; rw [hsplit]; ring
    obtain ⟨K, A, hK4, hA1, hA2, hval⟩ := main
    obtain ⟨c1, c2⟩ := core (Al x) (dB x) (mB x) (jB x) A (A * π / 2 ^ 127) hA1 hA2 rfl hm1 hm2 hd hj
    have hρ0 : 0 < A * π / 2 ^ 127 := by
      have : (1 : ℝ) ≤ Al x := by exact_mod_cast hAl1
      have hA0 : 0 < A := by linarith
      positivity
    have hR : (Rl x : ℝ) ≤ A * π / 2 ^ 127 * 2 ^ er x := by rw [hRl, hEr]; exact c1
    have hU : A * π / 2 ^ 127 * 2 ^ er x ≤ Ru x := by rw [hRu, hEr]; exact c2
    have hEr64 : (2 : ℝ) ^ 64 ≤ 2 ^ er x := pow_le_pow_right₀ (by norm_num) (by omega)
    refine ⟨K, A * π / 2 ^ 127, hK4, hρ0.le, ?_, hR, hU, hval, fun _ => hρ0, fun h => absurd h hρ0.ne', by omega, hb3⟩
    have : (Ru x : ℝ) < 2 ^ 64 := by exact_mod_cast hb3
    by_contra hc; push_neg at hc
    have := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ 2 ^ er x by positivity)
    linarith

end One.G.TR
