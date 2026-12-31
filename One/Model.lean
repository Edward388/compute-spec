import One.Bits

/-!
# The hypothesis on fp64 is not empty

`rnd`: rounding to fp64 as IEEE 754 describes it, to nearest, ties to even, subnormal numbers kept. `F64 rnd` is proved, then a whole chip `ieee : Fp rnd`
is built whose words are the 64 bits of the standard, with a separate and a fused multiply-add. So the theorems about the fast kernel speak about something.
Infinity and NaN: a result that is too large is an infinity with its sign; if an operand is not finite, the model gives a NaN also where IEEE gives an
infinity. The theorems do not see the difference: neither is finite. The sign of a zero is the one of the standard: `x + (-x)` is +0, `(-0) + (-0)` is -0,
a product has the sign of its factors, a result that is rounded to 0 keeps its sign (`zero_*`, `smallest_*` at the end).
-/

set_option maxRecDepth 8000
set_option exponentiation.threshold 2000

namespace One.Model

open KC.MeanFull KC.DotFull One.Bits

/-! ## To the nearest whole number, ties to even -/

noncomputable def rne (x : ℝ) : ℤ := if 2 * Int.fract x < 1 ∨ 2 * Int.fract x = 1 ∧ Even ⌊x⌋ then ⌊x⌋ else ⌊x⌋ + 1

theorem rne_int (n : ℤ) : rne n = n := by unfold rne; rw [Int.fract_intCast, Int.floor_intCast]; simp

theorem rne_pow (n : ℕ) : rne (2 ^ n : ℝ) = 2 ^ n := by have := rne_int (2 ^ n); push_cast at this; exact this

theorem rne_near (x : ℝ) : |(rne x : ℝ) - x| ≤ 1 / 2 := by
  have h := Int.floor_add_fract x
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  unfold rne
  split_ifs with c
  · rw [abs_le]; rcases c with c | c <;> constructor <;> linarith [c]
  · push Not at c
    have := c.1
    rw [abs_le]; push_cast; constructor <;> linarith

theorem rne_ge (x : ℝ) : ⌊x⌋ ≤ rne x := by unfold rne; split_ifs <;> omega
theorem rne_le (x : ℝ) : rne x ≤ ⌊x⌋ + 1 := by unfold rne; split_ifs <;> omega

theorem rne_mono : Monotone rne := by
  intro x y h
  rcases (Int.floor_mono h).lt_or_eq with f | f
  · exact (rne_le x).trans (le_trans (by omega) (rne_ge y))
  · have g : Int.fract x ≤ Int.fract y := by
      have a := Int.floor_add_fract x; have b := Int.floor_add_fract y
      rw [f] at a; linarith
    unfold rne
    rw [f]
    split_ifs with a b b
    · exact le_rfl
    · omega
    · exfalso; apply a
      rcases b with b | b
      · exact .inl (by linarith)
      · rcases (show 2 * Int.fract x ≤ 1 by linarith [b.1]).lt_or_eq with c | c
        · exact .inl c
        · exact .inr ⟨c, b.2⟩
    · exact le_rfl

/-! ## To fp64: numbers that are not negative -/

theorem two_lt {a b : ℤ} (h : two a < two b) : a < b := by
  by_contra q; exact absurd h (not_lt.2 (two_mono (not_lt.1 q)))
theorem two_div (a b : ℤ) : two a / two b = two (a - b) := by
  rw [div_eq_iff (two_pos b).ne', two_add]; congr 1; ring

/-- the exponent of the last place of `v` -/
noncomputable def ex (v : ℝ) : ℤ := max (Int.log 2 v - 52) (-1074)
noncomputable def rp (v : ℝ) : ℝ := rne (v / two (ex v)) * two (ex v)

theorem log_low {v : ℝ} (h : 0 < v) : two (Int.log 2 v) ≤ v := by
  have := Int.zpow_log_le_self (b := 2) (by norm_num) h
  unfold two; exact_mod_cast this
theorem log_high (v : ℝ) : v < two (Int.log 2 v + 1) := by
  have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) v
  unfold two; exact_mod_cast this

theorem ex_ge (v : ℝ) : -1074 ≤ ex v := le_max_right _ _

theorem ratio_lt (v : ℝ) : v / two (ex v) < 2 ^ 53 := by
  rw [div_lt_iff₀ (two_pos _)]
  refine (log_high v).trans_le ?_
  have : (2:ℝ) ^ 53 = two 53 := by exact_mod_cast (two_nat 53).symm
  rw [this, two_add]; exact two_mono (by have := le_max_left (Int.log 2 v - 52) (-1074); unfold ex; omega)

theorem ratio_ge {v : ℝ} (h : 0 < v) : ex v = -1074 ∨ (2:ℝ) ^ 52 ≤ v / two (ex v) := by
  by_cases c : Int.log 2 v - 52 ≤ -1074
  · exact .inl (max_eq_right c)
  · right
    have e : ex v = Int.log 2 v - 52 := max_eq_left (by omega)
    have : (2:ℝ) ^ 52 = two 52 := by exact_mod_cast (two_nat 52).symm
    rw [le_div_iff₀ (two_pos _), this, two_add, e]
    convert log_low h using 2; ring

theorem rp_zero : rp 0 = 0 := by
  unfold rp; rw [zero_div]
  have := rne_int 0
  rw [Int.cast_zero] at this; rw [this]; simp

theorem rp_form {v : ℝ} (h : 0 ≤ v) : ∃ m : ℕ, m ≤ 2 ^ 53 ∧ rp v = m * two (ex v) ∧ (0 < v → ex v = -1074 ∨ 2 ^ 52 ≤ m) := by
  have q0 : 0 ≤ v / two (ex v) := div_nonneg h (two_pos _).le
  have a : 0 ≤ rne (v / two (ex v)) := (Int.floor_nonneg.2 q0).trans (rne_ge _)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le a
  refine ⟨m, ?_, by unfold rp; rw [hm]; simp, ?_⟩
  · have := rne_mono (ratio_lt v).le
    rw [rne_pow, hm] at this; exact_mod_cast this
  · intro p
    rcases ratio_ge p with c | c
    · exact .inl c
    · right
      have := rne_mono c
      rw [rne_pow, hm] at this; exact_mod_cast this

theorem rp_nonneg {v : ℝ} (h : 0 ≤ v) : 0 ≤ rp v := by
  obtain ⟨m, _, e, _⟩ := rp_form h
  rw [e]; exact mul_nonneg (Nat.cast_nonneg _) (two_pos _).le

/-- a multiple of the last place is not changed -/
theorem rp_of_grid {v : ℝ} (k : ℤ) (h : v = k * two (ex v)) : rp v = v := by
  have : v / two (ex v) = k := by rw [div_eq_iff (two_pos _).ne']; exact h
  unfold rp; rw [this, rne_int]; exact h.symm

theorem up_grid {q e : ℤ} (h : e ≤ q) (k : ℤ) : ∃ j : ℤ, (k:ℝ) * two q = j * two e := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q - e by omega)
  refine ⟨k * 2 ^ n, ?_⟩
  rw [show q = (n:ℤ) + e by omega, ← two_add, two_nat]; push_cast; ring

theorem rp_exact {m : ℤ} {q : ℤ} (m0 : 0 ≤ m) (hm : m ≤ 2 ^ 53) (hq : -1074 ≤ q) : rp (m * two q) = m * two q := by
  rcases m0.lt_or_eq with p | p
  · have pr : (0:ℝ) < m := by exact_mod_cast p
    set v := (m:ℝ) * two q with hv
    have v0 : 0 < v := mul_pos pr (two_pos _)
    have t53 : (2:ℝ) ^ 53 = two 53 := by exact_mod_cast (two_nat 53).symm
    have mr : (m:ℝ) ≤ 2 ^ 53 := by exact_mod_cast hm
    have top : v ≤ two (53 + q) := by rw [← two_add, ← t53]; exact mul_le_mul_of_nonneg_right mr (two_pos _).le
    by_cases c : ex v ≤ q
    · obtain ⟨j, hj⟩ := up_grid c m
      exact rp_of_grid j hj
    · have e : ex v = Int.log 2 v - 52 := by
        unfold ex at c ⊢; exact max_eq_left (by omega)
      have l : Int.log 2 v ≤ 53 + q := by
        by_contra w
        have := two_mono (show 53 + q + 1 ≤ Int.log 2 v by omega)
        rw [← two_double] at this
        linarith [log_low v0, two_pos (53 + q)]
      have w : v = two (53 + q) := by
        refine le_antisymm top ?_
        have : 53 + q ≤ Int.log 2 v := by omega
        exact (two_mono this).trans (log_low v0)
      obtain ⟨j, hj⟩ := up_grid (show ex v ≤ 53 + q by omega) 1
      refine rp_of_grid j ?_
      rw [← hj, Int.cast_one, one_mul]; exact w
  · rw [← p]; simp [rp_zero]

theorem rp_mono {u v : ℝ} (h0 : 0 ≤ u) (h : u ≤ v) : rp u ≤ rp v := by
  rcases h0.lt_or_eq with p | p
  · have v0 : 0 < v := p.trans_le h
    have lm : ex u ≤ ex v := max_le_max (by have := Int.log_mono_right (b := 2) p h; omega) le_rfl
    rcases lm.lt_or_eq with l | l
    · obtain ⟨m, m1, me, _⟩ := rp_form h0
      obtain ⟨n, _, ne, n1⟩ := rp_form v0.le
      have n2 : 2 ^ 52 ≤ n := by rcases n1 v0 with c | c
                                 · have := ex_ge u; omega
                                 · exact c
      have t53 : (2:ℝ) ^ 53 = two 53 := by exact_mod_cast (two_nat 53).symm
      have t52 : (2:ℝ) ^ 52 = two 52 := by exact_mod_cast (two_nat 52).symm
      have a : (m:ℝ) ≤ two 53 := by rw [← t53]; exact_mod_cast m1
      have b : two 52 ≤ (n:ℝ) := by rw [← t52]; exact_mod_cast n2
      rw [me, ne]
      calc (m:ℝ) * two (ex u) ≤ two 53 * two (ex u) := mul_le_mul_of_nonneg_right a (two_pos _).le
        _ = two (53 + ex u) := two_add _ _
        _ ≤ two (52 + ex v) := two_mono (by omega)
        _ = two 52 * two (ex v) := (two_add _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right b (two_pos _).le
    · unfold rp; rw [l]
      have := rne_mono (div_le_div_of_nonneg_right h (two_pos (ex v)).le)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (two_pos _).le
  · rw [← p, rp_zero]; exact rp_nonneg (h0.trans h)

theorem rp_near {v : ℝ} (h : 0 ≤ v) : |rp v - v| ≤ max (two (-53) * v) (two (-1075)) := by
  have half : ∀ e, |rne (v / two e) * two e - v| ≤ two (e - 1) := by
    intro e
    have p := two_pos e
    have q : rne (v / two e) * two e - v = (rne (v / two e) - v / two e) * two e := by rw [sub_mul, div_mul_cancel₀ _ p.ne']
    rw [q, abs_mul, abs_of_pos p]
    have k : two e = 2 * two (e - 1) := by rw [two_double]; congr 1; ring
    have := mul_le_mul_of_nonneg_right (rne_near (v / two e)) p.le
    linarith
  rcases h.lt_or_eq with p | p
  · refine (half (ex v)).trans ?_
    by_cases c : Int.log 2 v - 52 ≤ -1074
    · rw [show ex v = -1074 from max_eq_right c]; exact le_max_of_le_right (two_mono (by norm_num))
    · rw [show ex v = Int.log 2 v - 52 from max_eq_left (by omega)]
      refine le_max_of_le_left ?_
      calc two (Int.log 2 v - 52 - 1) = two (-53) * two (Int.log 2 v) := by rw [two_add]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (log_low p) (two_pos _).le
  · rw [← p, rp_zero]; simp [(two_pos (-1075)).le]

/-! ## With the sign -/

/-- **Rounding to fp64**, to nearest, ties to even; the exponent has no upper end here -/
noncomputable def rnd (v : ℝ) : ℝ := if v < 0 then -rp (-v) else rp v

theorem rnd_neg (v : ℝ) : rnd (-v) = -rnd v := by
  unfold rnd
  rcases lt_trichotomy v 0 with h | h | h
  · rw [if_neg (by linarith), if_pos h, neg_neg]
  · subst h; simp [rp_zero]
  · rw [if_pos (by linarith), if_neg (by linarith), neg_neg]

theorem rnd_of {v : ℝ} (h : 0 ≤ v) : rnd v = rp v := if_neg (not_lt.2 h)

/-- a statement about `rnd` that does not change with the sign has to be proved for numbers that are not negative -/
theorem by_sign {P : ℝ → Prop} (hn : ∀ v, P v → P (-v)) (h : ∀ v, 0 ≤ v → P v) (v : ℝ) : P v := by
  rcases le_total 0 v with p | p
  · exact h v p
  · have := hn _ (h (-v) (by linarith)); rwa [neg_neg] at this

theorem rnd_mono : Monotone rnd := by
  intro u v h
  unfold rnd
  split_ifs with a b b
  · linarith [rp_mono (show 0 ≤ -v by linarith) (show -v ≤ -u by linarith)]
  · linarith [rp_nonneg (show 0 ≤ -u by linarith), rp_nonneg (not_lt.1 b)]
  · linarith
  · exact rp_mono (not_lt.1 a) h

theorem rnd_idem (v : ℝ) : rnd (rnd v) = rnd v := by
  refine by_sign (P := fun v => rnd (rnd v) = rnd v) (fun v h => ?_) (fun v h => ?_) v
  · show rnd (rnd (-v)) = rnd (-v)
    rw [rnd_neg, rnd_neg, h]
  · show rnd (rnd v) = rnd v
    rw [rnd_of h, rnd_of (rp_nonneg h)]
    obtain ⟨m, m1, e, _⟩ := rp_form h
    rw [e]; exact_mod_cast rp_exact (m := (m:ℤ)) (by omega) (by exact_mod_cast m1) (ex_ge v)

theorem rnd_exact {m q : ℤ} (hm : |m| ≤ 2 ^ 53) (hq : -1074 ≤ q) : rnd (m * two q) = m * two q := by
  have b := abs_le.1 hm
  rcases le_total 0 m with p | p
  · rw [rnd_of (mul_nonneg (by exact_mod_cast p) (two_pos _).le)]; exact rp_exact p b.2 hq
  · have k : (m:ℝ) * two q = -(((-m : ℤ) : ℝ) * two q) := by push_cast; ring
    have n : 0 ≤ ((-m : ℤ) : ℝ) * two q := mul_nonneg (by exact_mod_cast (show 0 ≤ -m by omega)) (two_pos _).le
    rw [k, rnd_neg, rnd_of n, rp_exact (by omega) (by omega) hq]

/-- **The rules for rounding hold for IEEE rounding.** -/
theorem rnd_F64 : F64 rnd where
  near v _ := by
    refine by_sign (P := fun v => |rnd v - v| ≤ max (two (-53) * |v|) (two (-1075))) (fun v h => ?_) (fun v h => ?_) v
    · show |rnd (-v) - -v| ≤ _
      rw [rnd_neg, abs_neg, show -rnd v - -v = -(rnd v - v) by ring, abs_neg]; exact h
    · show |rnd v - v| ≤ _
      rw [rnd_of h, abs_of_nonneg h]; exact rp_near h
  exact m q hm h1 _ := rnd_exact hm h1
  grid v q hq _ := by
    refine by_sign (P := fun v => (∃ k : ℤ, v = k * two q) → ∃ k : ℤ, rnd v = k * two q) (fun v h => ?_) (fun v h => ?_) v
    · rintro ⟨k, hk⟩
      obtain ⟨j, hj⟩ := h ⟨-k, by push_cast; linarith⟩
      exact ⟨-j, by rw [rnd_neg, hj]; push_cast; ring⟩
    · rintro ⟨k, hk⟩
      rw [rnd_of h]
      by_cases c : ex v ≤ q
      · obtain ⟨j, hj⟩ := up_grid c k
        exact ⟨k, by rw [rp_of_grid j (hk.trans hj)]; exact hk⟩
      · obtain ⟨j, hj⟩ := up_grid (show q ≤ ex v by omega) (rne (v / two (ex v)))
        exact ⟨j, hj⟩
  mono := rnd_mono
  idem := rnd_idem

/-! ## The 64 bits -/

/-- every number that `rnd` can give, below 2^1024, has its 64 bits -/
theorem code_pos {v : ℝ} (h : 0 ≤ v) (hr : rp v = v) (top : v < two 1024) : ∃ u < 2 ^ 63, dfin u ∧ dval u = v := by
  rcases h.lt_or_eq with p | p
  swap
  · exact ⟨0, by norm_num, by unfold dfin; norm_num, by rw [← p]; exact dval_zero⟩
  obtain ⟨m, m1, e, c⟩ := rp_form h
  have c := c p
  rw [hr] at e
  have g := ex_ge v
  obtain ⟨E, hE⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ex v + 1074 by omega)
  have ee : ex v = (E:ℤ) - 1074 := by omega
  have small : ∀ k : ℕ, 2 ^ k ≤ m → (k:ℤ) + ex v < 1024 := by
    intro k hk
    refine two_lt (lt_of_le_of_lt ?_ top)
    refine le_of_le_of_eq ?_ e.symm
    rw [← two_add, two_nat]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (two_pos _).le
  have fin : ∀ D M : ℕ, dexp (E * 2 ^ 52 + m) = D → dman (E * 2 ^ 52 + m) = M → E * 2 ^ 52 + m < 2 ^ 63 → (M:ℝ) * two ((D:ℤ) - 1075) = v →
      dval (E * 2 ^ 52 + m) = v := by
    intro D M h1 h2 h3 h4
    have : dneg (E * 2 ^ 52 + m) = false := by unfold dneg; exact decide_eq_false (by omega)
    unfold dval dsize
    rw [this, h1, h2]
    simp only [Bool.false_eq_true, if_false]
    rw [size_scale]; exact h4
  refine ⟨E * 2 ^ 52 + m, ?_, ?_, ?_⟩
  · rcases c with c | c
    · have : E = 0 := by omega
      subst this; omega
    · have := small 52 c; push_cast at this; omega
  · unfold dfin
    rcases Nat.lt_or_ge m (2 ^ 52) with l | l
    · have : E = 0 := by rcases c with c | c <;> omega
      subst this; omega
    · have a := small 52 l
      push_cast at a
      rcases m1.lt_or_eq with s | s
      · omega
      · have b := small 53 (by omega)
        push_cast at b
        omega
  · rcases Nat.lt_or_ge m (2 ^ 52) with l | l
    · have : E = 0 := by rcases c with c | c <;> omega
      subst this
      refine fin 1 m ?_ ?_ (by omega) ?_
      · unfold dexp; omega
      · unfold dman; rw [if_pos (by omega)]; omega
      · rw [e, ee]; norm_num
    · have a := small 52 l
      push_cast at a
      rcases m1.lt_or_eq with s | s
      · refine fin (E + 1) m ?_ ?_ (by omega) ?_
        · unfold dexp; omega
        · unfold dman; rw [if_neg (by omega)]; omega
        · rw [e, ee]; congr 2; push_cast; ring
      · have b := small 53 (by omega)
        push_cast at b
        refine fin (E + 2) (2 ^ 52) ?_ ?_ (by omega) ?_
        · unfold dexp; omega
        · unfold dman; rw [if_neg (by omega)]; omega
        · rw [e, ee, s, show ((E + 2 : ℕ) : ℤ) - 1075 = ((E:ℤ) - 1074) + 1 by push_cast; ring, ← two_double]; push_cast; ring

theorem code {v : ℝ} (hr : rnd v = v) (top : |v| < two 1024) : ∃ u < 2 ^ 64, dfin u ∧ dval u = v := by
  rcases le_or_gt 0 v with h | h
  · rw [abs_of_nonneg h] at top
    obtain ⟨u, a, b, c⟩ := code_pos h (by rwa [rnd_of h] at hr) top
    exact ⟨u, by omega, b, c⟩
  · rw [abs_of_neg h] at top
    have : rp (-v) = -v := by unfold rnd at hr; rw [if_pos h] at hr; linarith
    obtain ⟨u, a, b, c⟩ := code_pos (by linarith) this top
    refine ⟨u + 2 ^ 63, by omega, by unfold dfin at b ⊢; omega, ?_⟩
    have e1 : dexp (u + 2 ^ 63) = dexp u := by unfold dexp; congr 1; omega
    have e2 : dman (u + 2 ^ 63) = dman u := by
      unfold dman
      rw [show (u + 2 ^ 63) / 2 ^ 52 % 2 ^ 11 = u / 2 ^ 52 % 2 ^ 11 by omega, show (u + 2 ^ 63) % 2 ^ 52 = u % 2 ^ 52 by omega]
    have e3 : dneg (u + 2 ^ 63) = true := by unfold dneg; exact decide_eq_true (by omega)
    have e4 : dneg u = false := by unfold dneg; exact decide_eq_false (by omega)
    unfold dval dsize at c ⊢
    rw [e4] at c; rw [e1, e2, e3]
    simp only [Bool.false_eq_true, if_false, if_true] at c ⊢
    linarith

open Classical in
/-- the bits of a rounded number; too large: an infinity with its sign -/
noncomputable def enc (v : ℝ) : ℕ :=
  if h : rnd v = v ∧ |v| < two 1024 then (code h.1 h.2).choose else 2047 * 2 ^ 52 + if v < 0 then 2 ^ 63 else 0

def nan : ℕ := 2047 * 2 ^ 52 + 2 ^ 51

theorem enc_lt (v : ℝ) : enc v < 2 ^ 64 := by
  unfold enc; split_ifs with h
  · exact (code h.1 h.2).choose_spec.1
  · omega
  · omega
theorem enc_fin {v : ℝ} (h : rnd v = v) (t : |v| < two 1024) : dfin (enc v) ∧ dval (enc v) = v := by
  unfold enc; rw [dif_pos ⟨h, t⟩]; exact (code h t).choose_spec.2
theorem enc_ok {v : ℝ} (f : dfin (enc v)) : dval (enc v) = v := by
  by_cases h : rnd v = v ∧ |v| < two 1024
  · exact (enc_fin h.1 h.2).2
  · exfalso; unfold enc at f; rw [dif_neg h] at f; unfold dfin at f; split_ifs at f <;> omega
theorem nan_not : ¬ dfin nan := by unfold dfin nan; omega
theorem nan_lt : nan < 2 ^ 64 := by unfold nan; omega

theorem dval_neg_zero : dval (2 ^ 63) = 0 := by
  have : dman (2 ^ 63) = 0 := by decide +kernel
  unfold dval dsize; rw [this]; simp

open Classical in
/-- The exact result `v`, rounded once, as bits. `z`: the sign that the standard gives when `v` is exactly 0. -/
noncomputable def out (z : Bool) (v : ℝ) : ℕ := if rnd v = 0 then (if v < 0 ∨ v = 0 ∧ z then 2 ^ 63 else 0) else enc (rnd v)

theorem out_lt (z : Bool) (v : ℝ) : out z v < 2 ^ 64 := by unfold out; split_ifs; exacts [by norm_num, by norm_num, enc_lt _]
theorem out_ok {z : Bool} {v : ℝ} (f : dfin (out z v)) : dval (out z v) = rnd v := by
  unfold out at f ⊢
  split_ifs at f ⊢ with h
  · rw [h]; exact dval_neg_zero
  · rw [h]; exact dval_zero
  · exact enc_ok f
theorem out_fin (z : Bool) {v : ℝ} (t : |rnd v| < two 1024) : dfin (out z v) ∧ dval (out z v) = rnd v := by
  have : dfin (out z v) := by
    unfold out; split_ifs
    · unfold dfin; norm_num
    · unfold dfin; norm_num
    · exact (enc_fin (rnd_idem _) t).1
  exact ⟨this, out_ok this⟩

open Classical in
/-- **A chip that keeps the rules**: separate and fused operations, each the exact result rounded once. -/
noncomputable def ieee : Fp rnd where
  round := rnd_F64
  add a b := if dfin a ∧ dfin b then out (dneg a && dneg b) (dval a + dval b) else nan
  sub a b := if dfin a ∧ dfin b then out (dneg a && !dneg b) (dval a - dval b) else nan
  mul a b := if dfin a ∧ dfin b then out (dneg a != dneg b) (dval a * dval b) else nan
  abs a := if dfin a then a % 2 ^ 63 else nan
  up a := if Finite a then (if val a = 0 then (if neg a then 2 ^ 63 else 0) else enc (val a)) else nan
  cvt k := enc k
  fma a b s := if dfin a ∧ dfin b ∧ dfin s then out ((dneg a != dneg b) && dneg s) (dval a * dval b + dval s) else nan
  fnma a b s := if dfin a ∧ dfin b ∧ dfin s then out (dneg s && !(dneg a != dneg b)) (dval s - dval a * dval b) else nan
  add_ok a b f := by split_ifs at f ⊢ with h
                     · exact ⟨h.1, h.2, out_ok f⟩
                     · exact absurd f nan_not
  sub_ok a b f := by split_ifs at f ⊢ with h
                     · exact ⟨h.1, h.2, out_ok f⟩
                     · exact absurd f nan_not
  mul_ok a b f := by split_ifs at f ⊢ with h
                     · exact ⟨h.1, h.2, out_ok f⟩
                     · exact absurd f nan_not
  abs_ok a f := by
    split_ifs at f ⊢ with h
    · refine ⟨h, ?_⟩
      have e1 : dexp (a % 2 ^ 63) = dexp a := by unfold dexp; congr 1; omega
      have e2 : dman (a % 2 ^ 63) = dman a := by
        unfold dman
        rw [show a % 2 ^ 63 / 2 ^ 52 % 2 ^ 11 = a / 2 ^ 52 % 2 ^ 11 by omega, show a % 2 ^ 63 % 2 ^ 52 = a % 2 ^ 52 by omega]
      have e3 : dneg (a % 2 ^ 63) = false := by unfold dneg; exact decide_eq_false (by omega)
      have s : 0 ≤ dsize a := by unfold dsize; positivity
      have t := (two_pos (-133)).le
      have z : dsize (a % 2 ^ 63) = dsize a := by unfold dsize; rw [e1, e2]
      unfold dval
      rw [e3, z]
      simp only [Bool.false_eq_true, if_false]
      split_ifs
      · rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg s t)]
      · rw [abs_of_nonneg (mul_nonneg s t)]
    · exact absurd f nan_not
  up_ok a f := by
    split_ifs at f ⊢ with h1 h2 h3
    · exact ⟨h1, by rw [h2]; exact dval_neg_zero⟩
    · exact ⟨h1, by rw [h2]; exact dval_zero⟩
    · exact ⟨h1, enc_ok f⟩
    · exact absurd f nan_not
  cvt_ok k hk := by
    have h : rnd (k:ℝ) = k := by
      have := rnd_exact (m := (k:ℤ)) (q := 0) (by rw [abs_of_nonneg (by omega)]; exact_mod_cast hk) (by norm_num)
      have z : two 0 = 1 := by unfold two; norm_num
      rw [z, mul_one] at this; exact_mod_cast this
    refine (enc_fin h ?_).2
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    calc (k:ℝ) ≤ 2 ^ 53 := by exact_mod_cast hk
      _ = two 53 := by exact_mod_cast (two_nat 53).symm
      _ < two 54 := by have := two_double 53; have := two_pos 53; norm_num at *; linarith
      _ ≤ two 1024 := two_mono (by norm_num)
  fma_ok a b s f := by split_ifs at f ⊢ with h
                       · exact ⟨h.1, h.2.1, h.2.2, out_ok f⟩
                       · exact absurd f nan_not
  fnma_ok a b s f := by split_ifs at f ⊢ with h
                        · exact ⟨h.1, h.2.1, h.2.2, out_ok f⟩
                        · exact absurd f nan_not
  add_lt a b := by split_ifs; exacts [out_lt _ _, nan_lt]
  sub_lt a b := by split_ifs; exacts [out_lt _ _, nan_lt]
  fma_lt a b s := by split_ifs; exacts [out_lt _ _, nan_lt]
  fnma_lt a b s := by split_ifs; exacts [out_lt _ _, nan_lt]

open Classical in
/-- The model does not hide behind its hypotheses: finite bf16 numbers are taken over as finite numbers, and a sum below 2^1024 is finite. -/
theorem ieee_up {a : BitVec 16} (h : Finite a) : dfin (ieee.up a) ∧ dval (ieee.up a) = val a := by
  by_cases z : val a = 0
  · have e : ieee.up a = if neg a then 2 ^ 63 else 0 := by show (if _ then _ else _) = _; rw [if_pos h, if_pos z]
    rw [e, z]; split_ifs
    · exact ⟨by unfold dfin; norm_num, dval_neg_zero⟩
    · exact ⟨by unfold dfin; norm_num, dval_zero⟩
  have e : ieee.up a = enc (val a) := by show (if _ then _ else _) = _; rw [if_pos h, if_neg z]
  have k := prod_form h (show Finite 0x3f80#16 by unfold Finite; decide)
  rw [e]
  have one : val 0x3f80#16 = 1 := by
    have a : ((units 0x3f80#16 : ℤ) : ℝ) = two 133 := by
      have : units 0x3f80#16 = 2 ^ 133 := by decide +kernel
      have q := two_nat 133
      rw [this]; push_cast at q; rw [q]; norm_num
    unfold val
    rw [a, two_add]; unfold two; norm_num
  rw [one, mul_one] at k
  obtain ⟨m, q, hm, h1, _, ev⟩ := k
  have p := prod_le h (show Finite 0x3f80#16 by unfold Finite; decide)
  rw [one, mul_one] at p
  refine enc_fin (by rw [ev]; exact rnd_exact (hm.le.trans (by norm_num)) (by omega)) (p.trans_lt ?_)
  calc two 256 < two 257 := by have := two_double 256; have := two_pos 256; norm_num at *; linarith
    _ ≤ two 1024 := two_mono (by norm_num)

theorem ieee_add {a b : ℕ} (ha : dfin a) (hb : dfin b) (h : |rnd (dval a + dval b)| < two 1024) :
    dfin (ieee.add a b) ∧ dval (ieee.add a b) = rnd (dval a + dval b) := by
  have e : ieee.add a b = out _ (dval a + dval b) := if_pos ⟨ha, hb⟩
  rw [e]; exact out_fin _ h

/-! ## Around zero -/

theorem rnd_zero : rnd 0 = 0 := by rw [rnd_of le_rfl, rp_zero]

/-- Two numbers that cancel give +0, unless both are -0. -/
theorem zero_cancel {a b : ℕ} (ha : dfin a) (hb : dfin b) (h : dval a + dval b = 0) (s : ¬ (dneg a = true ∧ dneg b = true)) : ieee.add a b = 0 := by
  have e : ieee.add a b = out (dneg a && dneg b) (dval a + dval b) := if_pos ⟨ha, hb⟩
  rw [e, h]; unfold out
  rw [if_pos rnd_zero, if_neg]
  rintro (q | ⟨_, q⟩)
  · exact lt_irrefl _ q
  · exact s (by simpa using q)

/-- (-0) + (-0) = -0, (+0) + (-0) = +0 -/
theorem zero_signs : ieee.add (2 ^ 63) (2 ^ 63) = 2 ^ 63 ∧ ieee.add 0 (2 ^ 63) = 0 ∧ ieee.add 0 0 = 0 := by
  have f1 : dfin (2 ^ 63) := by unfold dfin; norm_num
  have f0 : dfin 0 := by unfold dfin; norm_num
  have n1 : dneg (2 ^ 63) = true := by decide +kernel
  have n0 : dneg 0 = false := by decide +kernel
  refine ⟨?_, zero_cancel f0 f1 (by rw [dval_zero, dval_neg_zero, add_zero]) (by simp [n0]), zero_cancel f0 f0 (by rw [dval_zero, add_zero]) (by simp [n0])⟩
  have e : ieee.add (2 ^ 63) (2 ^ 63) = out (dneg (2 ^ 63) && dneg (2 ^ 63)) (dval (2 ^ 63) + dval (2 ^ 63)) := if_pos ⟨f1, f1⟩
  rw [e, dval_neg_zero, n1, add_zero]; unfold out
  rw [if_pos rnd_zero, if_pos (.inr ⟨rfl, rfl⟩)]

/-- The smallest numbers are not flushed: every whole multiple of 2^-1074 up to 2^53 of them is kept as it is. -/
theorem smallest_kept (m : ℤ) (h : |m| ≤ 2 ^ 53) : rnd (m * two (-1074)) = m * two (-1074) := rnd_exact h le_rfl

theorem ex_small {v : ℝ} (h0 : 0 < v) (h : v < two (-1021)) : ex v = -1074 := by
  have := two_lt ((log_low h0).trans_lt h)
  exact max_eq_right (by omega)

/-- Exactly half of the smallest number is rounded to 0 (even), three halves to two. -/
theorem smallest_ties : rnd (two (-1075)) = 0 ∧ rnd (3 * two (-1075)) = 2 * two (-1074) := by
  have p := two_pos (-1075)
  have k : two (-1074) = 2 * two (-1075) := by rw [two_double]; norm_num
  have b : 4 * two (-1075) ≤ two (-1021) := by
    have : 4 * two (-1075) = two (-1073) := by
      rw [show (-1073:ℤ) = -1075 + 1 + 1 by norm_num, ← two_double, ← two_double]; ring
    rw [this]; exact two_mono (by norm_num)
  constructor
  · rw [rnd_of p.le]; unfold rp
    rw [ex_small p (by linarith), show two (-1075) / two (-1074) = 1 / 2 by rw [k]; field_simp]
    have : rne (1 / 2) = 0 := by
      have f : ⌊(1 / 2 : ℝ)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
      unfold rne; rw [f, if_pos]; right
      refine ⟨?_, by decide⟩
      rw [Int.fract, f]; norm_num
    rw [this]; simp
  · rw [rnd_of (by linarith)]; unfold rp
    rw [ex_small (by linarith) (by linarith), show 3 * two (-1075) / two (-1074) = 3 / 2 by rw [k]; field_simp]
    have : rne (3 / 2) = 2 := by
      have f : ⌊(3 / 2 : ℝ)⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
      unfold rne; rw [f, if_neg]
      · norm_num
      · rw [Int.fract, f]; push Not
        exact ⟨by norm_num, fun _ => by decide⟩
    rw [this]; norm_num

end One.Model

#print axioms One.Model.rnd_F64
#print axioms One.Model.ieee
#print axioms One.Model.zero_cancel
#print axioms One.Model.zero_signs
#print axioms One.Model.smallest_ties
