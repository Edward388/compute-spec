import One.G.Spec32

/-! # The rounded number exists and is the only one -/

set_option maxRecDepth 200000
set_option exponentiation.threshold 1000
set_option linter.all false

namespace One.F32

/-- The size with the bits `m` (sign removed), in units of 2^-149; also for m = 2139095040, one step above the largest number. -/
def mval (m : ℕ) : ℕ := if m / 8388608 = 0 then m else (8388608 + m % 8388608) * 2 ^ (m / 8388608 - 1)

theorem mval_split {k q : ℕ} (hq : q ≤ 16777216) (h : k = 0 ∨ 8388608 ≤ q) : mval (k * 8388608 + q) = q * 2 ^ k := by
  unfold mval
  rcases Nat.lt_or_ge q 8388608 with h1 | h1
  · have : k = 0 := by omega
    subst this; simp [Nat.div_eq_of_lt h1]
  · rcases Nat.lt_or_ge q 16777216 with h2 | h2
    · have e1 : (k * 8388608 + q) / 8388608 = k + 1 := by omega
      have e2 : (k * 8388608 + q) % 8388608 = q - 8388608 := by omega
      rw [e1, e2, if_neg (show ¬ k + 1 = 0 by omega), show 8388608 + (q - 8388608) = q by omega, show k + 1 - 1 = k by omega]
    · have : q = 16777216 := by omega
      subst this
      have e1 : (k * 8388608 + 16777216) / 8388608 = k + 2 := by omega
      have e2 : (k * 8388608 + 16777216) % 8388608 = 0 := by omega
      rw [e1, e2, if_neg (show ¬ k + 2 = 0 by omega), show k + 2 - 1 = k + 1 by omega, pow_succ]; ring

theorem mval_step (m : ℕ) : mval m < mval (m + 1) := by
  rcases Nat.lt_or_ge m 8388608 with h | h
  · have a := mval_split (k := 0) (q := m) (by omega) (by simp)
    have b := mval_split (k := 0) (q := m + 1) (by omega) (by simp)
    simp at a b; omega
  · have a := mval_split (k := m / 8388608 - 1) (q := 8388608 + m % 8388608) (by omega) (by omega)
    have b := mval_split (k := m / 8388608 - 1) (q := 8388608 + m % 8388608 + 1) (by omega) (by omega)
    rw [show (m / 8388608 - 1) * 8388608 + (8388608 + m % 8388608) = m by omega] at a
    rw [show (m / 8388608 - 1) * 8388608 + (8388608 + m % 8388608 + 1) = m + 1 by omega] at b
    rw [a, b]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

theorem mval_mono : StrictMono mval := strictMono_nat_of_lt_succ mval_step

/-- the stored bits from sign and size -/
def pack (s : Bool) (m : ℕ) : BitVec 32 := BitVec.ofNat 32 (m + if s then 2 ^ 31 else 0)

theorem toNat_pack (s : Bool) {m : ℕ} (h : m < 2 ^ 31) : (pack s m).toNat = m + if s then 2 ^ 31 else 0 := by
  unfold pack; rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; split <;> omega

def mag (a : BitVec 32) : ℕ := a.toNat % 2 ^ 31

theorem mag_lt (a : BitVec 32) : mag a < 2 ^ 31 := Nat.mod_lt _ (by norm_num)

theorem pack_mag (a : BitVec 32) : pack (neg a) (mag a) = a := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_pack _ (mag_lt a)]
  have := a.isLt; unfold neg mag
  by_cases h : 2 ^ 31 ≤ a.toNat
  · rw [decide_eq_true h]; simp only [if_true]; omega
  · rw [decide_eq_false h]; simp only [Bool.false_eq_true, if_false]; omega

theorem size_mag (a : BitVec 32) : size a = mval (mag a) := by
  unfold size mval expo frac mag
  have := a.isLt
  have e1 : a.toNat % 2 ^ 31 / 8388608 = a.toNat / 2 ^ 23 % 2 ^ 8 := by omega
  have e2 : a.toNat % 2 ^ 31 % 8388608 = a.toNat % 2 ^ 23 := by omega
  rw [e1, e2]
  split
  · omega
  · norm_num

theorem finite_mag (a : BitVec 32) : Finite a ↔ mag a < 2139095040 := by
  unfold Finite expo mag; have := a.isLt; omega

theorem inf_mag (a : BitVec 32) : isInf a ↔ mag a = 2139095040 := by
  unfold isInf expo frac mag; have := a.isLt; omega

theorem mag_pack (s : Bool) {m : ℕ} (h : m < 2 ^ 31) : mag (pack s m) = m := by
  unfold mag; rw [toNat_pack s h]; split <;> omega

theorem neg_pack (s : Bool) {m : ℕ} (h : m < 2 ^ 31) : neg (pack s m) = s := by
  unfold neg; rw [toNat_pack s h]; cases s <;> simp <;> omega

theorem units_abs (a : BitVec 32) : |units a| = mval (mag a) := by
  unfold units; rw [size_mag]; split <;> simp

theorem near_int {B0 B1 n J M : ℤ} (h0 : B0 ≤ n) (h1 : n < B1) (hJ : J ≤ B0 ∨ B1 ≤ J)
    (hm : M = B0 ∧ 2 * n ≤ B0 + B1 ∨ M = B1 ∧ B0 + B1 ≤ 2 * n) :
    |M - n| ≤ |J - n| ∧ (|M - n| = |J - n| → J = M ∨ 2 * n = B0 + B1) := by
  rcases abs_cases (M - n) with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases (J - n) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
    rw [e1, e2] <;> constructor <;> omega

/-- `m` is the right one of the two neighbours `b`, `b + 1` around `n` -/
def Picks (n b m : ℕ) : Prop :=
  m = b ∧ (2 * n < (mval b + mval (b + 1)) * 2 ^ 149 ∨ 2 * n = (mval b + mval (b + 1)) * 2 ^ 149 ∧ b % 2 = 0) ∨
  m = b + 1 ∧ ((mval b + mval (b + 1)) * 2 ^ 149 < 2 * n ∨ 2 * n = (mval b + mval (b + 1)) * 2 ^ 149 ∧ b % 2 = 1)

theorem near_of_bracket {n b m : ℕ} (h0 : mval b * 2 ^ 149 ≤ n) (h1 : n < mval (b + 1) * 2 ^ 149) (hm : Picks n b m) (j : ℕ) :
    |(mval m : ℤ) * 2 ^ 149 - n| ≤ |(mval j : ℤ) * 2 ^ 149 - n| ∧
      (mval j ≠ mval m → |(mval m : ℤ) * 2 ^ 149 - n| = |(mval j : ℤ) * 2 ^ 149 - n| → m % 2 = 0) := by
  have hj : (mval j : ℤ) * 2 ^ 149 ≤ mval b * 2 ^ 149 ∨ (mval (b + 1) : ℤ) * 2 ^ 149 ≤ mval j * 2 ^ 149 := by
    rcases Nat.lt_or_ge b j with h | h
    · right; exact_mod_cast Nat.mul_le_mul_right _ (mval_mono.monotone h)
    · left; exact_mod_cast Nat.mul_le_mul_right _ (mval_mono.monotone h)
  have key := near_int (n := (n : ℤ)) (M := (mval m : ℤ) * 2 ^ 149) (by exact_mod_cast h0) (by exact_mod_cast h1) hj (by
    rcases hm with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · left; refine ⟨rfl, ?_⟩; rw [← add_mul]
      have h5 : 2 * n ≤ (mval m + mval (m + 1)) * 2 ^ 149 := by rcases h with h | h; exacts [h.le, h.1.le]
      exact_mod_cast h5
    · right; refine ⟨rfl, ?_⟩; rw [← add_mul]
      have h5 : (mval b + mval (b + 1)) * 2 ^ 149 ≤ 2 * n := by rcases h with h | h; exacts [h.le, h.1.ge]
      exact_mod_cast h5)
  refine ⟨key.1, fun hne he => ?_⟩
  rcases key.2 he with h | h
  · exact absurd (by have := mul_right_cancel₀ (by positivity : (2:ℤ) ^ 149 ≠ 0) h; exact_mod_cast this) hne
  · rw [← add_mul] at h
    have h' : 2 * n = (mval b + mval (b + 1)) * 2 ^ 149 := by exact_mod_cast h
    rcases hm with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega

theorem units_sign (a : BitVec 32) : units a = if neg a then -(mval (mag a) : ℤ) else mval (mag a) := by
  unfold units; rw [size_mag]

theorem dist_int {M z : ℤ} {s g : Bool} (hM : 0 ≤ M) (hz : s = decide (z < 0)) :
    |M - z.natAbs| ≤ |(if g then -M else M) - z| ∧ (g = s → |(if g then -M else M) - z| = |M - z.natAbs|) := by
  subst hz
  simp only [abs_eq_max_neg]
  by_cases hz0 : z < 0
  · cases g <;> simp only [hz0, decide_true, Bool.false_eq_true, if_true, if_false, reduceCtorEq, false_implies, and_true, true_implies] <;> omega
  · cases g <;> simp only [hz0, decide_false, Bool.false_eq_true, if_true, if_false, reduceCtorEq, false_implies, and_true, true_implies] <;> omega

/-- the same distance with the other sign: only for size 0, or z = 0 -/
theorem dist_other {M z : ℤ} {s g : Bool} (hM : 0 ≤ M) (hz : s = decide (z < 0)) (hg : g ≠ s) (h : |M - z.natAbs| = |(if g then -M else M) - z|) : M = 0 ∨ z = 0 := by
  subst hz
  simp only [abs_eq_max_neg] at h
  by_cases hz0 : z < 0
  · cases g <;> simp only [hz0, decide_true, Bool.false_eq_true, if_true, if_false, ne_eq, not_true_eq_false, reduceCtorEq] at h hg <;> omega
  · cases g <;> simp only [hz0, decide_false, Bool.false_eq_true, if_true, if_false, ne_eq, not_true_eq_false, reduceCtorEq] at h hg <;> omega

/-- numbers of the other sign are never nearer than the size with the right sign -/
theorem dist_sign (s : Bool) (z : ℤ) (hz : s = decide (z < 0)) (a : BitVec 32) :
    |(mval (mag a) : ℤ) * 2 ^ 149 - z.natAbs| ≤ |units a * 2 ^ 149 - z| ∧
      (neg a = s → |units a * 2 ^ 149 - z| = |(mval (mag a) : ℤ) * 2 ^ 149 - z.natAbs|) := by
  rw [units_sign, ite_mul, neg_mul]
  exact dist_int (by positivity) hz

theorem mval_inf : mval 2139095040 = 2 ^ 277 := by decide +kernel
theorem mval_top : mval 2139095039 = 2 ^ 277 - 2 ^ 253 := by decide +kernel

/-- **How a size is rounded**: if `m` is the right neighbour of |z|, cut at infinity, the packed number is the rounded one. -/
theorem rounded_of_picks {z : ℤ} {b m : ℕ} (h0 : mval b * 2 ^ 149 ≤ z.natAbs) (h1 : z.natAbs < mval (b + 1) * 2 ^ 149) (hm : Picks z.natAbs b m) :
    Rounded z (pack (decide (z < 0)) (min m 2139095040)) := by
  have hlt : min m 2139095040 < 2 ^ 31 := by omega
  have habs : |z| = (z.natAbs : ℤ) := Int.abs_eq_natAbs z
  have hcut : (2:ℤ) ^ 426 - 2 ^ 401 ≤ |z| ↔ 2139095040 ≤ m := by
    rw [habs]
    have e : (2:ℤ) ^ 426 - 2 ^ 401 = ((2 ^ 426 - 2 ^ 401 : ℕ) : ℤ) := by norm_num
    rw [e, Int.ofNat_le]
    rcases Nat.lt_trichotomy b 2139095039 with h | h | h
    · have a1 : mval (b + 1) ≤ mval 2139095039 := mval_mono.monotone (by omega)
      rw [mval_top] at a1
      have : m ≤ b + 1 := by rcases hm with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      constructor
      · intro h2; exfalso
        have := Nat.mul_le_mul_right (2 ^ 149) a1
        norm_num at this h2 h1; omega
      · omega
    · subst h
      unfold Picks at hm; rw [mval_top, show 2139095039 + 1 = 2139095040 from rfl, mval_inf] at hm
      norm_num at hm ⊢; omega
    · have a1 : mval 2139095040 ≤ mval b := mval_mono.monotone (by omega)
      rw [mval_inf] at a1
      have : b ≤ m := by rcases hm with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      constructor
      · omega
      · intro _
        have := Nat.mul_le_mul_right (2 ^ 149) a1
        norm_num at this ⊢; omega
  have hs := neg_pack (decide (z < 0)) hlt
  have hmg := mag_pack (decide (z < 0)) hlt
  refine ⟨hs, fun h => ?_, fun h => ?_, fun h s _ => ?_, fun h s _ hne he => ?_⟩
  · rw [inf_mag, hmg]; have := hcut.1 h; omega
  · rw [finite_mag, hmg]; have := mt hcut.2 (not_le.2 h); omega
  all_goals
    have hm2 : min m 2139095040 = m := by have := mt hcut.2 (not_le.2 h); omega
    have d1 := (dist_sign _ z rfl (pack (decide (z < 0)) (min m 2139095040))).2 hs
    have d2 := dist_sign _ z rfl s
    have nb := near_of_bracket h0 h1 hm (mag s)
    rw [hmg, hm2] at d1
  · rw [hm2, d1]; exact nb.1.trans d2.1
  · rw [hm2] at he hne ⊢
    rw [d1] at he
    have hE := le_antisymm nb.1 (d2.1.trans he.ge)
    have hpar : m % 2 = 0 := by
      by_cases hv : mval (mag s) = mval m
      · -- same size, other sign: then both distances agree only for size 0
        by_cases hsg : neg s = decide (z < 0)
        · exfalso; apply hne; rw [units_sign, units_sign, hsg, neg_pack _ (by omega), mag_pack _ (by omega), hv]
        · have hz : mval m = 0 := by
            have h3 := he
            rw [units_sign, ite_mul, neg_mul, hv] at h3
            rcases dist_other (by positivity) rfl hsg h3 with h4 | h4
            · have h5 : mval m * 2 ^ 149 = 0 := by exact_mod_cast h4
              exact (Nat.mul_eq_zero.1 h5).resolve_right (by positivity)
            · subst h4
              have h6 := nb.1
              have h7 := h0
              rcases hm with ⟨rfl, _⟩ | ⟨rfl, hc⟩
              · simp only [Int.natAbs_zero, Nat.le_zero] at h7
                exact (Nat.mul_eq_zero.1 h7).resolve_right (by positivity)
              · exfalso
                have : 0 < mval (b + 1) := lt_of_le_of_lt (Nat.zero_le _) (mval_step b)
                have : 0 < (mval b + mval (b + 1)) * 2 ^ 149 := Nat.mul_pos (by omega) (by positivity)
                simp only [Int.natAbs_zero, Nat.mul_zero] at hc
                rcases hc with h | h
                · exact Nat.not_lt_zero _ h
                · exact this.ne h.1
          have : m = 0 := mval_mono.injective (by rw [hz]; rfl)
          rw [this]
      · exact nb.2 hv hE
    rw [toNat_pack _ (by omega)]; split <;> omega

/-- the lower neighbour, and which of the two it is, from the place `p` of the last kept bit -/
theorem bracket {n p : ℕ} (hp : 149 ≤ p) (h1 : n < 2 ^ (p + 24)) (h2 : p = 149 ∨ 2 ^ (p + 23) ≤ n) :
    mval ((p - 149) * 8388608 + n / 2 ^ p) * 2 ^ 149 = n / 2 ^ p * 2 ^ p ∧
      mval ((p - 149) * 8388608 + n / 2 ^ p + 1) * 2 ^ 149 = (n / 2 ^ p + 1) * 2 ^ p := by
  have hq : n / 2 ^ p < 16777216 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_add] at h1; omega
  have hq2 : p - 149 = 0 ∨ 8388608 ≤ n / 2 ^ p := by
    rcases h2 with h | h
    · left; omega
    · right; rw [Nat.le_div_iff_mul_le (by positivity)]; rw [pow_add] at h; omega
  have e : 2 ^ p = 2 ^ (p - 149) * 2 ^ 149 := by rw [← pow_add]; congr 1; omega
  constructor
  · rw [mval_split (by omega) hq2, e, mul_assoc]
  · rw [add_assoc, mval_split (by omega) (by omega), mul_assoc, ← e]

/-- **Rounding, step by step**: cut at the place `p`, look at the rest, half to even. -/
theorem rounded_steps {z : ℤ} {p up : ℕ} (hp : 149 ≤ p) (h1 : z.natAbs < 2 ^ (p + 24)) (h2 : p = 149 ∨ 2 ^ (p + 23) ≤ z.natAbs)
    (hup : up = if 2 ^ p < 2 * (z.natAbs % 2 ^ p) ∨ 2 * (z.natAbs % 2 ^ p) = 2 ^ p ∧ z.natAbs / 2 ^ p % 2 = 1 then 1 else 0) :
    Rounded z (pack (decide (z < 0)) (min ((p - 149) * 8388608 + z.natAbs / 2 ^ p + up) 2139095040)) := by
  obtain ⟨b0, b1⟩ := bracket hp h1 h2
  have hd := Nat.div_add_mod z.natAbs (2 ^ p)
  have hr := Nat.mod_lt z.natAbs (show 0 < 2 ^ p by positivity)
  have hpar : ((p - 149) * 8388608 + z.natAbs / 2 ^ p) % 2 = z.natAbs / 2 ^ p % 2 := by omega
  refine rounded_of_picks (b := (p - 149) * 8388608 + z.natAbs / 2 ^ p) ?_ ?_ ?_
  · rw [b0, mul_comm]; exact Nat.mul_div_le _ _
  · rw [b1, add_mul, mul_comm (z.natAbs / 2 ^ p)]; omega
  · unfold Picks; rw [add_mul, b0, b1, hpar, add_mul, mul_comm (z.natAbs / 2 ^ p)]
    generalize 2 ^ p * (z.natAbs / 2 ^ p) = A at *
    generalize (p - 149) * 8388608 = Q
    split at hup <;> subst hup
    · right; refine ⟨rfl, ?_⟩; omega
    · left; refine ⟨by simp, ?_⟩; omega

/-- where to cut -/
def place (n : ℕ) : ℕ := max 149 (Nat.log 2 n - 23)

theorem place_ok (n : ℕ) : 149 ≤ place n ∧ n < 2 ^ (place n + 24) ∧ (place n = 149 ∨ 2 ^ (place n + 23) ≤ n) := by
  unfold place
  refine ⟨le_max_left _ _, ?_, ?_⟩
  · exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) n) (Nat.pow_le_pow_right (by norm_num) (by omega))
  · by_cases h : 172 < Nat.log 2 n
    · right
      have hn : n ≠ 0 := by rintro rfl; simp at h
      rw [show max 149 (Nat.log 2 n - 23) + 23 = Nat.log 2 n by omega]; exact Nat.pow_log_le_self 2 hn
    · left; omega

theorem rounded_exists (z : ℤ) : ∃ r, Rounded z r := by
  obtain ⟨h1, h2, h3⟩ := place_ok z.natAbs
  exact ⟨_, rounded_steps h1 h2 h3 rfl⟩

theorem rounded_unique {z : ℤ} {r r' : BitVec 32} (h : Rounded z r) (h' : Rounded z r') : r = r' := by
  rw [← pack_mag r, ← pack_mag r', h.sign, h'.sign]; congr 1
  by_cases hz : 2 ^ 426 - 2 ^ 401 ≤ |z|
  · rw [(inf_mag r).1 (h.large hz), (inf_mag r').1 (h'.large hz)]
  · have hz' := not_le.1 hz
    have a := h.nearest hz' r' (h'.finite hz')
    have b := h'.nearest hz' r (h.finite hz')
    have e := le_antisymm a b
    have hsg : neg r = neg r' := h.sign.trans h'.sign.symm
    by_contra hne
    have hv : mval (mag r) ≠ mval (mag r') := fun h => hne (mval_mono.injective h)
    have hu : units r' ≠ units r := by
      rw [units_sign, units_sign, hsg]; split <;> intro h <;> apply hv <;> [skip; skip] <;> omega
    have p1 := h.tie hz' r' (h'.finite hz') hu e
    have p2 := h'.tie hz' r (h.finite hz') hu.symm e.symm
    -- two different even neighbours at the same distance: the odd one between them would be nearer
    have hd1 := (dist_sign _ z rfl r).2 h.sign
    have hd2 := (dist_sign _ z rfl r').2 h'.sign
    have q1 : mag r % 2 = 0 := by unfold mag; omega
    have q2 : mag r' % 2 = 0 := by unfold mag; omega
    have f1 := (finite_mag r).1 (h.finite hz')
    have f2 := (finite_mag r').1 (h'.finite hz')
    rw [hd1, hd2] at e
    wlog hlt : mag r < mag r' generalizing r r'
    · exact this h' h b a e.symm.symm.symm hsg.symm (Ne.symm hne) hv.symm hu.symm p2 p1 hd2 hd1 q2 q1 f2 f1 (by omega)
    have c1 := mval_step (mag r)
    have c2 : mval (mag r + 1) < mval (mag r') := mval_mono (by omega)
    let t := pack (neg r) (mag r + 1)
    have ht1 : mag t = mag r + 1 := mag_pack _ (by omega)
    have ht2 : neg t = neg r := neg_pack _ (by omega)
    have n1 := h.nearest hz' t ((finite_mag t).2 (by omega))
    rw [hd1, (dist_sign _ z rfl t).2 (ht2.trans h.sign), ht1] at n1
    have c1' : (mval (mag r) : ℤ) * 2 ^ 149 < mval (mag r + 1) * 2 ^ 149 := by exact_mod_cast Nat.mul_lt_mul_of_pos_right c1 (by positivity)
    have c2' : (mval (mag r + 1) : ℤ) * 2 ^ 149 < mval (mag r') * 2 ^ 149 := by exact_mod_cast Nat.mul_lt_mul_of_pos_right c2 (by positivity)
    generalize (mval (mag r) : ℤ) * 2 ^ 149 = A at *
    generalize (mval (mag r + 1) : ℤ) * 2 ^ 149 = B at *
    generalize (mval (mag r') : ℤ) * 2 ^ 149 = C at *
    rcases abs_cases (A - (z.natAbs : ℤ)) with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases (B - (z.natAbs : ℤ)) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
      rcases abs_cases (C - (z.natAbs : ℤ)) with ⟨e3, _⟩ | ⟨e3, _⟩ <;> rw [e1] at e n1 <;> rw [e2] at n1 <;> rw [e3] at e <;> omega

/-- **The rounded number exists and there is only one.** -/
theorem rounded_exists_unique (z : ℤ) : ∃! r, Rounded z r := by
  obtain ⟨r, h⟩ := rounded_exists z
  exact ⟨r, h, fun r' h' => rounded_unique h' h⟩

/-- the rounded number, given by its property only -/
noncomputable def roundOnce (z : ℤ) : BitVec 32 := (rounded_exists_unique z).choose
theorem roundOnce_spec (z : ℤ) : Rounded z (roundOnce z) := (rounded_exists_unique z).choose_spec.1
theorem eq_roundOnce {z : ℤ} {r : BitVec 32} (h : Rounded z r) : r = roundOnce z := rounded_unique h (roundOnce_spec z)

/-- **Every pair of rows has exactly one answer**, with infinities and NaN. -/
theorem answer_exists_unique {K : ℕ} (x y : Fin K → BitVec 32) : ∃! r, Answer x y r := by
  classical
  by_cases h1 : ∀ k, ¬ special (x k) (y k)
  · have nn : ¬ ∃ k, prodNaN (x k) (y k) := by
      rintro ⟨k, hk⟩
      have := h1 k; simp only [special, Finite, not_or, not_not] at this
      rcases hk with h | h | ⟨h, _⟩ | ⟨h, _⟩ <;> have := h.1 <;> omega
    have ns : ¬ ∃ k, special (x k) (y k) := by push_neg; exact h1
    obtain ⟨r, hr, hu⟩ := rounded_exists_unique (total x y)
    refine ⟨r, ⟨fun _ => hr, ?_, fun _ h => absurd h ns, fun _ h => absurd h ns⟩, fun r' h' => hu r' (h'.number h1)⟩
    rintro (h | ⟨⟨k, hk, _⟩, _⟩)
    · exact absurd h nn
    · exact absurd hk (h1 k)
  · have hs : ∃ k, special (x k) (y k) := by push_neg at h1; exact h1
    by_cases h2 : (∃ k, prodNaN (x k) (y k)) ∨ ((∃ k, special (x k) (y k) ∧ neg (x k) = neg (y k)) ∧ ∃ k, special (x k) (y k) ∧ neg (x k) ≠ neg (y k))
    · refine ⟨0x7fc00000#32, ⟨fun h => absurd h h1, fun _ => rfl, fun n _ a => ?_, fun n _ a => ?_⟩, fun r' h' => h'.nan h2⟩ <;> exfalso <;>
        rcases h2 with ⟨k, hk⟩ | ⟨⟨k, hk, e⟩, ⟨l, hl, f⟩⟩
      · exact n k hk
      · exact f (a l hl)
      · exact n k hk
      · exact a k hk e
    · have hnn : ∀ k, ¬ prodNaN (x k) (y k) := fun k hk => h2 (Or.inl ⟨k, hk⟩)
      by_cases h3 : ∃ k, special (x k) (y k) ∧ neg (x k) = neg (y k)
      · have h4 : ∀ k, special (x k) (y k) → neg (x k) = neg (y k) := fun k hk => by_contra fun hc => h2 (Or.inr ⟨h3, k, hk, hc⟩)
        refine ⟨0x7f800000#32, ⟨fun h => absurd h h1, fun h => absurd h h2, fun _ _ _ => rfl, fun _ _ a => ?_⟩, fun r' h' => h'.plus hnn hs h4⟩
        obtain ⟨k, hk, e⟩ := h3; exact absurd e (a k hk)
      · have h4 : ∀ k, special (x k) (y k) → neg (x k) ≠ neg (y k) := fun k hk e => h3 ⟨k, hk, e⟩
        refine ⟨0xff800000#32, ⟨fun h => absurd h h1, fun h => absurd h h2, fun _ _ a => ?_, fun _ _ _ => rfl⟩, fun r' h' => h'.minus hnn hs h4⟩
        obtain ⟨k, hk⟩ := hs; exact absurd (a k hk) (h4 k hk)

end One.F32
