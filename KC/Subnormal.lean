import KC.OutUnit

/-!
# Subnormal inputs and subnormal results

`operand` turns the stored fields of a number (sign, exponent field, fraction) into sign, significand and exponent. For a subnormal number, field 0,
the hidden bit is 0 and the exponent is that of field 1; nothing else in the unit changes, and no theorem about the scale-only-up unit needed normal inputs.

`finishS` is the output circuit that also rounds results below the smallest normal number, on the fixed grid of the subnormal numbers.
-/
namespace KC.Hw

section
variable {β : Type} (o : Ops β)
/-- The stored fields as an operand of the unit: `p` significand bits with the hidden one, `x` exponent bits. -/
def operand (p x : ℕ) (s ef fr : β) : Num β :=
  let z := o.eq ef (o.lit x 0)
  ⟨s, o.mux p z fr (o.add p fr (o.lit p (2 ^ (p - 1)))), o.mux x z (o.lit x 1) ef⟩

/-- As `finish`, but the move to the left stops where the exponent field reaches 1. `cb ≤ ew + 2`.
"Not sure" if even the top of the register lies below the smallest normal number (`neg`); a unit that starts at exponent `126` (bf16) never gets there. -/
def finishS (W cb J q x ew off : ℕ) (s m e err big : β) : List β :=
  let hi := o.add W m err
  let n := (lead o W cb J (hi, o.lit cb 0)).2
  let L := o.sub (ew + 2) (o.add (ew + 2) e (o.lit (ew + 2) off)) (o.lit (ew + 2) 1)      -- moves left until the field is 1
  let neg := o.shr 1 L (o.lit 32 (ew + 1))
  let sub := o.lt L n
  let t := o.mux cb sub (o.shr cb L (o.lit 32 0)) n
  let l := o.shl W (o.sub W m err) t
  let a := roundTop o W q (o.shl W hi t)
  let b := roundTop o W q l
  let E := o.add (ew + 2) (o.sub (ew + 2) (o.add (ew + 2) L (o.lit (ew + 2) 1)) t) (o.shr 1 a (o.lit 32 q))
  let inf := o.lt (o.lit (ew + 2) (2 ^ x - 2)) E
  let small := o.lt a (o.lit (q + 1) (2 ^ (q - 1)))                                        -- no leading one: the field is 0
  let ex := o.mux x small (o.lit x 0) (o.mux x inf (o.lit x (2 ^ x - 1)) (o.shr x E (o.lit 32 0)))
  let f := o.mux (q - 1) small (o.shr (q - 1) a (o.lit 32 0)) (o.mux (q - 1) inf (o.lit (q - 1) 0) (o.shr (q - 1) a (o.lit 32 0)))
  let below := o.mux 1 sub (o.lit 1 0) (o.eq (o.shr 1 l (o.lit 32 (W - 1))) (o.lit 1 0))
  let bad := or1 o (or1 o big neg) (or1 o below (o.eq (o.lt err m) (o.lit 1 0)))
  let exact0 := o.mux 1 (o.eq m (o.lit W 0)) (o.eq err (o.lit W 0)) (o.lit 1 0)
  [s, ex, f, o.mux 1 (o.mux 1 exact0 (o.eq big (o.lit 1 0)) (o.lit 1 0)) (o.lit 1 0) (or1 o bad (o.eq (o.eq a b) (o.lit 1 0)))]

/-- The output circuit of the scale-only-up unit, subnormal results included. -/
def outputS (w ew kb q x cb J off : ℕ) (i : String → β) : List β :=
  let r := errUp o (w + 1) kb (i "K") (i "rf")
  finishS o (w + 1) cb J q x ew off (i "rs") (o.shr (w + 1) (i "rm") (o.lit 32 0)) (i "re") r.1 r.2
end

/-! ## Inputs -/

/-- The value of stored fields; `b` is the weight of the last place at field 0 of the hidden scale: bf16 is `p = 8`, `b = -134`. -/
noncomputable def stored (p : ℕ) (b : ℤ) (s ef fr : ℕ) : ℝ :=
  (if s = 0 then 1 else -1) * (if ef = 0 then (fr : ℝ) * 2 ^ (1 + b) else (2 ^ (p - 1) + fr) * 2 ^ ((ef : ℤ) + b))

/-- **The operand is the stored number, subnormal or not.** -/
theorem operand_val {p x s ef fr : ℕ} (hp : 1 ≤ p) (hx : 1 ≤ x) (hf : fr < 2 ^ (p - 1)) (he : ef < 2 ^ x) (b : ℤ) :
    val b (operand natOps p x s ef fr) = stored p b s ef fr ∧ (operand natOps p x s ef fr).m < 2 ^ p ∧ (operand natOps p x s ef fr).e ≤ max ef 1 ∧
      (operand natOps p x s ef fr).e < 2 ^ x ∧ (operand natOps p x s ef fr).s = s := by
  have two : 2 ^ p = 2 ^ (p - 1) * 2 := by rw [← pow_succ]; congr 1; omega
  have x2 : 1 < 2 ^ x := Nat.one_lt_two_pow (by omega)
  have fp : fr % 2 ^ p = fr := Nat.mod_eq_of_lt (by omega)
  have hb : 2 ^ (p - 1) % 2 ^ p = 2 ^ (p - 1) := Nat.mod_eq_of_lt (by omega)
  have fh : (fr + 2 ^ (p - 1)) % 2 ^ p = fr + 2 ^ (p - 1) := Nat.mod_eq_of_lt (by omega)
  have e1 : ef % 2 ^ x = ef := Nat.mod_eq_of_lt he
  have o1 : 1 % 2 ^ x = 1 := Nat.mod_eq_of_lt x2
  by_cases z : ef = 0
  · subst z
    have m1 : (operand natOps p x s 0 fr).m = fr := by simp [operand, natOps, fp]
    have m2 : (operand natOps p x s 0 fr).e = 1 := by simp [operand, natOps, o1]
    have m3 : (operand natOps p x s 0 fr).s = s := rfl
    refine ⟨?_, by rw [m1]; omega, by rw [m2]; simp, by rw [m2]; exact x2, m3⟩
    unfold val stored; rw [m1, m2, m3]; simp
  · have m1 : (operand natOps p x s ef fr).m = fr + 2 ^ (p - 1) := by simp [operand, natOps, z, hb, fh]
    have m2 : (operand natOps p x s ef fr).e = ef := by simp [operand, natOps, z, e1]
    have m3 : (operand natOps p x s ef fr).s = s := rfl
    refine ⟨?_, by rw [m1]; omega, by rw [m2]; exact le_max_left _ _, by rw [m2]; exact he, m3⟩
    unfold val stored; rw [m1, m2, m3, if_neg z]; push_cast; ring

/-! ## Results -/

/-- `y > 0` rounded to `q` significant bits, half to even, but never finer than the grid of the numbers with leading place `lo`: rounding with subnormal numbers. -/
noncomputable def rndSub (q : ℕ) (lo : ℤ) (y : ℝ) : ℝ :=
  rndEven (y / 2 ^ (max (Int.log 2 y) lo - ((q : ℤ) - 1))) * 2 ^ (max (Int.log 2 y) lo - ((q : ℤ) - 1))

theorem rndSub_scale (q : ℕ) (lo : ℤ) {y : ℝ} (hy : 0 < y) (k : ℤ) : rndSub q (lo + k) (y * 2 ^ k) = rndSub q lo y * 2 ^ k := by
  have l1 := Int.zpow_log_le_self (b := 2) (by norm_num) hy
  have l2 := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) y
  push_cast at l1 l2
  have P : (0:ℝ) < 2 ^ k := by positivity
  have L : Int.log 2 (y * 2 ^ k) = Int.log 2 y + k := by
    apply log_eq
    · rw [zpow_add₀ (by norm_num)]; exact mul_le_mul_of_nonneg_right l1 P.le
    · rw [show Int.log 2 y + k + 1 = (Int.log 2 y + 1) + k by ring, zpow_add₀ (by norm_num)]; exact mul_lt_mul_of_pos_right l2 P
  unfold rndSub
  rw [L, max_add_add_right, show max (Int.log 2 y) lo + k - ((q:ℤ) - 1) = (max (Int.log 2 y) lo - ((q:ℤ) - 1)) + k by ring, zpow_add₀ (by norm_num),
    mul_div_mul_right _ _ P.ne', mul_assoc]

/-- As `IsBf`, subnormal numbers included: field 0 means no hidden bit and the grid of field 1. -/
def IsBfS (q x : ℕ) (c : ℤ) (y : ℝ) (ex f : ℕ) : Prop :=
  0 < y ∧ ((ex < 2 ^ x - 1 ∧ f < 2 ^ (q - 1) ∧ rndSub q (1 - c) y = ((if ex = 0 then 0 else 2 ^ (q - 1)) + f : ℕ) * 2 ^ (((max ex 1 : ℕ) : ℤ) - c - ((q : ℤ) - 1))) ∨
    (ex = 2 ^ x - 1 ∧ f = 0 ∧ (2:ℝ) ^ (((2 ^ x - 1 : ℕ) : ℤ) - c) ≤ rndSub q (1 - c) y))

theorem IsBfS.scale {q x : ℕ} {c : ℤ} {y : ℝ} {ex f : ℕ} (h : IsBfS q x c y ex f) (k : ℤ) : IsBfS q x (c - k) (y * 2 ^ k) ex f := by
  obtain ⟨y0, h⟩ := h
  have P : (0:ℝ) < 2 ^ k := by positivity
  refine ⟨by positivity, ?_⟩
  rw [show 1 - (c - k) = (1 - c) + k by ring, rndSub_scale q _ y0]
  rcases h with ⟨a, b, e⟩ | ⟨a, b, d⟩
  · left; refine ⟨a, b, ?_⟩
    rw [e, mul_assoc, ← zpow_add₀ (by norm_num)]; congr 2; ring
  · right; refine ⟨a, b, ?_⟩
    rw [show ((2 ^ x - 1 : ℕ) : ℤ) - (c - k) = (((2 ^ x - 1 : ℕ) : ℤ) - c) + k by ring, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_right d P.le

/-- **A decided answer is the true value rounded once, subnormal results included.** -/
theorem finishS_sound {W cb J q x ew off s m e err big : ℕ} {sg : ℤ} (hq : 2 ≤ q) (hqW : q + 1 ≤ W) (hW : W < 2 ^ 32) (hJ : J < 32)
    (hJW : W ≤ 2 ^ (J + 1)) (hcb : W ≤ 2 ^ cb) (hcb' : cb ≤ ew + 2) (hx : 2 ≤ x) (hxe : x ≤ ew + 1) (hew : ew + 1 < 2 ^ 32) (hm : m + err < 2 ^ W)
    (hoff : ((off : ℕ) : ℤ) = sg ∨ ((off : ℕ) : ℤ) = sg + 2 ^ (ew + 2)) (hoff' : off < 2 ^ (ew + 2)) (lo : (W : ℤ) ≤ e + sg + 2 ^ (ew + 1)) (up : (e : ℤ) + sg + 1 < 2 ^ (ew + 1)) :
    ∀ S ex f, finishS natOps W cb J q x ew off s m e err big = [S, ex, f, 0] →
      S = s ∧ big = 0 ∧ ((m = 0 ∧ err = 0 ∧ ex = 0 ∧ f = 0) ∨
        ∀ y : ℝ, (m : ℝ) - err ≤ y → y ≤ m + err → IsBfS q x (e + sg - ((W : ℤ) - 1)) y ex f) := by
  intro S ex f h
  have W1 : 1 ≤ W := by omega
  have cbp : 0 < 2 ^ cb := by positivity
  have em : err % 2 ^ W = err := Nat.mod_eq_of_lt (by omega)
  unfold finishS at h
  have hadd : natOps.add W m err = m + err := Nat.mod_eq_of_lt hm
  have l0 : natOps.lit cb 0 = 0 := Nat.zero_mod _
  rw [hadd, l0] at h
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  by_cases z : m + err = 0
  · have m0 : m = 0 := by omega
    have e0 : err = 0 := by omega
    subst m0; subst e0
    have qp : 0 < 2 ^ (q - 1) := by positivity
    have qq : 2 ^ (q - 1) < 2 ^ (q + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have sh0 : ∀ t : ℕ, natOps.shl W (0 + 0) t = 0 := fun t => by simp [natOps]
    have r0 : roundTop natOps W q 0 = 0 := by rw [roundTop_eq (by omega) hqW hW (by positivity)]; simp [rne]
    rw [sh0, r0] at h2 h3
    have sm : natOps.lt 0 (natOps.lit (q + 1) (2 ^ (q - 1))) = 1 := by
      exact if_pos (show 0 < 2 ^ (q - 1) % 2 ^ (q + 1) by rw [Nat.mod_eq_of_lt qq]; exact qp)
    rw [sm] at h2 h3
    have x0 : ex = 0 := by rw [← h2]; simp [natOps]
    have f0 : f = 0 := by rw [← h3]; simp [natOps]
    refine ⟨h1.symm, ?_, Or.inl ⟨rfl, rfl, x0, f0⟩⟩
    by_contra c
    have b0 : natOps.mux 1 (natOps.mux 1 (natOps.eq 0 (natOps.lit W 0)) (natOps.eq 0 (natOps.lit W 0)) (natOps.lit 1 0)) (natOps.eq big (natOps.lit 1 0)) (natOps.lit 1 0) = 0 := by
      simp [natOps, c]
    rw [b0] at h4
    have k4 : ∀ u v : ℕ, u ≠ 0 → or1 natOps u v = 1 := fun u v g => by simp [or1, natOps, g]
    rw [k4 big _ c, k4 1 _ (by norm_num), k4 1 _ (by norm_num)] at h4
    simp [natOps] at h4
  · obtain ⟨n, le, ln, l2⟩ := lead_spec W cb W1 J (m + err) 0 hJ hm cbp (by omega) (by rw [show W - 2 ^ (J + 1) = 0 by omega]; simpa using (by omega : 1 ≤ m + err))
    have nW : n < W := by
      by_contra q
      have : 2 ^ W ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (not_lt.1 q)
      have : 2 ^ n ≤ (m + err) * 2 ^ n := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have nm : (0 + n) % 2 ^ cb = n := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have le2 : (lead natOps W cb J (m + err, 0)).2 = n := by rw [le]; exact nm
    rw [le2] at h2 h3 h4
    set L := natOps.sub (ew + 2) (natOps.add (ew + 2) e (natOps.lit (ew + 2) off)) (natOps.lit (ew + 2) 1) with hL
    set u := natOps.lt L n with hu
    set t := natOps.mux cb u (natOps.shr cb L (natOps.lit 32 0)) n with ht
    -- the "not sure" bit
    have ex0 : natOps.mux 1 (natOps.eq m (natOps.lit W 0)) (natOps.eq err (natOps.lit W 0)) (natOps.lit 1 0) = 0 := by
      by_cases c : m = 0
      · have : err ≠ 0 := by omega
        simp [natOps, c, this]
      · simp [natOps, c]
    rw [ex0] at h4
    have m0 : ∀ u v y : ℕ, natOps.mux 1 (natOps.mux 1 0 u (natOps.lit 1 0)) v y = y % 2 := fun u v y => by simp [natOps]
    rw [m0] at h4
    have o1 : ∀ u v : ℕ, or1 natOps u v % 2 = 0 → u = 0 ∧ v % 2 = 0 := fun u v k => by
      by_cases c : u = 0
      · simp [or1, natOps, c] at k ⊢; omega
      · simp [or1, natOps, c] at k
    have o2 : ∀ u v : ℕ, or1 natOps u v = 0 → u = 0 ∧ v % 2 = 0 := fun u v k => o1 u v (by rw [k])
    have e01 : ∀ u v : ℕ, natOps.eq u v % 2 = 0 → u ≠ v := fun u v k c => by simp [natOps, c] at k
    have z1 : natOps.lit 1 0 = 0 := by simp [natOps]
    obtain ⟨k1, k2⟩ := o1 _ _ h4
    obtain ⟨k3, k4⟩ := o2 _ _ k1
    obtain ⟨big0, k5⟩ := o2 _ _ k3
    obtain ⟨k6, k7⟩ := o1 _ _ k4
    -- L as a number
    set K := 2 ^ (ew + 1) with hK
    have MK : 2 ^ (ew + 2) = 2 * K := by rw [hK, pow_succ 2 (ew + 1)]; ring
    have K0 : 0 < K := by positivity
    have K2 : 2 ≤ K := by rw [hK, pow_succ]; have : 0 < 2 ^ ew := by positivity
                          omega
    have LK : L < K := by
      have Llt : L < 2 ^ (ew + 2) := Nat.mod_lt _ (by positivity)
      have k5 : natOps.shr 1 L (natOps.lit 32 (ew + 1)) % 2 = 0 := k5
      rw [show natOps.lit 32 (ew + 1) = ew + 1 from Nat.mod_eq_of_lt hew] at k5
      by_contra c
      have d : L / 2 ^ (ew + 1) = 1 := by rw [Nat.div_eq_iff (by positivity)]; rw [← hK]; omega
      have k5 : L / 2 ^ (ew + 1) % 2 ^ 1 % 2 = 0 := k5
      rw [d] at k5; norm_num at k5
    have Mz : ((2:ℤ) ^ (ew + 2)) = 2 * K := by exact_mod_cast MK
    have Kz : ((2:ℤ) ^ (ew + 1)) = K := by rw [hK]; push_cast; rfl
    have lit1 : natOps.lit (ew + 2) 1 = 1 := Nat.mod_eq_of_lt (by omega)
    have LF : (L : ℤ) = e + sg - 1 := by
      have q1 := Nat.div_add_mod (e + off % 2 ^ (ew + 2)) (2 ^ (ew + 2))
      have q2 := Nat.div_add_mod ((e + off % 2 ^ (ew + 2)) % 2 ^ (ew + 2) + (2 ^ (ew + 2) - 1 % 2 ^ (ew + 2))) (2 ^ (ew + 2))
      have Ld : L = ((e + off % 2 ^ (ew + 2)) % 2 ^ (ew + 2) + (2 ^ (ew + 2) - 1 % 2 ^ (ew + 2))) % 2 ^ (ew + 2) := by
        rw [hL, lit1]; rfl
      rw [← Ld] at q2
      rw [Nat.mod_eq_of_lt hoff', Nat.mod_eq_of_lt (by omega : 1 < 2 ^ (ew + 2))] at q2
      rw [Nat.mod_eq_of_lt hoff'] at q1
      generalize (e + off) / 2 ^ (ew + 2) = u1 at q1
      generalize ((e + off) % 2 ^ (ew + 2) + (2 ^ (ew + 2) - 1)) / 2 ^ (ew + 2) = u2 at q2
      rw [Mz] at hoff; rw [Kz] at lo up; rw [MK] at q1 q2
      have two1 : 1 ≤ 2 * K := by omega
      zify [two1] at q1 q2
      obtain ⟨v, hv⟩ : ∃ v : ℤ, (L : ℤ) - (e + sg - 1) = 2 * K * v := by
        rcases hoff with c | c
        · exact ⟨1 - u1 - u2, by linarith⟩
        · exact ⟨2 - u1 - u2, by linarith⟩
      have LZ : (L:ℤ) < K := by exact_mod_cast LK
      have WZ : (1:ℤ) ≤ W := by exact_mod_cast W1
      have b1 : 2 * (K:ℤ) * v < 2 * K * 1 := by rw [← hv]; omega
      have b2 : 2 * (K:ℤ) * (-1) < 2 * K * v := by rw [← hv]; omega
      have c1 := lt_of_mul_lt_mul_left b1 (by omega)
      have c2 := lt_of_mul_lt_mul_left b2 (by omega)
      have : v = 0 := by omega
      rw [this] at hv; omega
    -- the number of places moved is the smaller of n and L
    have tv : (u = 1 ∧ L < n ∧ t = L) ∨ (u = 0 ∧ n ≤ L ∧ t = n) := by
      have n2 : n % 2 ^ cb = n := Nat.mod_eq_of_lt (by omega)
      by_cases c : L < n
      · left
        have u1 : u = 1 := by rw [hu]; simp [natOps, c]
        refine ⟨u1, c, ?_⟩
        rw [ht, u1]
        show (if (1:ℕ) = 0 then n else L / 2 ^ (0 % 2 ^ 32) % 2 ^ cb) % 2 ^ cb = L
        rw [if_neg one_ne_zero, Nat.zero_mod, pow_zero, Nat.div_one, Nat.mod_mod]; exact Nat.mod_eq_of_lt (by omega)
      · right
        have u0 : u = 0 := by rw [hu]; simp [natOps, c]
        refine ⟨u0, not_lt.1 c, ?_⟩
        rw [ht, u0]; show (if (0:ℕ) = 0 then n else _) % 2 ^ cb = n
        rw [if_pos rfl, n2]
    have tn : t ≤ n := by omega
    have tL : t ≤ L := by omega
    set X := (m + err) * 2 ^ t with hX
    have lX : X < 2 ^ W := lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) tn)) ln
    have sX : natOps.shl W (m + err) t = X := Nat.mod_eq_of_lt lX
    rw [sX, roundTop_eq (by omega : 1 ≤ q) hqW hW lX] at h2 h3 k2
    set a := rne X (W - q) with ha
    have lm : err < m := by
      have := e01 _ _ k7; rw [z1] at this
      by_contra c; exact this (by simp [natOps, c])
    have su : natOps.sub W m err = m - err := by
      show (m + (2 ^ W - err % 2 ^ W)) % 2 ^ W = _
      rw [em, show m + (2 ^ W - err) = (m - err) + 2 ^ W by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    have ls : (m - err) * 2 ^ t ≤ X := Nat.mul_le_mul_right _ (by omega)
    have lw : natOps.shl W (natOps.sub W m err) t = (m - err) * 2 ^ t := by
      rw [su]; exact Nat.mod_eq_of_lt (lt_of_le_of_lt ls lX)
    rw [lw] at k2 k6
    have ab : a = rne ((m - err) * 2 ^ t) (W - q) := by
      have := e01 _ _ k2; rw [z1] at this
      by_contra c
      rw [roundTop_eq (by omega : 1 ≤ q) hqW hW (lt_of_le_of_lt ls lX)] at this
      exact this (by simp [natOps, c])
    have W32 : natOps.lit 32 (W - 1) = W - 1 := Nat.mod_eq_of_lt (by omega)
    have low1 : u = 0 → 2 ^ (W - 1) ≤ (m - err) * 2 ^ t := by
      intro u0
      rw [u0] at k6
      by_contra c
      rw [W32, z1] at k6
      have : natOps.shr 1 ((m - err) * 2 ^ t) (W - 1) = 0 := by show _ / 2 ^ (W - 1) % 2 ^ 1 = 0; rw [Nat.div_eq_of_lt (not_le.1 c)]; rfl
      rw [this] at k6; simp [natOps] at k6
    -- the rounded top bits
    have two : 2 ^ q = 2 ^ (q - 1) * 2 := by rw [← pow_succ]; congr 1; omega
    have qp : 0 < 2 ^ (q - 1) := by positivity
    have q32 : natOps.lit 32 q = q := Nat.mod_eq_of_lt (by omega)
    have t2 : X / 2 ^ (W - q) < 2 ^ q := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show q + (W - q) = W by omega]; exact lX
    have a2 : a ≤ 2 ^ q := by rw [ha]; unfold rne; split_ifs <;> omega
    have a1 : u = 0 → 2 ^ (q - 1) ≤ a := by
      intro u0
      have : 2 ^ (q - 1) ≤ X / 2 ^ (W - q) := by
        rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add, show q - 1 + (W - q) = W - 1 by omega]; exact (low1 u0).trans ls
      rw [ha]; unfold rne; omega
    set r := natOps.shr 1 a (natOps.lit 32 q) with hr
    have rv : (a < 2 ^ q ∧ r = 0) ∨ (a = 2 ^ q ∧ r = 1) := by
      rcases Nat.lt_or_ge a (2 ^ q) with c | c
      · left; refine ⟨c, ?_⟩; rw [hr, q32]; show a / 2 ^ q % 2 ^ 1 = 0; rw [Nat.div_eq_of_lt c]; rfl
      · right; have : a = 2 ^ q := by omega
        refine ⟨this, ?_⟩; rw [hr, q32]; show a / 2 ^ q % 2 ^ 1 = 1; rw [this, Nat.div_self (by positivity)]; rfl
    have LK2 : (L : ℤ) + 2 < K := by rw [LF, ← Kz]; linarith
    have LK3 : L + 2 < K := by exact_mod_cast LK2
    set E := natOps.add (ew + 2) (natOps.sub (ew + 2) (natOps.add (ew + 2) L (natOps.lit (ew + 2) 1)) t) r with hE
    have EF : E = L + 1 - t + r := by
      have r1 : r ≤ 1 := by omega
      rw [hE, lit1]
      show (((L + 1) % 2 ^ (ew + 2) + (2 ^ (ew + 2) - t % 2 ^ (ew + 2))) % 2 ^ (ew + 2) + r) % 2 ^ (ew + 2) = _
      rw [MK, Nat.mod_eq_of_lt (by omega : L + 1 < 2 * K), Nat.mod_eq_of_lt (by omega : t < 2 * K),
        show L + 1 + (2 * K - t) = (L + 1 - t) + 2 * K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : L + 1 - t < 2 * K)]
      exact Nat.mod_eq_of_lt (by omega)
    have sml : natOps.lt a (natOps.lit (q + 1) (2 ^ (q - 1))) = if a < 2 ^ (q - 1) then 1 else 0 := by
      have g : natOps.lit (q + 1) (2 ^ (q - 1)) = 2 ^ (q - 1) := Nat.mod_eq_of_lt (by have := pow_succ 2 q; omega)
      rw [g]; rfl
    have x2 : 4 ≤ 2 ^ x := by calc 4 = 2 ^ 2 := rfl
                              _ ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx
    have xK : 2 ^ x ≤ K := Nat.pow_le_pow_right (by norm_num) hxe
    have iv : natOps.lt (natOps.lit (ew + 2) (2 ^ x - 2)) E = if 2 ^ x - 2 < E then 1 else 0 := by
      have g : natOps.lit (ew + 2) (2 ^ x - 2) = 2 ^ x - 2 := Nat.mod_eq_of_lt (by omega)
      rw [g]; rfl
    rw [sml, iv] at h2 h3
    refine ⟨h1.symm, big0, Or.inr fun y y1 y2 => ?_⟩
    set c0 : ℤ := e + sg - ((W : ℤ) - 1) with hc0
    set p : ℤ := (W : ℤ) - 1 - t with hp
    have P : (0:ℝ) < 2 ^ t := by positivity
    have y0 : 0 < y := by
      have : (err : ℝ) < m := by exact_mod_cast lm
      linarith
    have hi1 : y < (2:ℝ) ^ (p + 1) := by
      refine lt_of_le_of_lt y2 ?_
      have : ((m:ℝ) + err) * 2 ^ t < 2 ^ W := by exact_mod_cast lX
      rw [hp, show (W:ℤ) - 1 - t + 1 = (W:ℤ) - t by ring, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, lt_div_iff₀ P]; exact this
    have lg : max (Int.log 2 y) (1 - c0) = p := by
      rcases tv with ⟨_, _, tt⟩ | ⟨u0, _, tt⟩
      · have : Int.log 2 y < p + 1 := by
          rw [← Int.lt_zpow_iff_log_lt (by norm_num) y0]; exact_mod_cast hi1
        have : 1 - c0 = p := by rw [hc0, hp, tt]; omega
        omega
      · have lo1 : (2:ℝ) ^ p ≤ y := by
          refine le_trans ?_ y1
          have : (2:ℝ) ^ (W - 1) ≤ ((m:ℝ) - err) * 2 ^ t := by
            have := low1 u0; rw [← Nat.cast_le (α := ℝ)] at this; push_cast [Nat.cast_sub lm.le] at this; exact this
          rw [hp, zpow_sub₀ (by norm_num), zpow_natCast, div_le_iff₀ P, show ((W:ℤ) - 1) = ((W - 1 : ℕ) : ℤ) by omega, zpow_natCast]; exact this
        rw [log_eq lo1 hi1]; omega
    have sc : ∀ v : ℝ, v / 2 ^ (p - ((q:ℤ) - 1)) = v * 2 ^ t / 2 ^ (W - q) := fun v => by
      rw [hp, show (W:ℤ) - 1 - t - ((q:ℤ) - 1) = ((W - q : ℕ) : ℤ) - t by omega, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]; field_simp
    have k1' : 1 ≤ W - q := by omega
    have R1 : rndEven (((m:ℝ) + err) / 2 ^ (p - ((q:ℤ) - 1))) = a := by
      rw [sc, ha, rne_real _ _ k1', hX]; push_cast; rfl
    have R2 : rndEven (((m:ℝ) - err) / 2 ^ (p - ((q:ℤ) - 1))) = a := by
      rw [sc, ab, rne_real _ _ k1']; push_cast [Nat.cast_sub lm.le]; rfl
    have pp : (0:ℝ) < 2 ^ (p - ((q:ℤ) - 1)) := by positivity
    have R : rndEven (y / 2 ^ (p - ((q:ℤ) - 1))) = a := by
      apply le_antisymm
      · rw [← R1]; exact rndEven_mono (div_le_div_of_nonneg_right y2 pp.le)
      · rw [← R2]; exact rndEven_mono (div_le_div_of_nonneg_right y1 pp.le)
    have RT : rndSub q (1 - c0) y = a * 2 ^ (p - ((q:ℤ) - 1)) := by unfold rndSub; rw [lg, R]; simp
    have pc : p + c0 = (L : ℤ) + 1 - t := by rw [hp, hc0, LF]; ring
    refine ⟨y0, ?_⟩
    by_cases sa : a < 2 ^ (q - 1)
    · -- no leading one: a subnormal number, or zero after rounding
      have u1 : u ≠ 0 := fun g => absurd (a1 g) (not_le.2 sa)
      have tt : t = L := by rcases tv with ⟨_, _, g⟩ | ⟨g, _, _⟩
                            · exact g
                            · exact absurd g u1
      rw [if_pos sa] at h2 h3
      have ex1 : ex = 0 := by rw [← h2]; simp [natOps]
      have fv : f = a := by
        rw [← h3]; simp only [natOps, if_neg one_ne_zero, Nat.zero_mod, pow_zero, Nat.div_one, Nat.mod_mod]; exact Nat.mod_eq_of_lt sa
      left
      refine ⟨by omega, by rw [fv]; exact sa, ?_⟩
      rw [RT, ex1, fv, if_pos rfl, zero_add]; congr 2
      have : p + c0 = 1 := by rw [pc, tt]; ring
      simp only [Nat.zero_max, Nat.cast_one]; omega
    · rw [if_neg sa] at h2 h3
      have sa := not_lt.1 sa
      by_cases c : 2 ^ x - 2 < E
      · right
        rw [if_pos c] at h2 h3
        have ex1 : ex = 2 ^ x - 1 := by rw [← h2]; simp only [natOps, if_true, one_ne_zero, if_false, Nat.mod_mod]; exact Nat.mod_eq_of_lt (by omega)
        have f0 : f = 0 := by rw [← h3]; simp [natOps]
        refine ⟨ex1, f0, ?_⟩
        calc (2:ℝ) ^ (((2 ^ x - 1 : ℕ) : ℤ) - c0) ≤ 2 ^ (p + r) := zpow_le_zpow_right₀ (by norm_num) (by omega)
          _ ≤ rndSub q (1 - c0) y := by
            rw [RT]
            have hh : (2:ℝ) ^ (p + r) = ((2 ^ (q - 1) * 2 ^ r : ℕ) : ℝ) * 2 ^ (p - ((q:ℤ) - 1)) := by
              push_cast; rw [← zpow_natCast (2:ℝ) (q - 1), ← zpow_natCast (2:ℝ) r, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; congr 1; omega
            rw [hh]; apply mul_le_mul_of_nonneg_right _ pp.le
            rcases rv with ⟨_, w⟩ | ⟨v, w⟩
            · rw [w]; simpa using (by exact_mod_cast sa : ((2 ^ (q - 1) : ℕ) : ℝ) ≤ a)
            · rw [w, v, two]; simp
      · left
        rw [if_neg c] at h2 h3
        have exE : ex = E := by
          rw [← h2]; simp only [natOps, if_true, Nat.zero_mod, pow_zero, Nat.div_one, Nat.mod_mod]; exact Nat.mod_eq_of_lt (by omega)
        have E1 : 1 ≤ E := by omega
        have fm : f = a % 2 ^ (q - 1) := by rw [← h3]; simp [natOps]
        refine ⟨by omega, by rw [fm]; exact Nat.mod_lt _ qp, ?_⟩
        rw [RT, exE, if_neg (by omega), max_eq_left E1]
        have EZ : (E : ℤ) - c0 = p + r := by omega
        rw [EZ]
        rcases rv with ⟨v, w⟩ | ⟨v, w⟩
        · have av : 2 ^ (q - 1) + f = a := by
            rw [fm]; have := Nat.div_add_mod a (2 ^ (q - 1))
            have d : a / 2 ^ (q - 1) = 1 := by rw [Nat.div_eq_iff qp]; omega
            rw [d] at this; omega
          rw [av, w]; congr 2; push_cast; ring
        · have fv : f = 0 := by rw [fm, v, two]; simp
          rw [fv, v, w, two, add_zero]; push_cast
          rw [mul_assoc]; congr 1
          rw [← zpow_one_add₀ (by norm_num)]; congr 1; ring

/-- The printed number is the real number `S` rounded once to the format with its subnormal numbers. -/
def CorrectS (q x : ℕ) (bias : ℤ) (S : ℝ) (s ex f : ℕ) : Prop :=
  (S = 0 ∧ ex = 0 ∧ f = 0) ∨ (S ≠ 0 ∧ (s = 0 ↔ 0 < S) ∧ IsBfS q x bias |S| ex f)

theorem finishS_lt {W cb J q x ew off s m e err big s' ex f : ℕ} (h : finishS natOps W cb J q x ew off s m e err big = [s', ex, f, 0]) :
    (m = 0 ∧ err = 0) ∨ err < m := by
  unfold finishS at h
  simp only [List.cons.injEq, and_true] at h
  have h4 := h.2.2.2
  by_cases c : m = 0 ∧ err = 0
  · exact Or.inl c
  · right
    by_contra k
    have k1 : natOps.eq (natOps.lt err m) (natOps.lit 1 0) = 1 := by simp [natOps, k]
    have k2 : natOps.mux 1 (natOps.eq m (natOps.lit W 0)) (natOps.eq err (natOps.lit W 0)) (natOps.lit 1 0) = 0 := by
      by_cases d : m = 0
      · have : err ≠ 0 := fun g => c ⟨d, g⟩
        simp [natOps, d, this]
      · simp [natOps, d]
    rw [k1, k2] at h4
    have k3 : ∀ u : ℕ, or1 natOps u 1 = 1 := fun u => by by_cases g : u = 0 <;> simp [or1, natOps, g]
    have k4 : ∀ v : ℕ, or1 natOps 1 v = 1 := fun v => by simp [or1, natOps]
    rw [k3, k3, k4] at h4
    simp [natOps] at h4

theorem finishS_value {W cb J q x ew off B : ℕ} {sg : ℤ} (z : SizesOut W cb J q x ew off B sg) {s m e err big : ℕ} (he : e ≤ B) (hm : m < 2 ^ (W - 1)) (b : ℤ) {S : ℝ}
    (hS : big = 0 → |val b ⟨s, m, e⟩ - S| ≤ err * 2 ^ ((e : ℤ) + b)) {s' ex f : ℕ}
    (h : finishS natOps W cb J q x ew off s m e err big = [s', ex, f, 0]) : CorrectS q x (sg - ((W : ℤ) - 1) - b) S s' ex f := by
  have hm : m + err < 2 ^ W := by
    have w2 : 2 ^ W = 2 ^ (W - 1) * 2 := by rw [← pow_succ]; congr 1; have := z.hqW; omega
    rcases finishS_lt h with ⟨u, v⟩ | u <;> omega
  obtain ⟨h1, h2, h3⟩ := finishS_sound z.hq z.hqW z.hW z.hJ z.hJW z.hcb z.hcb' z.hx z.hxe z.hew hm z.hoff z.hoff' (by have := z.lo; omega) (by have := z.up; omega) s' ex f h
  have hS := hS h2
  have P : (0:ℝ) < 2 ^ ((e : ℤ) + b) := by positivity
  subst h1
  rcases h3 with ⟨m0, e0, x0, f0⟩ | h3
  · left; subst m0; subst e0
    refine ⟨?_, x0, f0⟩
    simp [val] at hS; exact hS
  · have key : ∀ y : ℝ, ((m:ℝ) - err) * 2 ^ ((e : ℤ) + b) ≤ y → y ≤ ((m:ℝ) + err) * 2 ^ ((e : ℤ) + b) → 0 < y ∧ IsBfS q x (sg - ((W : ℤ) - 1) - b) y ex f := by
      intro y a c
      have r := (h3 (y / 2 ^ ((e : ℤ) + b)) (by rwa [le_div_iff₀ P]) (by rwa [div_le_iff₀ P])).scale ((e : ℤ) + b)
      rw [div_mul_cancel₀ _ P.ne', show (e : ℤ) + sg - ((W : ℤ) - 1) - ((e : ℤ) + b) = sg - ((W : ℤ) - 1) - b by ring] at r
      exact ⟨r.1, r⟩
    right
    rw [abs_le] at hS
    by_cases c : s' = 0
    · have v : val b ⟨s', m, e⟩ = m * 2 ^ ((e : ℤ) + b) := by simp [val, c]
      rw [v] at hS
      obtain ⟨k1, k2⟩ := key S (by nlinarith [hS.2]) (by nlinarith [hS.1])
      exact ⟨k1.ne', by simp [c, k1], by rwa [abs_of_pos k1]⟩
    · have v : val b ⟨s', m, e⟩ = -(m * 2 ^ ((e : ℤ) + b)) := by simp [val, c]
      rw [v] at hS
      obtain ⟨k1, k2⟩ := key (-S) (by nlinarith [hS.1]) (by nlinarith [hS.2])
      have k3 : S < 0 := by linarith
      exact ⟨k3.ne, by simp [c]; linarith, by rwa [abs_of_neg k3]⟩

/-- **Scale-only-up unit with the output circuit for subnormal results.** The register may start with any exponent `R0` (the reset value). -/
theorem outputS_up {w c ew eb J n E L kb q x cb J' off R0 : ℕ} {sg : ℤ} (z : SizesUp w c ew eb J n E L) (zo : SizesOut (w + 1) cb J' q x ew off (E + L + 1) sg) (b : ℤ)
    (hR0 : R0 ≤ E + L + 1)
    (l : List (Fin n → Num ℕ)) (hl : l.length * n ≤ 2 ^ L) (ht : ∀ t ∈ l, ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E) (hK : l.length * (n + 2) < 2 ^ w) {s ex f : ℕ}
    (h : outputS natOps w ew kb q x cb J' off (regIn (runUp w c ew eb J l ⟨0, 0, R0, 0⟩) fun _ => l.length * (n + 2)) = [s, ex, f, 0]) :
    CorrectS q x (sg - w - b) (l.map fun t => ∑ i, val b (t i)).sum s ex f := by
  have g0 : GoodUp w n E L b 0 0 0 ⟨0, 0, R0, 0⟩ := by
    refine ⟨by simp, hR0, ?_, ?_, ?_⟩ <;> simp [Acc.num, val]
  have g := runUp_good z b l g0 (by simpa using hl) ht
  rw [zero_add, zero_add, zero_add] at g
  set r := runUp w c ew eb J l ⟨0, 0, R0, 0⟩ with hr
  have w2 : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [pow_succ]; ring
  have mm : natOps.shr (w + 1) r.m (natOps.lit 32 0) = r.m := by
    show r.m / 2 ^ (0 % 2 ^ 32) % 2 ^ (w + 1) = r.m
    rw [Nat.zero_mod, pow_zero, Nat.div_one]; exact Nat.mod_eq_of_lt (by have := g.m; omega)
  have ee : (errUp natOps (w + 1) kb (l.length * (n + 2)) r.flag).1 = if r.flag = 0 then 0 else l.length * (n + 2) := by
    by_cases k : r.flag = 0
    · simp [errUp, natOps, k]
    · simp only [errUp, natOps, k, if_false, Nat.zero_mod, pow_zero, Nat.div_one, Nat.mod_mod]; exact Nat.mod_eq_of_lt (by omega)
  have := finishS_value zo (s := r.s) (m := r.m) (e := r.e) (err := if r.flag = 0 then 0 else l.length * (n + 2)) (big := (errUp natOps (w + 1) kb (l.length * (n + 2)) r.flag).2)
    g.e (by simpa using g.m) b (S := (l.map fun t => ∑ i, val b (t i)).sum) (fun _ => by
      by_cases k : r.flag = 0
      · have := g.exact k
        rw [if_pos k]; simp only [Acc.num] at this; rw [this]; simp
      · rw [if_neg k]; have := g.near; simp only [Acc.num] at this; push_cast; rw [mul_assoc]; exact this) (s' := s) (ex := ex) (f := f) (by
      rw [← h, ← ee]; unfold outputS; simp only [regIn]; simp [mm])
  convert this using 1; push_cast; ring

/-! ## bf16, from the stored inputs to the printed answer -/

/-- Sign, exponent field and fraction of a finite bf16 number: any normal or subnormal number, or zero. Field 255 (infinity, NaN) is excluded. -/
def Finite16 (u : ℕ × ℕ × ℕ) : Prop := u.1 < 2 ∧ u.2.1 ≤ 254 ∧ u.2.2 < 128
noncomputable def bf16 (u : ℕ × ℕ × ℕ) : ℝ := stored 8 (-134) u.1 u.2.1 u.2.2
def operand16 (u : ℕ × ℕ × ℕ) : Num ℕ := operand natOps 8 8 u.1 u.2.1 u.2.2
/-- What the unit adds for one pair of stored inputs. -/
def term16 (w : ℕ) (u : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Num ℕ := place natOps w 16 (prod natOps 8 8 (operand16 u.1) (operand16 u.2))

theorem SizesOut.mono {W cb J q x ew off B B' : ℕ} {sg : ℤ} (z : SizesOut W cb J q x ew off B sg) (h : B' ≤ B) : SizesOut W cb J q x ew off B' sg :=
  ⟨z.hq, z.hqW, z.hW, z.hJ, z.hJW, z.hcb, z.hcb', z.hx, z.hxe, z.hew, z.hoff, z.hoff', z.lo, by have := z.up; omega⟩

theorem term16_val {w : ℕ} (h1 : 16 ≤ w) (h2 : w < 2 ^ 32) {u : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)} (h : Finite16 u.1 ∧ Finite16 u.2) :
    val (-268 - ((w : ℤ) - 16)) (term16 w u) = bf16 u.1 * bf16 u.2 ∧ (term16 w u).m < 2 ^ w ∧ (term16 w u).e ≤ 508 := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := h
  obtain ⟨v1, m1, e1, x1, s1⟩ := operand_val (p := 8) (x := 8) (s := u.1.1) (by norm_num) (by norm_num) a3 (by omega : u.1.2.1 < 2 ^ 8) (-134)
  obtain ⟨v2, m2, e2, x2, s2⟩ := operand_val (p := 8) (x := 8) (s := u.2.1) (by norm_num) (by norm_num) b3 (by omega : u.2.2.1 < 2 ^ 8) (-134)
  obtain ⟨p1, p2, p3⟩ := prod_val (p := 8) (x := 8) (u := operand16 u.1) (v := operand16 u.2) m1 m2 x1 x2 (by unfold operand16; omega) (by unfold operand16; omega) (-134)
  have pl := place_val (w := w) (mw := 16) h1 h2 (x := prod natOps 8 8 (operand16 u.1) (operand16 u.2)) p2 (-268)
  have ee : (term16 w u).e = ((operand16 u.1).e + (operand16 u.2).e) % 2 ^ 9 := rfl
  refine ⟨?_, pl.2, ?_⟩
  · have q : val (-268 - ((w : ℤ) - 16)) (term16 w u) = val (-268) (prod natOps 8 8 (operand16 u.1) (operand16 u.2)) := by
      have := pl.1; push_cast at this; exact this
    rw [q, show (-268 : ℤ) = 2 * (-134) by norm_num, p1]
    unfold operand16 bf16; rw [v1, v2]
  · rw [ee]
    have e1 : (operand16 u.1).e ≤ 254 := by unfold operand16; omega
    have e2 : (operand16 u.2).e ≤ 254 := by unfold operand16; omega
    exact (Nat.mod_le _ _).trans (by omega)

theorem sum16 {w : ℕ} (h1 : 16 ≤ w) (h2 : w < 2 ^ 32) (l : List (Fin 8 → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) (h : ∀ t ∈ l, ∀ i, Finite16 (t i).1 ∧ Finite16 (t i).2) :
    ((l.map fun t i => term16 w (t i)).map fun t => ∑ i, val (-268 - ((w : ℤ) - 16)) (t i)).sum = (l.map fun t => ∑ i, bf16 (t i).1 * bf16 (t i).2).sum := by
  rw [List.map_map]; congr 1
  exact List.map_congr_left fun t ht => Finset.sum_congr rfl fun i _ => (term16_val h1 h2 (h t ht i)).1

/-- **bf16 in, bf16 out, subnormal inputs allowed.** Unit whose scale only moves up, 8 products per step, windows 30 to 40, up to `2^20` products, inputs finite.
If "not sure" is off, the printed number is the exact sum of products rounded once, half to even. (With this output circuit results below the normal range are never decided.) -/
theorem bf16_answer {w : ℕ} (h1 : 30 ≤ w) (h2 : w ≤ 40) (l : List (Fin 8 → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) (hl : l.length * 8 ≤ 2 ^ 20)
    (h : ∀ t ∈ l, ∀ i, Finite16 (t i).1 ∧ Finite16 (t i).2) {s ex f : ℕ}
    (r : output natOps "up" w 10 21 8 8 6 5 3971 (regIn (runUp w 4 10 3 2 (l.map fun t i => term16 w (t i)) Acc.zero) fun _ => l.length * 10) = [s, ex, f, 0]) :
    Correct 8 8 127 (l.map fun t => ∑ i, bf16 (t i).1 * bf16 (t i).2).sum s ex f := by
  have w32 : w < 2 ^ 32 := by omega
  have big : l.length * 10 < 2 ^ w := lt_of_lt_of_le (by omega : l.length * 10 < 2 ^ 30) (Nat.pow_le_pow_right (by norm_num) h1)
  have := output_up (bf16_sizesUp (by omega) h2) (bf16_out h1 h2 |>.mono (by norm_num)) (-268 - ((w : ℤ) - 16)) (l.map fun t i => term16 w (t i)) (by simpa using hl) (by
    intro t ht i
    obtain ⟨t', q, rfl⟩ := List.mem_map.1 ht
    exact (term16_val (by omega) w32 (h t' q i)).2) (by simpa using big) (s := s) (ex := ex) (f := f) (kb := 21) (by simpa using r)
  rw [sum16 (by omega) w32 l h] at this
  convert this using 1; ring

/-- **The same with the output circuit for subnormal results**: then the printed number is the exact sum rounded once to bf16 with its subnormal numbers.
The register starts with exponent `R0`; with 126 the test for a register below the normal range never fires. -/
theorem bf16_answerS {w R0 : ℕ} (h1 : 30 ≤ w) (h2 : w ≤ 40) (hR0 : R0 ≤ 529) (l : List (Fin 8 → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) (hl : l.length * 8 ≤ 2 ^ 20)
    (h : ∀ t ∈ l, ∀ i, Finite16 (t i).1 ∧ Finite16 (t i).2) {s ex f : ℕ}
    (r : outputS natOps w 10 21 8 8 6 5 3971 (regIn (runUp w 4 10 3 2 (l.map fun t i => term16 w (t i)) ⟨0, 0, R0, 0⟩) fun _ => l.length * 10) = [s, ex, f, 0]) :
    CorrectS 8 8 127 (l.map fun t => ∑ i, bf16 (t i).1 * bf16 (t i).2).sum s ex f := by
  have w32 : w < 2 ^ 32 := by omega
  have big : l.length * 10 < 2 ^ w := lt_of_lt_of_le (by omega : l.length * 10 < 2 ^ 30) (Nat.pow_le_pow_right (by norm_num) h1)
  have := outputS_up (bf16_sizesUp (by omega) h2) (bf16_out h1 h2 |>.mono (by norm_num)) (-268 - ((w : ℤ) - 16)) (by simpa using hR0) (l.map fun t i => term16 w (t i)) (by simpa using hl) (by
    intro t ht i
    obtain ⟨t', q, rfl⟩ := List.mem_map.1 ht
    exact (term16_val (by omega) w32 (h t' q i)).2) (by simpa using big) (s := s) (ex := ex) (f := f) (kb := 21) (by simpa using r)
  rw [sum16 (by omega) w32 l h] at this
  convert this using 1; ring

end KC.Hw

#print axioms KC.Hw.operand_val
#print axioms KC.Hw.finishS_sound
#print axioms KC.Hw.outputS_up
#print axioms KC.Hw.bf16_answer
#print axioms KC.Hw.bf16_answerS
