import KC.Passes

/-!
# A unit whose scale only moves up

Version 1.0 moves the sum back to the top of the window after every step, so its exponent can fall again, and software has to supply a
number `H` for the error bound. Here the exponent in the register never falls. It is then the largest scale the unit has used, and the
error bound can be read from the register itself: nothing is supplied from outside, no second exponent is stored, and the shifter to the
left disappears; only the carries, at most `c` bits, are shifted back in. The price is a grid that stays coarse after a cancellation.
Not part of version 1.0.
-/

namespace KC.Hw

/-! ## A block on a scale that is given -/
section
variable {β : Type} (o : Ops β) (g : Cfg) {n : ℕ} (T : β) (t : Fin n → Num β)
def distAt (i : Fin n) : β := o.sub g.ew T (ex o g t i)
def keptAt (i : Fin n) : β := o.shr g.w (wide o g t i) (distAt o g T t i)
def lostAt (i : Fin n) : β :=
  orAll o fun k : Fin g.w => o.mux 1 (o.shr 1 (wide o g t i) (o.lit 32 k)) (o.lt (o.lit 32 k) (distAt o g T t i)) (o.lit 1 0)
def posAt : β := fold n (fun i => o.mux g.w (t i).s (o.lit g.w 0) (keptAt o g T t i)) (o.add (g.w + g.c)) (o.lit (g.w + g.c) 0)
def negAt : β := fold n (fun i => o.mux g.w (t i).s (keptAt o g T t i) (o.lit g.w 0)) (o.add (g.w + g.c)) (o.lit (g.w + g.c) 0)
def blockAt : Out β where
  neg := o.lt (posAt o g T t) (negAt o g T t)
  mag := o.mux (g.w + g.c) (o.lt (posAt o g T t) (negAt o g T t)) (o.sub (g.w + g.c) (negAt o g T t) (posAt o g T t)) (o.sub (g.w + g.c) (posAt o g T t) (negAt o g T t))
  exp := T
  lostPos := orAll o fun i => o.mux 1 (t i).s (o.lit 1 0) (lostAt o g T t i)
  lostNeg := orAll o fun i => o.mux 1 (t i).s (lostAt o g T t i) (o.lit 1 0)

/-- One step: the scale is the larger of the old exponent and those of the products. The sum is shifted right by at most `c`
(`renorm` counting down from `c` to 0) and the exponent grows by that amount. -/
def upStep (w c ew eb J : ℕ) (a : Acc β) (t : Fin n → Num β) : Acc β :=
  let g : Cfg := ⟨w, ew, w, c⟩
  let r := blockAt o g (o.max ew (top o g t) a.e) (Fin.cons a.num t : Fin (n + 1) → Num β)
  let z := renorm o w c eb J r.mag (o.lit eb 0)
  ⟨r.neg, z.1, o.add ew r.exp z.2.1, or1 o a.flag (or1 o (or1 o r.lostPos r.lostNeg) z.2.2)⟩
end

section
variable {g : Cfg} {n : ℕ} {T : ℕ} {t : Fin n → Num ℕ}

/-- The given scale fits its field and lies at or above every term. -/
def Above (g : Cfg) (T : ℕ) {n : ℕ} (t : Fin n → Num ℕ) : Prop := T < 2 ^ g.ew ∧ ∀ i, ex natOps g t i ≤ T

theorem dist_eqAt (h : Fits g t) (u : Above g T t) (i : Fin n) : distAt natOps g T t i = T - ex natOps g t i := by
  obtain ⟨h1, h2⟩ := u
  have h2 := h2 i
  have h3 := ex_lt h i
  unfold distAt
  simp only [natOps] at *
  rw [Nat.mod_eq_of_lt h3]
  have e : ∀ a b k : ℕ, b ≤ a → a < k → (a + (k - b)) % k = a - b := fun a b k hb ha => by
    rw [show a + (k - b) = (a - b) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  exact e _ _ _ h2 h1

theorem kept_eqAt (h : Fits g t) (u : Above g T t) (i : Fin n) :
    keptAt natOps g T t i = (t i).m * 2 ^ (g.w - g.mw) / 2 ^ (T - ex natOps g t i) := by
  obtain ⟨h1, h2⟩ := wide_eq h i
  have : keptAt natOps g T t i = wide natOps g t i / 2 ^ distAt natOps g T t i % 2 ^ g.w := rfl
  rw [this, h1, dist_eqAt h u]
  exact Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt h2)

theorem kept_ltAt (h : Fits g t) (u : Above g T t) (i : Fin n) : keptAt natOps g T t i < 2 ^ g.w := by
  rw [kept_eqAt h u]; exact (Nat.div_le_self _ _).trans_lt (wide_eq h i).2

theorem lost_ltAt (_h : Fits g t) (i : Fin n) : lostAt natOps g T t i < 2 := by
  unfold lostAt orAll fold
  cases List.finRange g.w with
  | nil => show 0 % 2 ^ 1 < 2; norm_num
  | cons _ _ => exact Nat.mod_lt _ (by norm_num)

theorem lost_iffAt (h : Fits g t) (u : Above g T t) (i : Fin n) : lostAt natOps g T t i ≠ 0 ↔
    keptAt natOps g T t i * 2 ^ (T - ex natOps g t i) ≠ (t i).m * 2 ^ (g.w - g.mw) := by
  set A := (t i).m * 2 ^ (g.w - g.mw) with hA
  set d := T - ex natOps g t i with hd
  have hw := (wide_eq h i).1
  have lA : A < 2 ^ g.w := (wide_eq h i).2
  have bit : ∀ k : Fin g.w, natOps.mux 1 (natOps.shr 1 (wide natOps g t i) (natOps.lit 32 k))
      (natOps.lt (natOps.lit 32 k) (distAt natOps g T t i)) (natOps.lit 1 0) ≠ 0 ↔ A / 2 ^ (k : ℕ) % 2 = 1 ∧ (k : ℕ) < d := by
    intro k
    have k32 : (k : ℕ) % 2 ^ 32 = k := Nat.mod_eq_of_lt (k.2.trans h.small)
    have e : natOps.mux 1 (natOps.shr 1 (wide natOps g t i) (natOps.lit 32 k)) (natOps.lt (natOps.lit 32 k) (distAt natOps g T t i))
        (natOps.lit 1 0) = (if A / 2 ^ (k : ℕ) % 2 = 0 then 0 else if (k : ℕ) < d then 1 else 0) % 2 := by
      show (if wide natOps g t i / 2 ^ ((k : ℕ) % 2 ^ 32) % 2 ^ 1 = 0 then 0 % 2 ^ 1 else
        if (k : ℕ) % 2 ^ 32 < distAt natOps g T t i then 1 else 0) % 2 ^ 1 = _
      rw [k32, hw, dist_eqAt h u, pow_one]
    rw [e]
    have two : A / 2 ^ (k : ℕ) % 2 = 0 ∨ A / 2 ^ (k : ℕ) % 2 = 1 := by omega
    rcases two with q | q <;> by_cases c : (k : ℕ) < d <;> simp [q, c]
  have l : lostAt natOps g T t i ≠ 0 ↔ ∃ k < d, A / 2 ^ k % 2 = 1 := by
    unfold lostAt
    rw [orAll_ne]
    constructor
    · rintro ⟨k, hk⟩; have := (bit k).mp hk; exact ⟨k, this.2, this.1⟩
    · rintro ⟨k, hk, hb⟩
      have kw : k < g.w := by
        by_contra q
        have : A / 2 ^ k = 0 := Nat.div_eq_of_lt (lA.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
        rw [this] at hb; exact absurd hb (by norm_num)
      exact ⟨⟨k, kw⟩, (bit ⟨k, kw⟩).mpr ⟨hb, hk⟩⟩
  rw [l, ← mod_ne_iff, kept_eqAt h u, ← hA, ← hd]
  have := Nat.div_add_mod A (2 ^ d)
  rw [mul_comm] at this
  constructor <;> intro x y <;> apply x <;> omega

/-- As `kept_cut`. **Each aligned term is the mathematical cut of the product.** -/
theorem kept_cutAt (h : Fits g t) (u : Above g T t) (b : ℤ) (i : Fin n) :
    cutZero (ulp b g (T)) (val b (t i)) =
      (if (t i).s = 0 then 1 else -1) * (keptAt natOps g T t i * ulp b g (T)) ∧
    (cutZero (ulp b g (T)) (val b (t i)) ≠ val b (t i) ↔ lostAt natOps g T t i ≠ 0) := by
  set q := ulp b g (T) with hq
  have qp : 0 < q := by rw [hq]; unfold ulp; positivity
  set D := 2 ^ (T - ex natOps g t i) with hD
  set A := (t i).m * 2 ^ (g.w - g.mw) with hA
  set k := keptAt natOps g T t i with hk
  have Dp : 0 < D := by rw [hD]; positivity
  have kA : k = A / D := kept_eqAt h u i
  -- magnitude of the term in window steps
  have mag : ((t i).m : ℝ) * 2 ^ (((t i).e : ℤ) + b) = (A : ℝ) / D * q := by
    by_cases z : (t i).m = 0
    · simp [hA, z]
    · have ee : ex natOps g t i = (t i).e := by rw [ex_eq h, if_neg z]
      have le := u.2 i
      rw [ee] at le
      have hw := h.w
      rw [hA, hD, ee, hq]; unfold ulp
      push_cast
      rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_assoc, mul_assoc]
      congr 1
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
      congr 1
      push_cast [Nat.cast_sub le, Nat.cast_sub hw]; ring
  have fl : ⌊(A : ℝ) / D * q / q⌋ = (k : ℤ) := by
    rw [mul_div_assoc, div_self qp.ne', mul_one, Int.floor_eq_iff]
    have dr : (0:ℝ) < D := by exact_mod_cast Dp
    have h1 : k * D ≤ A := by rw [kA]; exact Nat.div_mul_le_self _ _
    have h2 : A < (k + 1) * D := by
      rw [kA]; have := Nat.div_add_mod A D; have := Nat.mod_lt A Dp; nlinarith
    constructor
    · rw [le_div_iff₀ dr]; exact_mod_cast h1
    · rw [div_lt_iff₀ dr]; exact_mod_cast h2
  have np : (0:ℝ) ≤ (A : ℝ) / D * q := by positivity
  have cp : cutZero q ((A : ℝ) / D * q) = k * q := by
    unfold cutZero; rw [if_pos np, fl]; simp
  have ne : ((k : ℝ) * q ≠ (A : ℝ) / D * q) ↔ lostAt natOps g T t i ≠ 0 := by
    rw [lost_iffAt h u i, ← hk, ← hD, ← hA]
    have dr : (D : ℝ) ≠ 0 := by exact_mod_cast Dp.ne'
    rw [not_iff_not, mul_left_inj' qp.ne', eq_div_iff dr]
    exact_mod_cast Iff.rfl
  unfold val
  rw [mag]
  by_cases s : (t i).s = 0
  · simp only [s, if_true, one_mul]; exact ⟨cp, by rw [cp]; exact ne⟩
  · simp only [s, if_false, neg_one_mul]
    rw [cutZero_neg qp, cp]
    exact ⟨rfl, by rw [← ne]; simp only [ne_eq, neg_inj]⟩

/-- **The output is the exact sum of the cut products.** -/
theorem out_eqAt (h : Fits g t) (u : Above g T t) (b : ℤ) :
    out b g (blockAt natOps g T t) = ∑ i, cutZero (ulp b g (T)) (val b (t i)) := by
  set q := ulp b g (T) with hq
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp [out, blockAt, posAt, negAt, fold, natOps]
  have z : natOps.lit (g.w + g.c) 0 = 0 := by simp [natOps]
  have zw : natOps.lit g.w 0 = 0 := by simp [natOps]
  have fp : ∀ i, natOps.mux g.w (t i).s (natOps.lit g.w 0) (keptAt natOps g T t i) = if (t i).s = 0 then keptAt natOps g T t i else 0 := fun i => by
    rw [zw]; have := kept_ltAt h u i; by_cases s : (t i).s = 0
    · simp only [natOps, s, if_true]; exact Nat.mod_eq_of_lt this
    · simp [natOps, s]
  have fn : ∀ i, natOps.mux g.w (t i).s (keptAt natOps g T t i) (natOps.lit g.w 0) = if (t i).s = 0 then 0 else keptAt natOps g T t i := fun i => by
    rw [zw]; have := kept_ltAt h u i; by_cases s : (t i).s = 0
    · simp [natOps, s]
    · simp only [natOps, s, if_false]; exact Nat.mod_eq_of_lt this
  have hp := (fold_add h.n (fun i => if (t i).s = 0 then keptAt natOps g T t i else 0) (fun i => by
    show (if (t i).s = 0 then keptAt natOps g T t i else 0) < _
    split_ifs
    · exact kept_ltAt h u i
    · positivity)).resolve_right h0.ne'
  have hn := (fold_add h.n (fun i => if (t i).s = 0 then 0 else keptAt natOps g T t i) (fun i => by
    show (if (t i).s = 0 then 0 else keptAt natOps g T t i) < _
    split_ifs
    · positivity
    · exact kept_ltAt h u i)).resolve_right h0.ne'
  have eP : posAt natOps g T t = ∑ i, if (t i).s = 0 then keptAt natOps g T t i else 0 := by
    unfold posAt; simp only [fp, z]; exact hp.1
  have eN : negAt natOps g T t = ∑ i, if (t i).s = 0 then 0 else keptAt natOps g T t i := by
    unfold negAt; simp only [fn, z]; exact hn.1
  have lP : posAt natOps g T t < 2 ^ (g.w + g.c) := by rw [eP]; exact hp.2
  have lN : negAt natOps g T t < 2 ^ (g.w + g.c) := by rw [eN]; exact hn.2
  have sb : ∀ a b k : ℕ, b ≤ a → a < k → (a + (k - b % k)) % k = a - b := fun a b k hb ha => by
    rw [Nat.mod_eq_of_lt (hb.trans_lt ha), show a + (k - b) = (a - b) + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have o1 : out b g (blockAt natOps g T t) = (((posAt natOps g T t : ℕ) : ℝ) - ((negAt natOps g T t : ℕ) : ℝ)) * q := by
    have ee : (blockAt natOps g T t).exp = T := rfl
    unfold out; rw [ee, ← hq]
    by_cases c : posAt natOps g T t < negAt natOps g T t
    · have n1 : (blockAt natOps g T t).neg = 1 := by
        show (if posAt natOps g T t < negAt natOps g T t then 1 else 0) = 1; rw [if_pos c]
      have m1 : (blockAt natOps g T t).mag = negAt natOps g T t - posAt natOps g T t := by
        have l : natOps.lt (posAt natOps g T t) (negAt natOps g T t) ≠ 0 := by
          show (if posAt natOps g T t < negAt natOps g T t then 1 else 0) ≠ 0; rw [if_pos c]; norm_num
        refine (mux_ne _ _ _ _ l).trans ?_
        show ((negAt natOps g T t + (2 ^ (g.w + g.c) - posAt natOps g T t % 2 ^ (g.w + g.c))) % 2 ^ (g.w + g.c)) % _ = _
        rw [sb _ _ _ c.le lN]; exact Nat.mod_eq_of_lt (by omega)
      rw [n1, m1, if_neg one_ne_zero, Nat.cast_sub c.le]; ring
    · have c' := not_lt.mp c
      have n1 : (blockAt natOps g T t).neg = 0 := by
        show (if posAt natOps g T t < negAt natOps g T t then 1 else 0) = 0; rw [if_neg c]
      have m1 : (blockAt natOps g T t).mag = posAt natOps g T t - negAt natOps g T t := by
        have l : natOps.lt (posAt natOps g T t) (negAt natOps g T t) = 0 := by
          show (if posAt natOps g T t < negAt natOps g T t then 1 else 0) = 0; rw [if_neg c]
        refine (mux_eq _ _ _ _ l).trans ?_
        show ((posAt natOps g T t + (2 ^ (g.w + g.c) - negAt natOps g T t % 2 ^ (g.w + g.c))) % 2 ^ (g.w + g.c)) % _ = _
        rw [sb _ _ _ c' lP]; exact Nat.mod_eq_of_lt (by omega)
      rw [n1, m1, if_pos rfl, Nat.cast_sub c']; ring
  rw [o1, eP, eN]; push_cast
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(kept_cutAt h u b i).1, ← hq]
  by_cases s : (t i).s = 0 <;> simp [s]

/-- **The flags keep their promise**: this is the assumption of `flags_never_wrong`, now proved for the circuit. -/
theorem flags_okAt (h : Fits g t) (u : Above g T t) (b : ℤ) :
    ((∃ i, 0 < val b (t i) ∧ cutZero (ulp b g (T)) (val b (t i)) ≠ val b (t i)) →
      (blockAt natOps g T t).lostPos ≠ 0) ∧
    ((∃ i, val b (t i) < 0 ∧ cutZero (ulp b g (T)) (val b (t i)) ≠ val b (t i)) →
      (blockAt natOps g T t).lostNeg ≠ 0) := by
  have l1 : ∀ i, lostAt natOps g T t i ≠ 0 → lostAt natOps g T t i = 1 := fun i hi => by
    have := lost_ltAt (T := T) h i; omega
  constructor
  · rintro ⟨i, hp, hc⟩
    have s := (val_sign b (t i)).1 hp
    have l := (kept_cutAt h u b i).2.mp hc
    refine (orAll_ne _).mpr ⟨i, ?_⟩
    show (if (t i).s = 0 then lostAt natOps g T t i else natOps.lit 1 0) % 2 ^ 1 ≠ 0
    rw [if_pos s, l1 i l]; norm_num
  · rintro ⟨i, hp, hc⟩
    have s := (val_sign b (t i)).2 hp
    have l := (kept_cutAt h u b i).2.mp hc
    refine (orAll_ne _).mpr ⟨i, ?_⟩
    show (if (t i).s = 0 then natOps.lit 1 0 else lostAt natOps g T t i) % 2 ^ 1 ≠ 0
    rw [if_neg s, l1 i l]; norm_num

end

/-! ## The whole unit -/

structure SizesUp (w c ew eb J n E L : ℕ) : Prop where
  w1 : 1 ≤ w
  small : w + c < 2 ^ 32
  terms : n + 1 ≤ 2 ^ c
  cJ : c < 2 * 2 ^ J
  jeb : 2 ^ J < 2 ^ eb
  j32 : J < 32
  ceb : c < 2 ^ eb
  room : E + L + 1 + 2 ^ eb ≤ 2 ^ ew

theorem stage_zero {W ew j e : ℕ} (hW : 1 ≤ W) (hj : 2 ^ j < 2 ^ ew) (he : e < 2 ^ ew) (h2 : e < 2 * 2 ^ j) :
    ∃ e' < 2 ^ j, stage natOps W ew j (0, e) = (0, e') := by
  set k := 2 ^ j with hk
  have k1 : 1 ≤ k := Nat.one_le_two_pow
  have W0 : 2 ^ (W - k) < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have l1 : natOps.lt 0 (natOps.lit W (2 ^ (W - k))) = 1 := by
    show (if 0 < 2 ^ (W - k) % 2 ^ W then 1 else 0) = 1
    have x : 0 < 2 ^ (W - k) % 2 ^ W := by rw [Nat.mod_eq_of_lt W0]; positivity
    exact if_pos x
  by_cases c : k ≤ e
  · refine ⟨e - k, by omega, ?_⟩
    have l2 : natOps.lt e (natOps.lit ew k) = 0 := by
      show (if e < k % 2 ^ ew then 1 else 0) = 0
      rw [Nat.mod_eq_of_lt hj, if_neg (by omega)]
    have g1 : natOps.mux 1 (natOps.lt 0 (natOps.lit W (2 ^ (W - k)))) (natOps.eq (natOps.lt e (natOps.lit ew k)) (natOps.lit 1 0))
        (natOps.lit 1 0) = 1 := by rw [l1, l2]; rfl
    unfold stage; simp only [← hk]; rw [g1]
    refine Prod.ext ?_ ?_
    · show ((0 * 2 ^ (k % 2 ^ 32)) % 2 ^ W) % 2 ^ W = 0
      simp
    · show ((e + (2 ^ ew - k % 2 ^ ew % 2 ^ ew)) % 2 ^ ew) % 2 ^ ew = _
      rw [Nat.mod_mod, Nat.mod_mod, Nat.mod_eq_of_lt hj, show e + (2 ^ ew - k) = (e - k) + 2 ^ ew by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · refine ⟨e, by omega, ?_⟩
    have l2 : natOps.lt e (natOps.lit ew k) = 1 := by
      show (if e < k % 2 ^ ew then 1 else 0) = 1
      rw [Nat.mod_eq_of_lt hj, if_pos (by omega)]
    have g0 : natOps.mux 1 (natOps.lt 0 (natOps.lit W (2 ^ (W - k)))) (natOps.eq (natOps.lt e (natOps.lit ew k)) (natOps.lit 1 0))
        (natOps.lit 1 0) = 0 := by rw [l1, l2]; rfl
    unfold stage; simp only [← hk]; rw [g0]
    exact Prod.ext (Nat.mod_eq_of_lt (by positivity)) (Nat.mod_eq_of_lt he)

theorem stages_zero {W ew : ℕ} (hW : 1 ≤ W) : ∀ (j e : ℕ), 2 ^ j < 2 ^ ew → e < 2 ^ ew → e < 2 * 2 ^ j →
    (stages natOps W ew j (0, e)).2 = 0 := by
  intro j
  induction j with
  | zero =>
    intro e hj he h2
    obtain ⟨e', h, q⟩ := stage_zero hW hj he h2
    show (stage natOps W ew 0 (0, e)).2 = 0
    rw [q]; have : e' < 2 ^ 0 := h; simpa using this
  | succ j ih =>
    intro e hj he h2
    obtain ⟨e', h, q⟩ := stage_zero hW hj he h2
    show (stages natOps W ew j (stage natOps W ew (j + 1) (0, e))).2 = 0
    rw [q]
    exact ih e' ((Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)).trans hj) (h.trans hj) (by rw [pow_succ] at h; omega)

theorem renorm_up {w c ew eb J n E L : ℕ} (z : SizesUp w c ew eb J n E L) {mag : ℕ} (hm : mag < 2 ^ (w + c)) :
    let r := renorm natOps w c eb J mag (natOps.lit eb 0)
    r.1 < 2 ^ w ∧ r.2.1 < 2 ^ eb ∧ (r.2.1 = 0 ∨ 2 ^ (w - 1) ≤ r.1) ∧
      r.1 * 2 ^ r.2.1 ≤ mag ∧ mag < r.1 * 2 ^ r.2.1 + 2 ^ r.2.1 ∧ (r.2.2 = 0 → r.1 * 2 ^ r.2.1 = mag) ∧ r.2.2 < 2 := by
  intro r
  have c32 : c % 2 ^ 32 = c := Nat.mod_eq_of_lt (by have := z.small; omega)
  have ce : natOps.add eb (natOps.lit eb 0) (natOps.lit eb c) = c := by
    show (0 % 2 ^ eb + c % 2 ^ eb) % 2 ^ eb = _
    rw [Nat.zero_mod, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt z.ceb]
  have start : Near (w + c) (2 * 2 ^ J) (mag, c) := Or.inr (Or.inl z.cJ)
  obtain ⟨a1, a2, a3, a4⟩ := stages_ok (W := w + c) (ew := eb) (by have := z.w1; omega) J z.jeb z.j32 (mag, c) hm z.ceb start
  set v := (stages natOps (w + c) eb J (mag, c)).1 with hv
  set f := (stages natOps (w + c) eb J (mag, c)).2 with hf
  have hdiv : v / 2 ^ c < 2 ^ w := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact a1
  have r1 : r.1 = v / 2 ^ c := by
    show ((stages natOps (w + c) eb J (mag, natOps.add eb (natOps.lit eb 0) (natOps.lit eb c))).1 / 2 ^ (c % 2 ^ 32)) % 2 ^ w = _
    rw [ce, c32, ← hv]; exact Nat.mod_eq_of_lt hdiv
  have r2 : r.2.1 = f := by
    show (stages natOps (w + c) eb J (mag, natOps.add eb (natOps.lit eb 0) (natOps.lit eb c))).2 = _
    rw [ce]
  have le : v / 2 ^ c * 2 ^ c ≤ v := Nat.div_mul_le_self _ _
  have r3 : r.2.2 = if (if v / 2 ^ c * 2 ^ c = v then 1 else 0) = 0 then 1 else 0 := by
    have : r.2.2 = if (if (r.1 * 2 ^ (c % 2 ^ 32)) % 2 ^ (w + c) =
        (stages natOps (w + c) eb J (mag, natOps.add eb (natOps.lit eb 0) (natOps.lit eb c))).1 then 1 else 0) = 0 then 1 else 0 := rfl
    rw [this, r1, ce, c32, ← hv, Nat.mod_eq_of_lt (le.trans_lt a1)]
  have a4' : v * 2 ^ f = mag * 2 ^ c := a4
  have pc : 0 < 2 ^ c := by positivity
  rw [r1, r2, r3]
  refine ⟨hdiv, a2, ?_, ?_, ?_, ?_, by split_ifs <;> norm_num⟩
  · rcases a3 with q | q | q
    · left; have v0 : v = 0 := q
      rw [v0, zero_mul] at a4'
      have m0 : mag = 0 := by rcases Nat.mul_eq_zero.mp a4'.symm with x | x; exacts [x, absurd x (by positivity)]
      rw [hf, m0]; exact stages_zero (by have := z.w1; omega) J c z.jeb z.ceb z.cJ
    · left; have : f < 1 := q; omega
    · right
      rw [Nat.le_div_iff_mul_le pc, ← pow_add]
      have q' : 2 ^ (w + c - 1) ≤ v := q
      have := z.w1
      rwa [show w - 1 + c = w + c - 1 by omega]
  · refine Nat.le_of_mul_le_mul_right ?_ pc
    rw [← a4']; calc v / 2 ^ c * 2 ^ f * 2 ^ c = v / 2 ^ c * 2 ^ c * 2 ^ f := by ring
      _ ≤ v * 2 ^ f := Nat.mul_le_mul_right _ le
  · refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ c) ?_
    rw [← a4']
    have x : v < (v / 2 ^ c + 1) * 2 ^ c := by
      have := Nat.div_add_mod v (2 ^ c); have := Nat.mod_lt v pc; nlinarith
    calc v * 2 ^ f < (v / 2 ^ c + 1) * 2 ^ c * 2 ^ f := Nat.mul_lt_mul_of_pos_right x (by positivity)
      _ = (v / 2 ^ c * 2 ^ f + 2 ^ f) * 2 ^ c := by ring
  · intro h
    have h' : v / 2 ^ c * 2 ^ c = v := by by_contra q; simp [q] at h
    refine Nat.eq_of_mul_eq_mul_right pc ?_
    rw [← a4']; calc v / 2 ^ c * 2 ^ f * 2 ^ c = v / 2 ^ c * 2 ^ c * 2 ^ f := by ring
      _ = v * 2 ^ f := by rw [h']

/-- What holds after `j` steps and `k` products with exact sum `S`. -/
structure GoodUp (w n E L : ℕ) (b : ℤ) (j k : ℕ) (S : ℝ) (a : Acc ℕ) : Prop where
  m : a.m < 2 ^ w
  e : a.e ≤ E + L + 1
  size : |val 0 a.num| ≤ k * (2 ^ w * 2 ^ E)
  exact : a.flag = 0 → val b a.num = S
  near : |val b a.num - S| ≤ j * ((n + 2) * 2 ^ ((a.e : ℤ) + b))

theorem up_good {w c ew eb J n E L : ℕ} (z : SizesUp w c ew eb J n E L) {b : ℤ} {j k : ℕ} {S : ℝ} {a : Acc ℕ}
    (h : GoodUp w n E L b j k S a) (hk : k + n ≤ 2 ^ L) (t : Fin n → Num ℕ) (ht : ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E) :
    GoodUp w n E L b (j + 1) (k + n) (S + ∑ i, val b (t i)) (upStep natOps w c ew eb J a t) ∧ a.e ≤ (upStep natOps w c ew eb J a t).e := by
  set g : Cfg := ⟨w, ew, w, c⟩ with hg
  set u : Fin (n + 1) → Num ℕ := Fin.cons a.num t with hu
  have us : ∀ i, u (Fin.succ i) = t i := fun i => rfl
  have room := z.room
  have eb0 : 0 < 2 ^ eb := by positivity
  have ae : a.e < 2 ^ ew := by have := h.e; omega
  have w32 : w < 2 ^ 32 := by have := z.small; omega
  have ft : Fits g t := ⟨fun i => (ht i).1, fun i => by show (t i).e < 2 ^ ew; have := (ht i).2; omega, le_rfl, w32, by have := z.terms; show n ≤ 2 ^ c; omega⟩
  have fits : Fits g u := by
    refine ⟨?_, ?_, le_rfl, w32, z.terms⟩
    · intro i; refine Fin.cases h.m (fun i => ft.m i) i
    · intro i; refine Fin.cases ae (fun i => ft.e i) i
  have tp := top_spec ft
  have tE : top natOps g t ≤ E := by
    have z0 : natOps.lit g.ew 0 = 0 := by simp [natOps]
    have := fold_max_mem (w := g.ew) (ex natOps g t) (ex_lt ft)
    unfold top; rw [z0]
    rcases this with q | ⟨i, q⟩
    · rw [q]; exact Nat.zero_le _
    · rw [q, ex_eq ft]; split_ifs
      · exact Nat.zero_le _
      · exact (ht i).2
  set T := natOps.max ew (top natOps g t) a.e with hT
  have Te : T = max (top natOps g t) a.e := Nat.mod_eq_of_lt (Nat.max_lt.mpr ⟨tp.1, ae⟩)
  have Tle : T ≤ E + L + 1 := by rw [Te]; exact max_le (by omega) h.e
  have Ta : a.e ≤ T := by rw [Te]; exact le_max_right _ _
  have ab : Above g T u := by
    refine ⟨by show T < 2 ^ ew; omega, ?_⟩
    intro i; refine Fin.cases ?_ (fun i => ?_) i
    · rw [ex_eq fits]; split_ifs
      · exact Nat.zero_le _
      · exact Ta
    · have x : ex natOps g u (Fin.succ i) = ex natOps g t i := rfl
      rw [x, Te]; exact (tp.2 i).trans (le_max_left _ _)
  set r := blockAt natOps g T u with hr
  have rmag : r.mag < 2 ^ (w + c) := Nat.mod_lt _ (by positivity)
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := renorm_up z rmag
  set zz := renorm natOps w c eb J r.mag (natOps.lit eb 0) with hzz
  set a' := upStep natOps w c ew eb J a t with ha'
  have m' : a'.m = zz.1 := rfl
  have e' : a'.e = T + zz.2.1 := by
    show (T + zz.2.1) % 2 ^ ew = _; exact Nat.mod_eq_of_lt (by omega)
  have s' : a'.s = r.neg := rfl
  have f' : a'.flag = or1 natOps a.flag (or1 natOps (or1 natOps r.lostPos r.lostNeg) zz.2.2) := rfl
  have ulpe : ∀ b : ℤ, ulp b g T = 2 ^ ((T : ℤ) + b) := fun b => by
    unfold ulp; congr 1; show (T : ℤ) + b + (w : ℤ) - (w : ℤ) = _; ring
  have outv : ∀ b : ℤ, out b g r = (if r.neg = 0 then 1 else -1) * (r.mag * 2 ^ ((T : ℤ) + b)) := fun b => by
    have : r.exp = T := rfl
    unfold out; rw [this, ulpe]
  have vala : ∀ b : ℤ, val b a'.num = (if r.neg = 0 then 1 else -1) * (((zz.1 * 2 ^ zz.2.1 : ℕ) : ℝ) * 2 ^ ((T : ℤ) + b)) := fun b => by
    have x1 : val b a'.num = (if r.neg = 0 then 1 else -1) * (((a'.m : ℕ) : ℝ) * 2 ^ ((a'.e : ℤ) + b)) := by rw [← s']; rfl
    rw [x1, m', e']; push_cast
    rw [show (T : ℤ) + zz.2.1 + b = (zz.2.1 : ℤ) + ((T : ℤ) + b) by ring, zpow_add₀ (by norm_num) (zz.2.1 : ℤ), zpow_natCast]; ring
  have sg : |(if r.neg = 0 then (1:ℝ) else -1)| = 1 := by split_ifs <;> simp
  have sumu : ∀ b : ℤ, ∑ i, val b (u i) = val b a.num + ∑ i, val b (t i) := fun b => by rw [Fin.sum_univ_succ]; rfl
  have q0 : ∀ b : ℤ, 0 < ulp b g T := fun b => by rw [ulpe]; positivity
  -- size
  have size' : |val 0 a'.num| ≤ ((k + n : ℕ) : ℝ) * (2 ^ w * 2 ^ E) := by
    have b1 : |val 0 a'.num| ≤ |out 0 g r| := by
      have g1 : ∀ x : ℝ, |(if r.neg = 0 then (1:ℝ) else -1) * x| = |x| := fun x => by rw [abs_mul, sg, one_mul]
      rw [vala, outv, g1, g1, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast n4) (by positivity)
    have b2 : |out 0 g r| ≤ ∑ i, |val 0 (u i)| := by
      rw [out_eqAt fits ab 0]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => abs_cutZero_le (q0 0) _)
    have b3 : ∑ i, |val 0 (u i)| ≤ k * (2 ^ w * 2 ^ E) + n * (2 ^ w * 2 ^ E) := by
      rw [Fin.sum_univ_succ]
      refine add_le_add h.size ?_
      refine (Finset.sum_le_sum fun i _ => ?_ : _ ≤ ∑ _i : Fin n, ((2:ℝ) ^ w * 2 ^ E)).trans (by simp)
      rw [us, abs_val, add_zero, zpow_natCast]
      have q1 : ((t i).m : ℝ) ≤ 2 ^ w := by exact_mod_cast (ht i).1.le
      have q2 : (2:ℝ) ^ (t i).e ≤ 2 ^ E := pow_le_pow_right₀ (by norm_num) (ht i).2
      exact mul_le_mul q1 q2 (by positivity) (by positivity)
    refine (b1.trans (b2.trans b3)).trans (le_of_eq ?_)
    push_cast; ring
  refine ⟨⟨by rw [m']; exact n1, ?_, size', ?_, ?_⟩, by rw [e']; omega⟩
  · -- exponent
    rcases n3 with q | q
    · rw [e', q]; exact Tle
    · have s := size'
      have s0 : ((zz.1 : ℕ) : ℝ) * 2 ^ a'.e ≤ ((k + n : ℕ) : ℝ) * (2 ^ w * 2 ^ E) := by
        have x : |val 0 a'.num| = ((a'.m : ℕ) : ℝ) * 2 ^ a'.e := by
          rw [abs_val, add_zero, zpow_natCast]; rfl
        rw [← m', ← x]; exact s
      have s2 : zz.1 * 2 ^ a'.e ≤ (k + n) * (2 ^ w * 2 ^ E) := by exact_mod_cast s0
      have w1 := z.w1
      have e2 : 2 ^ w = 2 ^ (w - 1) * 2 := by rw [← pow_succ]; congr 1; omega
      have s3 : 2 ^ (w - 1) * 2 ^ a'.e ≤ 2 ^ (w - 1) * 2 ^ (E + L + 1) := by
        calc 2 ^ (w - 1) * 2 ^ a'.e ≤ zz.1 * 2 ^ a'.e := Nat.mul_le_mul_right _ q
          _ ≤ (k + n) * (2 ^ w * 2 ^ E) := s2
          _ ≤ 2 ^ L * (2 ^ w * 2 ^ E) := Nat.mul_le_mul_right _ hk
          _ = 2 ^ (w - 1) * 2 ^ (E + L + 1) := by rw [e2, pow_add, pow_add, pow_one]; ring
      exact (Nat.pow_le_pow_iff_right (by norm_num)).mp (Nat.le_of_mul_le_mul_left s3 (by positivity))
  · -- no flag: exact
    intro hf
    have lp2 : r.lostNeg < 2 := by
      have : ∀ l : List (Fin (n+1)), l.foldr (fun i r => natOps.mux 1 (natOps.mux 1 (u i).s (lostAt natOps g T u i) (natOps.lit 1 0)) (natOps.lit 1 1) r) (natOps.lit 1 0) < 2 := by
        intro l; cases l with
        | nil => show 0 % 2 ^ 1 < 2; norm_num
        | cons _ _ => exact Nat.mod_lt _ (by norm_num)
      exact this _
    have o1 := or1_eq r.lostPos r.lostNeg lp2
    have o2 := or1_eq (or1 natOps r.lostPos r.lostNeg) _ n7
    have o3 := or1_eq a.flag _ o2.2
    rw [f'] at hf
    obtain ⟨f1, f2⟩ := o3.1.mp hf
    obtain ⟨f3, f4⟩ := o2.1.mp f2
    obtain ⟨f5, f6⟩ := o1.1.mp f3
    have fo := flags_okAt fits ab b
    have nocut : ∀ i, cutZero (ulp b g T) (val b (u i)) = val b (u i) := by
      intro i; by_contra q
      rcases lt_trichotomy (val b (u i)) 0 with s | s | s
      · exact fo.2 ⟨i, s, q⟩ f6
      · rw [s] at q; exact q (by simp [cutZero])
      · exact fo.1 ⟨i, s, q⟩ f5
    have ov : out b g r = ∑ i, val b (u i) := by
      rw [out_eqAt fits ab b]; exact Finset.sum_congr rfl fun i _ => nocut i
    rw [vala, n6 f4, ← outv, ov, sumu, h.exact f1]
  · -- how far off
    have up1 : (2:ℝ) ^ ((T : ℤ) + b) ≤ 2 ^ ((a'.e : ℤ) + b) := zpow_le_zpow_right₀ (by norm_num) (by rw [e']; push_cast; omega)
    have up2 : (2:ℝ) ^ ((a.e : ℤ) + b) ≤ 2 ^ ((a'.e : ℤ) + b) := zpow_le_zpow_right₀ (by norm_num) (by rw [e']; push_cast; omega)
    have d1 : |out b g r - ∑ i, val b (u i)| ≤ (n + 1) * 2 ^ ((a'.e : ℤ) + b) := by
      rw [out_eqAt fits ab b, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => ((cutZero_grid.err (q0 b) _).le.trans (by rw [ulpe]; exact up1) :
        |cutZero (ulp b g T) (val b (u i)) - val b (u i)| ≤ 2 ^ ((a'.e : ℤ) + b))).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; exact le_rfl
    have d2 : |val b a'.num - out b g r| ≤ 2 ^ ((a'.e : ℤ) + b) := by
      rw [vala, outv, ← mul_sub, abs_mul, sg, one_mul, ← sub_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 ^ ((T : ℤ) + b))]
      have x : |((zz.1 * 2 ^ zz.2.1 : ℕ) : ℝ) - r.mag| ≤ 2 ^ zz.2.1 := by
        have y1 : ((zz.1 * 2 ^ zz.2.1 : ℕ) : ℝ) ≤ r.mag := by exact_mod_cast n4
        have y2 : (r.mag : ℝ) ≤ (zz.1 * 2 ^ zz.2.1 : ℕ) + 2 ^ zz.2.1 := by exact_mod_cast n5.le
        have y3 : (0:ℝ) ≤ 2 ^ zz.2.1 := by positivity
        rw [abs_le]; constructor <;> linarith
      refine (mul_le_mul_of_nonneg_right x (by positivity)).trans (le_of_eq ?_)
      rw [e']; push_cast
      rw [show (T : ℤ) + zz.2.1 + b = (zz.2.1 : ℤ) + ((T : ℤ) + b) by ring, zpow_add₀ (by norm_num) (zz.2.1 : ℤ), zpow_natCast]
    have d3 : |val b a.num - S| ≤ j * ((n + 2) * 2 ^ ((a'.e : ℤ) + b)) :=
      h.near.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left up2 (by positivity)) (by positivity))
    have tri1 := abs_add_le (val b a'.num - out b g r) (out b g r - ∑ i, val b (u i))
    have tri2 := abs_add_le (val b a'.num - out b g r + (out b g r - ∑ i, val b (u i))) (val b a.num - S)
    have e1 : val b a'.num - (S + ∑ i, val b (t i)) = val b a'.num - out b g r + (out b g r - ∑ i, val b (u i)) + (val b a.num - S) := by
      rw [sumu]; ring
    rw [e1]; push_cast
    linarith

/-- The unit after a list of blocks. -/
def runUp (w c ew eb J : ℕ) {n : ℕ} (l : List (Fin n → Num ℕ)) (a : Acc ℕ) : Acc ℕ := l.foldl (upStep natOps w c ew eb J) a

theorem runUp_good {w c ew eb J n E L : ℕ} (z : SizesUp w c ew eb J n E L) (b : ℤ) (l : List (Fin n → Num ℕ)) :
    ∀ {j k : ℕ} {S : ℝ} {a : Acc ℕ}, GoodUp w n E L b j k S a → k + l.length * n ≤ 2 ^ L →
      (∀ t ∈ l, ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E) →
      GoodUp w n E L b (j + l.length) (k + l.length * n) (S + (l.map fun t => ∑ i, val b (t i)).sum) (runUp w c ew eb J l a) := by
  induction l with
  | nil => intro j k S a h _ _; simpa [runUp] using h
  | cons t l ih =>
    intro j k S a h hk ht
    simp only [List.length_cons] at hk
    have e1 : (l.length + 1) * n = n + l.length * n := by ring
    rw [e1] at hk
    have r := ih (up_good z h (by omega) t (ht t (by simp))).1 (by omega) (fun t' h' => ht t' (by simp [h']))
    have e2 : k + (t :: l).length * n = k + n + l.length * n := by rw [List.length_cons, e1]; ring
    have e3 : S + ((t :: l).map fun t => ∑ i, val b (t i)).sum = S + ∑ i, val b (t i) + (l.map fun t => ∑ i, val b (t i)).sum := by
      rw [List.map_cons, List.sum_cons]; ring
    have e4 : j + (t :: l).length = j + 1 + l.length := by rw [List.length_cons]; ring
    rw [e2, e3, e4]; exact r

/-- **Never wrong, nothing supplied from outside, no second exponent.** After `T` steps of `n` products software takes the error to be
0 if the flag is 0 and `T * (n + 2)` units of the exponent in the register otherwise. Every answer it gives is the correctly
rounded exact sum. -/
theorem never_wrong_up {w c ew eb J n E L : ℕ} (z : SizesUp w c ew eb J n E L) (b : ℤ) (l : List (Fin n → Num ℕ))
    (hl : l.length * n ≤ 2 ^ L) (ht : ∀ t ∈ l, ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E) {R : ℝ → ℝ} (hR : Monotone R) {y : ℝ} :
    let r := runUp w c ew eb J l Acc.zero
    let err : ℝ := if r.flag = 0 then 0 else l.length * ((n + 2) * 2 ^ ((r.e : ℤ) + b))
    certify R (val b r.num) err err = some y → y = R (l.map fun t => ∑ i, val b (t i)).sum := by
  intro r err hy
  have g0 : GoodUp w n E L b 0 0 0 Acc.zero := by
    refine ⟨by simp [Acc.zero], Nat.zero_le _, ?_, ?_, ?_⟩ <;> simp [Acc.zero, Acc.num, val]
  have g1 := runUp_good z b l g0 (by simpa using hl) ht
  rw [zero_add, zero_add, zero_add] at g1
  by_cases f : r.flag = 0
  · have e := g1.exact f
    have e0 : err = 0 := if_pos f
    rw [e0] at hy
    have e' : val b r.num = (l.map fun t => ∑ i, val b (t i)).sum := e
    exact certify_sound hR (by rw [e']; simp) (by rw [e']; simp) hy
  · have e0 : err = l.length * ((n + 2) * 2 ^ ((r.e : ℤ) + b)) := if_neg f
    have e2 : |val b r.num - (l.map fun t => ∑ i, val b (t i)).sum| ≤ err := by rw [e0]; exact g1.near
    have := abs_le.mp e2
    exact certify_sound hR (by linarith [this.2]) (by linarith [this.1]) hy

/-- bf16, 8 products per step, 4 carry bits, 10 exponent bits, up to `2^20` products; windows 24 to 40. -/
theorem bf16_sizesUp {w : ℕ} (h1 : 24 ≤ w) (h2 : w ≤ 40) : SizesUp w 4 10 3 2 8 508 20 := by
  constructor <;> first | omega | norm_num

end KC.Hw

#print axioms KC.Hw.never_wrong_up
#print axioms KC.Hw.bf16_sizesUp
