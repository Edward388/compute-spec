import KC.Unit

/-!
# The whole unit: block after block, with one flag

`step` takes the old accumulator and `n` products, lines them up, adds, brings the sum back to `w`
bits (this is where carries are absorbed and low bits may be cut a second time) and passes on ONE flag.
The register holds a sign, `w` significand bits, an exponent and the flag. Carry bits exist only
inside the adder.

Proved, for any number of steps: the flag never goes back to 0, and if it is 0 at the end the register
holds the exact sum of all products. Both cuts are covered: the one that lines terms up and the one
that brings the sum back to `w` bits.
-/

namespace KC.Hw

/-! ## Bringing the sum back to `w` bits -/

/-- `e` is below `K`, or the leading one is among the top `K` bits, or the number is 0. -/
def Near (W K : ℕ) (r : ℕ × ℕ) : Prop := r.1 = 0 ∨ r.2 < K ∨ 2 ^ (W - K) ≤ r.1

theorem stage_ok {W ew j : ℕ} (hW : 1 ≤ W) (hj : 2 ^ j < 2 ^ ew) (hj' : j < 32) {r : ℕ × ℕ} (h1 : r.1 < 2 ^ W) (h2 : r.2 < 2 ^ ew)
    (hn : Near W (2 * 2 ^ j) r) :
    (stage natOps W ew j r).1 < 2 ^ W ∧ (stage natOps W ew j r).2 < 2 ^ ew ∧ Near W (2 ^ j) (stage natOps W ew j r) ∧
      (stage natOps W ew j r).1 * 2 ^ (stage natOps W ew j r).2 = r.1 * 2 ^ r.2 := by
  obtain ⟨v, e⟩ := r
  simp only at h1 h2
  set k := 2 ^ j with hk
  have k1 : 1 ≤ k := Nat.one_le_two_pow
  have k32 : k % 2 ^ 32 = k := Nat.mod_eq_of_lt (by rw [hk]; exact Nat.pow_lt_pow_right (by norm_num) hj')
  have W1 : 2 ^ (W - k) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  by_cases c : v < 2 ^ (W - k) ∧ k ≤ e
  · obtain ⟨c1, c2⟩ := c
    have lv : v * 2 ^ k < 2 ^ W := by
      rcases le_total k W with q | q
      · calc v * 2 ^ k < 2 ^ (W - k) * 2 ^ k := Nat.mul_lt_mul_of_pos_right c1 (by positivity)
          _ = 2 ^ W := by rw [← pow_add]; congr 1; omega
      · have : W - k = 0 := by omega
        rw [this] at c1; have : v = 0 := by omega
        rw [this]; simp
    have W0 : 2 ^ (W - k) < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hs : stage natOps W ew j (v, e) = (v * 2 ^ k, e - k) := by
      have l1 : natOps.lt v (natOps.lit W (2 ^ (W - k))) = 1 := by
        show (if v < 2 ^ (W - k) % 2 ^ W then 1 else 0) = 1
        rw [Nat.mod_eq_of_lt W0, if_pos c1]
      have l2 : natOps.lt e (natOps.lit ew k) = 0 := by
        show (if e < k % 2 ^ ew then 1 else 0) = 0
        rw [Nat.mod_eq_of_lt hj, if_neg (by omega)]
      have g1 : natOps.mux 1 (natOps.lt v (natOps.lit W (2 ^ (W - k)))) (natOps.eq (natOps.lt e (natOps.lit ew k)) (natOps.lit 1 0))
          (natOps.lit 1 0) = 1 := by rw [l1, l2]; rfl
      unfold stage; simp only [← hk]; rw [g1]
      refine Prod.ext ?_ ?_
      · show ((v * 2 ^ (k % 2 ^ 32)) % 2 ^ W) % 2 ^ W = _
        rw [k32, Nat.mod_mod, Nat.mod_eq_of_lt lv]
      · show ((e + (2 ^ ew - k % 2 ^ ew % 2 ^ ew)) % 2 ^ ew) % 2 ^ ew = _
        rw [Nat.mod_mod, Nat.mod_mod, Nat.mod_eq_of_lt hj, show e + (2 ^ ew - k) = (e - k) + 2 ^ ew by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hs]
    refine ⟨lv, by show e - k < _; omega, ?_, ?_⟩
    · rcases hn with q | q | q
      · left; simp only at q ⊢; rw [q]; simp
      · right; left; simp only at q ⊢; omega
      · right; right; simp only at q ⊢
        rcases le_total (2 * k) W with z | z
        · calc 2 ^ (W - k) = 2 ^ (W - 2 * k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
            _ ≤ v * 2 ^ k := Nat.mul_le_mul_right _ q
        · have v1 : 1 ≤ v := le_trans Nat.one_le_two_pow q
          calc 2 ^ (W - k) ≤ 1 * 2 ^ k := by rw [one_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
            _ ≤ v * 2 ^ k := Nat.mul_le_mul_right _ v1
    · show v * 2 ^ k * 2 ^ (e - k) = v * 2 ^ e
      rw [mul_assoc, ← pow_add]; congr 2; omega
  · have hs : stage natOps W ew j (v, e) = (v, e) := by
      have g0 : natOps.mux 1 (natOps.lt v (natOps.lit W (2 ^ (W - k)))) (natOps.eq (natOps.lt e (natOps.lit ew k)) (natOps.lit 1 0))
          (natOps.lit 1 0) = 0 := by
        by_cases l : v < 2 ^ (W - k) % 2 ^ W
        · have l' : v < 2 ^ (W - k) := l.trans_le (Nat.mod_le _ _)
          have l2 : natOps.lt e (natOps.lit ew k) = 1 := by
            show (if e < k % 2 ^ ew then 1 else 0) = 1
            rw [Nat.mod_eq_of_lt hj, if_pos (by by_contra q; exact c ⟨l', by omega⟩)]
          rw [l2]; show (if natOps.lt v (natOps.lit W (2 ^ (W - k))) = 0 then _ else _) % 2 ^ 1 = 0
          split_ifs <;> rfl
        · have l1 : natOps.lt v (natOps.lit W (2 ^ (W - k))) = 0 := if_neg l
          rw [l1]; rfl
      unfold stage; simp only [← hk]; rw [g0]
      exact Prod.ext (Nat.mod_eq_of_lt h1) (Nat.mod_eq_of_lt h2)
    rw [hs]
    refine ⟨h1, h2, ?_, rfl⟩
    by_cases l : v < 2 ^ (W - k)
    · right; left; show e < k; by_contra q; exact c ⟨l, by omega⟩
    · right; right; exact not_lt.mp l

theorem stages_ok {W ew : ℕ} (hW : 1 ≤ W) : ∀ (j : ℕ), 2 ^ j < 2 ^ ew → j < 32 → ∀ r : ℕ × ℕ, r.1 < 2 ^ W → r.2 < 2 ^ ew →
    Near W (2 * 2 ^ j) r →
    (stages natOps W ew j r).1 < 2 ^ W ∧ (stages natOps W ew j r).2 < 2 ^ ew ∧ Near W 1 (stages natOps W ew j r) ∧
      (stages natOps W ew j r).1 * 2 ^ (stages natOps W ew j r).2 = r.1 * 2 ^ r.2 := by
  intro j
  induction j with
  | zero => intro hj h32 r h1 h2 hn; exact stage_ok hW hj h32 h1 h2 hn
  | succ j ih =>
    intro hj h32 r h1 h2 hn
    obtain ⟨a1, a2, a3, a4⟩ := stage_ok hW hj h32 h1 h2 hn
    have hj0 : 2 ^ j < 2 ^ ew := (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)).trans hj
    rw [pow_succ, mul_comm] at a3
    obtain ⟨b1, b2, b3, b4⟩ := ih hj0 (by omega) _ a1 a2 a3
    exact ⟨b1, b2, b3, b4.trans a4⟩

/-- Sizes of the unit. `n` products per step, `E` largest exponent of a term, `2^L` products in all. -/
structure Sizes (w c ew J n E L : ℕ) : Prop where
  w1 : 1 ≤ w
  small : w + c < 2 ^ 32
  terms : n + 1 ≤ 2 ^ c
  stage : w + c ≤ 2 * 2 ^ J
  jew : 2 ^ J < 2 ^ ew
  j32 : J < 32
  room : E + L + 1 + c < 2 ^ ew

theorem renorm_ok {w c ew J n E L : ℕ} (z : Sizes w c ew J n E L) {mag e : ℕ} (hm : mag < 2 ^ (w + c)) (he : e + c < 2 ^ ew) :
    let r := renorm natOps w c ew J mag e
    r.1 < 2 ^ w ∧ r.2.1 < 2 ^ ew ∧ (r.1 = 0 ∨ r.2.1 = 0 ∨ 2 ^ (w - 1) ≤ r.1) ∧
      r.1 * 2 ^ r.2.1 ≤ mag * 2 ^ e ∧ (r.2.2 = 0 → r.1 * 2 ^ r.2.1 = mag * 2 ^ e) ∧ r.2.2 < 2 := by
  intro r
  have c32 : c % 2 ^ 32 = c := Nat.mod_eq_of_lt (by have := z.small; omega)
  have ce : natOps.add ew e (natOps.lit ew c) = e + c := by
    show (e + c % 2 ^ ew) % 2 ^ ew = _
    rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ ew), Nat.mod_eq_of_lt he]
  have start : Near (w + c) (2 * 2 ^ J) (mag, e + c) := by
    rcases Nat.eq_zero_or_pos mag with q | q
    · exact Or.inl q
    · right; right; have := z.stage; rw [show w + c - 2 * 2 ^ J = 0 by omega]; exact q
  obtain ⟨a1, a2, a3, a4⟩ := stages_ok (W := w + c) (ew := ew) (by have := z.w1; omega) J z.jew z.j32 (mag, e + c) hm he start
  set v := (stages natOps (w + c) ew J (mag, e + c)).1 with hv
  set f := (stages natOps (w + c) ew J (mag, e + c)).2 with hf
  have hdiv : v / 2 ^ c < 2 ^ w := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact a1
  have r1 : r.1 = v / 2 ^ c := by
    show ((stages natOps (w + c) ew J (mag, natOps.add ew e (natOps.lit ew c))).1 / 2 ^ (c % 2 ^ 32)) % 2 ^ w = _
    rw [ce, c32, ← hv]; exact Nat.mod_eq_of_lt hdiv
  have r2 : r.2.1 = f := by
    show (stages natOps (w + c) ew J (mag, natOps.add ew e (natOps.lit ew c))).2 = _
    rw [ce]
  have le : v / 2 ^ c * 2 ^ c ≤ v := Nat.div_mul_le_self _ _
  have r3 : r.2.2 = if (if v / 2 ^ c * 2 ^ c = v then 1 else 0) = 0 then 1 else 0 := by
    have : r.2.2 = if (if (r.1 * 2 ^ (c % 2 ^ 32)) % 2 ^ (w + c) =
        (stages natOps (w + c) ew J (mag, natOps.add ew e (natOps.lit ew c))).1 then 1 else 0) = 0 then 1 else 0 := rfl
    rw [this, r1, ce, c32, ← hv, Nat.mod_eq_of_lt (le.trans_lt a1)]
  have e1 : mag * 2 ^ (e + c) = mag * 2 ^ e * 2 ^ c := by rw [pow_add]; ring
  have a4' : v * 2 ^ f = mag * 2 ^ e * 2 ^ c := a4.trans e1
  rw [r1, r2, r3]
  refine ⟨hdiv, a2, ?_, ?_, ?_, by split_ifs <;> norm_num⟩
  · rcases a3 with q | q | q
    · left; show v / 2 ^ c = 0; have : v = 0 := q; rw [this]; simp
    · right; left; have : f < 1 := q; omega
    · right; right
      rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add]
      have q' : 2 ^ (w + c - 1) ≤ v := q
      have := z.w1
      rwa [show w - 1 + c = w + c - 1 by omega]
  · refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 ^ c)
    rw [← a4']; calc v / 2 ^ c * 2 ^ f * 2 ^ c = v / 2 ^ c * 2 ^ c * 2 ^ f := by ring
      _ ≤ v * 2 ^ f := Nat.mul_le_mul_right _ le
  · intro h
    have h' : v / 2 ^ c * 2 ^ c = v := by by_contra q; simp [q] at h
    refine Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ c) ?_
    rw [← a4']; calc v / 2 ^ c * 2 ^ f * 2 ^ c = v / 2 ^ c * 2 ^ c * 2 ^ f := by ring
      _ = v * 2 ^ f := by rw [h']

/-! ## One step, and any number of steps -/

theorem or1_eq (a b : ℕ) (hb : b < 2) : (or1 natOps a b = 0 ↔ a = 0 ∧ b = 0) ∧ or1 natOps a b < 2 := by
  refine ⟨?_, Nat.mod_lt _ (by norm_num)⟩
  show (if a = 0 then b else 1 % 2 ^ 1) % 2 ^ 1 = 0 ↔ _
  split_ifs with h
  · simp only [h, true_and, pow_one]; omega
  · simp [h]

theorem abs_cutZero_le {q : ℝ} (hq : 0 < q) (x : ℝ) : |cutZero q x| ≤ |x| := by
  unfold cutZero
  split_ifs with h
  · have a : 0 ≤ (⌊x / q⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr (by positivity)
    rw [abs_of_nonneg (mul_nonneg a hq.le), abs_of_nonneg h]
    have := Int.floor_le (x / q); rwa [le_div_iff₀ hq] at this
  · have h' : x < 0 := not_le.mp h
    have a : (⌈x / q⌉ : ℝ) ≤ 0 := by exact_mod_cast Int.ceil_le.mpr (by simpa using (div_neg_of_neg_of_pos h' hq).le)
    rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg a hq.le), abs_of_neg h']
    have := Int.le_ceil (x / q); rw [div_le_iff₀ hq] at this; linarith

theorem abs_val (b : ℤ) (x : Num ℕ) : |val b x| = x.m * 2 ^ ((x.e : ℤ) + b) := by
  have : (0:ℝ) ≤ x.m * 2 ^ ((x.e : ℤ) + b) := by positivity
  unfold val; split_ifs
  · rw [one_mul, abs_of_nonneg this]
  · rw [neg_one_mul, abs_neg, abs_of_nonneg this]

/-- What holds after every step: `k` products read, exact sum `S`. -/
structure Good (w ew E : ℕ) (b : ℤ) (k : ℕ) (S : ℝ) (a : Acc ℕ) : Prop where
  m : a.m < 2 ^ w
  e : a.e < 2 ^ ew
  norm : a.m = 0 ∨ a.e = 0 ∨ 2 ^ (w - 1) ≤ a.m
  size : |val 0 a.num| ≤ k * (2 ^ w * 2 ^ E)
  exact : a.flag = 0 → val b a.num = S

theorem step_setup {w c ew J n E L : ℕ} (z : Sizes w c ew J n E L) {b : ℤ} {k : ℕ} {S : ℝ} {a : Acc ℕ}
    (h : Good w ew E b k S a) (hk : k ≤ 2 ^ L) (t : Fin n → Num ℕ) (ht : ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E) :
    Fits ⟨w, ew, w, c⟩ (Fin.cons a.num t : Fin (n + 1) → Num ℕ) ∧
      top natOps ⟨w, ew, w, c⟩ (Fin.cons a.num t : Fin (n + 1) → Num ℕ) ≤ E + L + 1 := by
  set g : Cfg := ⟨w, ew, w, c⟩ with hg
  set u : Fin (n + 1) → Num ℕ := Fin.cons a.num t with hu
  have u0 : u 0 = a.num := rfl
  have us : ∀ i, u (Fin.succ i) = t i := fun i => rfl
  have room := z.room
  have fits : Fits g u := by
    refine ⟨?_, ?_, le_rfl, by show w < _; have := z.small; omega, z.terms⟩
    · intro i; refine Fin.cases ?_ (fun i => ?_) i
      · rw [u0]; exact h.m
      · rw [us]; exact (ht i).1
    · intro i; refine Fin.cases ?_ (fun i => ?_) i
      · rw [u0]; exact h.e
      · rw [us]; show (t i).e < 2 ^ ew; have := (ht i).2; omega
  -- the scale of this step leaves room in the exponent field
  have ae : a.m = 0 ∨ a.e ≤ E + L + 1 := by
    rcases h.norm with q | q | q
    · exact Or.inl q
    · right; omega
    · right
      have s := h.size
      rw [abs_val, add_zero, zpow_natCast] at s
      have s' : a.m * 2 ^ a.e ≤ k * (2 ^ w * 2 ^ E) := by exact_mod_cast s
      have w1 := z.w1
      have e2 : 2 ^ w = 2 ^ (w - 1) * 2 := by rw [← pow_succ]; congr 1; omega
      have s2 : 2 ^ (w - 1) * 2 ^ a.e ≤ 2 ^ (w - 1) * 2 ^ (E + L + 1) := by
        calc 2 ^ (w - 1) * 2 ^ a.e ≤ a.m * 2 ^ a.e := Nat.mul_le_mul_right _ q
          _ ≤ k * (2 ^ w * 2 ^ E) := s'
          _ ≤ 2 ^ L * (2 ^ w * 2 ^ E) := Nat.mul_le_mul_right _ hk
          _ = 2 ^ (w - 1) * 2 ^ (E + L + 1) := by rw [e2, pow_add, pow_add, pow_one]; ring
      exact (Nat.pow_le_pow_iff_right (by norm_num)).mp (Nat.le_of_mul_le_mul_left s2 (by positivity))
  have topb : top natOps g u ≤ E + L + 1 := by
    have key : ∀ l : List (Fin (n + 1)), l.foldr (fun i r => natOps.max g.ew (ex natOps g u i) r) 0 ≤ E + L + 1 := by
      intro l
      induction l with
      | nil => simp
      | cons i l ih =>
        simp only [List.foldr_cons]
        refine (Nat.mod_le _ _).trans (Nat.max_le.mpr ⟨?_, ih⟩)
        rw [ex_eq fits]
        refine Fin.cases ?_ (fun i => ?_) i
        · rw [u0]; split_ifs with q
          · exact Nat.zero_le _
          · exact ae.resolve_left q
        · rw [us]; split_ifs
          · exact Nat.zero_le _
          · have := (ht i).2; omega
    have z0 : natOps.lit g.ew 0 = 0 := by simp [natOps]
    unfold top fold; rw [z0]; exact key _
  exact ⟨fits, topb⟩

theorem step_good {w c ew J n E L : ℕ} (z : Sizes w c ew J n E L) {b : ℤ} {k : ℕ} {S : ℝ} {a : Acc ℕ}
    (h : Good w ew E b k S a) (hk : k ≤ 2 ^ L) (t : Fin n → Num ℕ) (ht : ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E) :
    Good w ew E b (k + n) (S + ∑ i, val b (t i)) (step natOps w c ew J a t) ∧
      (a.flag ≠ 0 → (step natOps w c ew J a t).flag ≠ 0) := by
  obtain ⟨fits, topb⟩ := step_setup z h hk t ht
  set g : Cfg := ⟨w, ew, w, c⟩ with hg
  set u : Fin (n + 1) → Num ℕ := Fin.cons a.num t with hu
  have u0 : u 0 = a.num := rfl
  have us : ∀ i, u (Fin.succ i) = t i := fun i => rfl
  have room := z.room
  set r := block natOps g u with hr
  have rmag : r.mag < 2 ^ (w + c) := Nat.mod_lt _ (by positivity)
  have rexp : r.exp = top natOps g u := rfl
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := renorm_ok z rmag (e := r.exp) (by rw [rexp]; omega)
  set a' := step natOps w c ew J a t with ha'
  have m' : a'.m = (renorm natOps w c ew J r.mag r.exp).1 := rfl
  have e' : a'.e = (renorm natOps w c ew J r.mag r.exp).2.1 := rfl
  have s' : a'.s = r.neg := rfl
  have f' : a'.flag = or1 natOps a.flag (or1 natOps (or1 natOps r.lostPos r.lostNeg) (renorm natOps w c ew J r.mag r.exp).2.2) := rfl
  have ulpe : ∀ (b : ℤ) (x : ℕ), ulp b g x = 2 ^ ((x : ℤ) + b) := fun b x => by
    unfold ulp; congr 1; show (x : ℤ) + b + (w : ℤ) - (w : ℤ) = _; ring
  have outv : ∀ b : ℤ, out b g r = (if r.neg = 0 then 1 else -1) * (r.mag * 2 ^ ((r.exp : ℤ) + b)) := fun b => by
    unfold out; rw [ulpe]
  have lp2 : r.lostNeg < 2 := by
    have : ∀ l : List (Fin (n+1)), l.foldr (fun i r => natOps.mux 1 (natOps.mux 1 (u i).s (lost natOps g u i) (natOps.lit 1 0)) (natOps.lit 1 1) r) (natOps.lit 1 0) < 2 := by
      intro l; cases l with
      | nil => show 0 % 2 ^ 1 < 2; norm_num
      | cons _ _ => exact Nat.mod_lt _ (by norm_num)
    exact this _
  have o1 := or1_eq r.lostPos r.lostNeg lp2
  have o2 := or1_eq (or1 natOps r.lostPos r.lostNeg) _ n6
  have o3 := or1_eq a.flag _ o2.2
  have sumu : ∀ b : ℤ, ∑ i, val b (u i) = val b a.num + ∑ i, val b (t i) := fun b => by
    rw [Fin.sum_univ_succ]; rfl
  constructor
  · refine ⟨by rw [m']; exact n1, by rw [e']; exact n2, by rw [m', e']; exact n3, ?_, ?_⟩
    · -- size
      have q0 : 0 < ulp 0 g (top natOps g u) := by unfold ulp; positivity
      have b1 : |val 0 a'.num| ≤ |out 0 g r| := by
        rw [abs_val, outv]
        have pos : (0:ℝ) ≤ r.mag * 2 ^ ((r.exp : ℤ) + 0) := by positivity
        have : |(if r.neg = 0 then (1:ℝ) else -1) * (r.mag * 2 ^ ((r.exp : ℤ) + 0))| = r.mag * 2 ^ ((r.exp : ℤ) + 0) := by
          split_ifs
          · rw [one_mul, abs_of_nonneg pos]
          · rw [neg_one_mul, abs_neg, abs_of_nonneg pos]
        rw [this, add_zero, add_zero, zpow_natCast, zpow_natCast]
        show ((a'.m : ℕ) : ℝ) * 2 ^ a'.e ≤ _
        rw [m', e']; exact_mod_cast n4
      have b2 : |out 0 g r| ≤ ∑ i, |val 0 (u i)| := by
        rw [out_eq fits 0]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => abs_cutZero_le q0 _)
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
    · -- no flag: exact
      intro hf
      rw [f'] at hf
      obtain ⟨f1, f2⟩ := o3.1.mp hf
      obtain ⟨f3, f4⟩ := o2.1.mp f2
      obtain ⟨f5, f6⟩ := o1.1.mp f3
      have fo := flags_ok fits b
      have nocut : ∀ i, cutZero (ulp b g (top natOps g u)) (val b (u i)) = val b (u i) := by
        intro i; by_contra q
        rcases lt_trichotomy (val b (u i)) 0 with s | s | s
        · exact fo.2 ⟨i, s, q⟩ f6
        · rw [s] at q; exact q (by simp [cutZero])
        · exact fo.1 ⟨i, s, q⟩ f5
      have ov : out b g r = ∑ i, val b (u i) := by
        rw [out_eq fits b]; exact Finset.sum_congr rfl fun i _ => nocut i
      have me := n5 f4
      have va : val b a'.num = out b g r := by
        rw [outv]
        have x1 : val b a'.num = (if r.neg = 0 then 1 else -1) * (((a'.m : ℕ) : ℝ) * 2 ^ ((a'.e : ℤ) + b)) := by
          rw [← s']; rfl
        have me' : ((a'.m : ℕ) : ℝ) * 2 ^ a'.e = r.mag * 2 ^ r.exp := by rw [m', e']; exact_mod_cast me
        rw [x1, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast, zpow_natCast]
        linear_combination (if r.neg = 0 then (1:ℝ) else -1) * 2 ^ b * me'
      rw [va, ov, sumu, h.exact f1]
  · intro hf q
    rw [f'] at q
    exact hf (o3.1.mp q).1

/-- The unit after a list of blocks. -/
def runUnit (w c ew J : ℕ) {n : ℕ} (l : List (Fin n → Num ℕ)) (a : Acc ℕ) : Acc ℕ := l.foldl (step natOps w c ew J) a

def Acc.zero : Acc ℕ := ⟨0, 0, 0, 0⟩

theorem run_good {w c ew J n E L : ℕ} (z : Sizes w c ew J n E L) (b : ℤ) (l : List (Fin n → Num ℕ)) :
    ∀ {k : ℕ} {S : ℝ} {a : Acc ℕ}, Good w ew E b k S a → k + l.length * n ≤ 2 ^ L →
      (∀ t ∈ l, ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E) →
      Good w ew E b (k + l.length * n) (S + (l.map fun t => ∑ i, val b (t i)).sum) (runUnit w c ew J l a) ∧
        (a.flag ≠ 0 → (runUnit w c ew J l a).flag ≠ 0) := by
  induction l with
  | nil => intro k S a h _ _; exact ⟨by simpa [runUnit] using h, fun h => h⟩
  | cons t l ih =>
    intro k S a h hk ht
    simp only [List.length_cons] at hk
    have e1 : (l.length + 1) * n = n + l.length * n := by ring
    rw [e1] at hk
    obtain ⟨s1, s2⟩ := step_good z h (by omega) t (ht t (by simp))
    obtain ⟨r1, r2⟩ := ih s1 (by omega) (fun t' h' => ht t' (by simp [h']))
    refine ⟨?_, fun hf => r2 (s2 hf)⟩
    have e2 : k + (t :: l).length * n = k + n + l.length * n := by rw [List.length_cons, e1]; ring
    have e3 : S + ((t :: l).map fun t => ∑ i, val b (t i)).sum
        = S + ∑ i, val b (t i) + (l.map fun t => ∑ i, val b (t i)).sum := by
      rw [List.map_cons, List.sum_cons]; ring
    rw [e2, e3]; exact r1

theorem good_zero (w ew E : ℕ) (b : ℤ) : Good w ew E b 0 0 Acc.zero := by
  refine ⟨by simp [Acc.zero], by simp [Acc.zero], Or.inl rfl, ?_, ?_⟩
  · simp [Acc.zero, Acc.num, val]
  · intro _; simp [Acc.zero, Acc.num, val]

/-- **Whole unit, one flag: no flag means exact.** Any number of blocks (up to `2^L` products, for which the
exponent field has room). If the flag is 0 at the end, the register holds the exact sum of all products,
so any rounding of it is the correctly rounded answer. -/
theorem unit_exact {w c ew J n E L : ℕ} (z : Sizes w c ew J n E L) (b : ℤ) (l : List (Fin n → Num ℕ))
    (hl : l.length * n ≤ 2 ^ L) (ht : ∀ t ∈ l, ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E)
    (hf : (runUnit w c ew J l Acc.zero).flag = 0) :
    val b (runUnit w c ew J l Acc.zero).num = (l.map fun t => ∑ i, val b (t i)).sum := by
  have := (run_good z b l (good_zero w ew E b) (by simpa using hl) ht).1.exact hf
  simpa using this

/-- **A raised flag stays raised**, whatever follows. -/
theorem flag_stays {w c ew J n E L : ℕ} (z : Sizes w c ew J n E L) (l l' : List (Fin n → Num ℕ))
    (hl : (l ++ l').length * n ≤ 2 ^ L) (ht : ∀ t ∈ l ++ l', ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E)
    (hf : (runUnit w c ew J l Acc.zero).flag ≠ 0) : (runUnit w c ew J (l ++ l') Acc.zero).flag ≠ 0 := by
  have hs : l.length * n + l'.length * n ≤ 2 ^ L := by rw [← add_mul, ← List.length_append]; exact hl
  have g1 := (run_good z 0 l (good_zero w ew E 0) (by simp only [zero_add]; omega) (fun t h => ht t (by simp [h]))).1
  have e : runUnit w c ew J (l ++ l') Acc.zero = runUnit w c ew J l' (runUnit w c ew J l Acc.zero) := by
    unfold runUnit; exact List.foldl_append
  rw [e]
  exact (run_good z 0 l' g1 (by simpa using hs) (fun t h => ht t (by simp [h]))).2 hf

/-- Moving a product to the top of the window changes only the exponent bias. -/
theorem place_val {w mw : ℕ} (hw : mw ≤ w) (h32 : w < 2 ^ 32) {x : Num ℕ} (hx : x.m < 2 ^ mw) (b : ℤ) :
    val (b - ((w : ℤ) - mw)) (place natOps w mw x) = val b x ∧ (place natOps w mw x).m < 2 ^ w := by
  have lt : x.m * 2 ^ (w - mw) < 2 ^ w := by
    calc x.m * 2 ^ (w - mw) < 2 ^ mw * 2 ^ (w - mw) := Nat.mul_lt_mul_of_pos_right hx (by positivity)
      _ = 2 ^ w := by rw [← pow_add]; congr 1; omega
  have m1 : (place natOps w mw x).m = x.m * 2 ^ (w - mw) := by
    show (x.m * 2 ^ ((w - mw) % 2 ^ 32)) % 2 ^ w = _
    rw [Nat.mod_eq_of_lt (by omega : w - mw < 2 ^ 32), Nat.mod_eq_of_lt lt]
  refine ⟨?_, by rw [m1]; exact lt⟩
  have x1 : val (b - ((w : ℤ) - mw)) (place natOps w mw x)
      = (if x.s = 0 then 1 else -1) * (((place natOps w mw x).m : ℝ) * 2 ^ ((x.e : ℤ) + (b - ((w : ℤ) - mw)))) := rfl
  rw [x1, m1]; unfold val
  push_cast
  congr 1
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 2
  push_cast [Nat.cast_sub hw]; ring

/-- bf16, 8 products per step, window 36, 4 carry bits in the adder, 10 exponent bits: up to `2^20` = 1,048,576 products. -/
theorem bf16_sizes36 : Sizes 36 4 10 5 8 508 20 := by constructor <;> norm_num
/-- The same with window 38. -/
theorem bf16_sizes38 : Sizes 38 4 10 5 8 508 20 := by constructor <;> norm_num

end KC.Hw

#print axioms KC.Hw.unit_exact
#print axioms KC.Hw.flag_stays
#print axioms KC.Hw.place_val
#print axioms KC.Hw.bf16_sizes36
