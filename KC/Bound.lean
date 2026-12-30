import KC.Accum

/-!
# When the flag is on: an error bound from the sizes of the inputs

`unit_exact` says: no flag, exact. With the flag on, software needs a bound. Let `G` bound every partial
sum and every product (for a row `x` and a column `w`, the product of their Euclidean norms does), and
let `H ≥ G` be a little larger, to make room for the error itself. After `T` steps of `n` products each, with window `w`,
the register is within `T * (4(n+1) + 2) * H / 2^w` of the exact sum. So the rule "answer only if the whole
interval rounds to one number" is never wrong, for the circuit, for any number of steps.
-/

namespace KC.Hw

theorem fold_max_mem {n w : ℕ} (f : Fin n → ℕ) (hf : ∀ i, f i < 2 ^ w) :
    fold n f (natOps.max w) 0 = 0 ∨ ∃ i, fold n f (natOps.max w) 0 = f i := by
  have key : ∀ l : List (Fin n), l.foldr (fun i r => natOps.max w (f i) r) 0 < 2 ^ w ∧
      (l.foldr (fun i r => natOps.max w (f i) r) 0 = 0 ∨ ∃ i, l.foldr (fun i r => natOps.max w (f i) r) 0 = f i) := by
    intro l
    induction l with
    | nil => exact ⟨by simp, Or.inl rfl⟩
    | cons a l ih =>
      have e : (a :: l).foldr (fun i r => natOps.max w (f i) r) 0
          = Nat.max (f a) (l.foldr (fun i r => natOps.max w (f i) r) 0) := by
        simp only [List.foldr_cons]; exact Nat.mod_eq_of_lt (Nat.max_lt.mpr ⟨hf a, ih.1⟩)
      rw [e]
      refine ⟨Nat.max_lt.mpr ⟨hf a, ih.1⟩, ?_⟩
      rcases le_total (f a) (l.foldr (fun i r => natOps.max w (f i) r) 0) with q | q
      · rw [show Nat.max (f a) (l.foldr (fun i r => natOps.max w (f i) r) 0) = l.foldr (fun i r => natOps.max w (f i) r) 0 from Nat.max_eq_right q]
        exact ih.2
      · exact Or.inr ⟨a, Nat.max_eq_left q⟩
  exact (key _).2

/-- What bringing the sum back to `w` bits can lose. -/
theorem renorm_loss {w c ew J n E L : ℕ} (z : Sizes w c ew J n E L) {mag e : ℕ} (hm : mag < 2 ^ (w + c)) (he : e + c < 2 ^ ew) :
    let r := renorm natOps w c ew J mag e
    mag * 2 ^ e ≤ r.1 * 2 ^ r.2.1 + (if r.1 = 0 ∨ r.2.1 = 0 then 0 else 2 ^ r.2.1) := by
  intro r
  have c32 : c % 2 ^ 32 = c := Nat.mod_eq_of_lt (by have := z.small; omega)
  have ce : natOps.add ew e (natOps.lit ew c) = e + c := by
    show (e + c % 2 ^ ew) % 2 ^ ew = _
    rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ ew), Nat.mod_eq_of_lt he]
  have start : Near (w + c) (2 * 2 ^ J) (mag, e + c) := by
    rcases Nat.eq_zero_or_pos mag with q | q
    · exact Or.inl q
    · right; right; have := z.stage; rw [show w + c - 2 * 2 ^ J = 0 by omega]; exact q
  have w1 := z.w1
  obtain ⟨a1, a2, a3, a4⟩ := stages_ok (W := w + c) (ew := ew) (by omega) J z.jew z.j32 (mag, e + c) hm he start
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
  have a4' : v * 2 ^ f = mag * 2 ^ e * 2 ^ c := by
    have : v * 2 ^ f = mag * 2 ^ (e + c) := a4
    rw [this, pow_add]; ring
  rw [r1, r2]
  have dm := Nat.div_add_mod v (2 ^ c)
  have ml := Nat.mod_lt v (by positivity : 0 < 2 ^ c)
  by_cases q0 : v / 2 ^ c = 0 ∨ f = 0
  · rw [if_pos q0, add_zero]
    have cp : 0 < 2 ^ c := by positivity
    rcases q0 with q | q
    · have vl : v < 2 ^ c := by rw [q] at dm; omega
      have : v = 0 ∨ f = 0 := by
        rcases a3 with p | p | p
        · exact Or.inl p
        · right; have : f < 1 := p; omega
        · exfalso
          have p' : 2 ^ (w + c - 1) ≤ v := p
          have : 2 ^ c ≤ 2 ^ (w + c - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
      rcases this with p | p
      · rw [p] at a4'
        have : mag * 2 ^ e = 0 := by
          by_contra x; have := Nat.mul_pos (Nat.pos_of_ne_zero x) cp; omega
        rw [this]; exact Nat.zero_le _
      · rw [p, pow_zero, mul_one] at a4'
        rw [p, pow_zero, mul_one, a4', Nat.mul_div_cancel _ cp]
    · rw [q, pow_zero, mul_one] at a4'
      rw [q, pow_zero, mul_one, a4', Nat.mul_div_cancel _ cp]
  · rw [if_neg q0]
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 ^ c)
    rw [← a4']
    calc v * 2 ^ f ≤ (v / 2 ^ c * 2 ^ c + 2 ^ c) * 2 ^ f := Nat.mul_le_mul_right _ (by rw [mul_comm (v / 2 ^ c)]; omega)
      _ = (v / 2 ^ c * 2 ^ f + 2 ^ f) * 2 ^ c := by ring

/-- One step: how far the register moves from `old + new products`, and how large the grids are. `H` bounds the old register,
the products and the new sum before it is brought back. -/
theorem step_loss {w c ew J n E L : ℕ} (z : Sizes w c ew J n E L) {b : ℤ} {k : ℕ} {S : ℝ} {a : Acc ℕ}
    (h : Good w ew E b k S a) (hk : k ≤ 2 ^ L) (t : Fin n → Num ℕ) (ht : ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E) {H : ℝ}
    (hH : 0 ≤ H) (ha : |val b a.num| ≤ H)
    (hn : ∀ i, (t i).m = 0 ∨ (t i).e = 0 ∨ (2:ℝ) ^ (((t i).e : ℤ) + b) * 2 ^ w ≤ 4 * H)
    (hs : |val b a.num + ∑ i, val b (t i)| + (n + 1) * (4 * H / 2 ^ w) ≤ H) :
    |val b (step natOps w c ew J a t).num - (val b a.num + ∑ i, val b (t i))| ≤ (4 * (n + 1) + 2) * H / 2 ^ w := by
  obtain ⟨fits, topb⟩ := step_setup z h hk t ht
  set g : Cfg := ⟨w, ew, w, c⟩ with hg
  set u : Fin (n + 1) → Num ℕ := Fin.cons a.num t with hu
  have u0 : u 0 = a.num := rfl
  have us : ∀ i, u (Fin.succ i) = t i := fun i => rfl
  have room := z.room
  have w1 := z.w1
  have wp : (0:ℝ) < 2 ^ w := by positivity
  set r := block natOps g u with hr
  have rmag : r.mag < 2 ^ (w + c) := Nat.mod_lt _ (by positivity)
  have rexp : r.exp = top natOps g u := rfl
  have hroom : r.exp + c < 2 ^ ew := by rw [rexp]; omega
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := renorm_ok z rmag hroom
  have n7 := renorm_loss z rmag hroom
  set a' := step natOps w c ew J a t with ha'
  have m' : a'.m = (renorm natOps w c ew J r.mag r.exp).1 := rfl
  have e' : a'.e = (renorm natOps w c ew J r.mag r.exp).2.1 := rfl
  have s' : a'.s = r.neg := rfl
  have ulpe : ∀ x : ℕ, ulp b g x = 2 ^ ((x : ℤ) + b) := fun x => by
    unfold ulp; congr 1; show (x : ℤ) + b + (w : ℤ) - (w : ℤ) = _; ring
  set q := ulp b g (top natOps g u) with hq
  have q0 : 0 < q := by rw [hq]; unfold ulp; positivity
  have sumu : ∑ i, val b (u i) = val b a.num + ∑ i, val b (t i) := by rw [Fin.sum_univ_succ]; rfl
  -- the grid of this step
  have halfw : (2:ℝ) ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  have grid : top natOps g u = 0 ∨ q * 2 ^ w ≤ 4 * H := by
    have z0 : natOps.lit g.ew 0 = 0 := by simp [natOps]
    have mem : top natOps g u = 0 ∨ ∃ i, top natOps g u = ex natOps g u i := by
      have := fold_max_mem (w := g.ew) (ex natOps g u) (ex_lt fits)
      unfold top; rw [z0]; exact this
    rcases mem with p | ⟨i, p⟩
    · exact Or.inl p
    · by_cases t0 : top natOps g u = 0
      · exact Or.inl t0
      · right
        rw [ex_eq fits] at p
        have mz : (u i).m ≠ 0 := by intro x; rw [if_pos x] at p; exact t0 p
        rw [if_neg mz] at p
        rw [hq, ulpe, p]
        revert mz p; refine Fin.cases ?_ (fun i => ?_) i
        · rw [u0]; intro p mz
          have big : 2 ^ (w - 1) ≤ a.m := by
            rcases h.norm with y | y | y
            · exact absurd y mz
            · exact absurd (p.trans y) t0
            · exact y
          have := ha; rw [abs_val] at this
          have b1 : (2:ℝ) ^ (w - 1) ≤ a.m := by exact_mod_cast big
          have pp : (0:ℝ) < 2 ^ ((a.e : ℤ) + b) := by positivity
          have b2 : (2:ℝ) ^ (w - 1) * 2 ^ ((a.e : ℤ) + b) ≤ H := (mul_le_mul_of_nonneg_right b1 pp.le).trans this
          show (2:ℝ) ^ ((a.e : ℤ) + b) * 2 ^ w ≤ 4 * H
          rw [halfw]; nlinarith
        · rw [us]; intro p mz
          rcases hn i with y | y | y
          · exact absurd y mz
          · exact absurd (p.trans y) t0
          · exact y
  -- lining up
  have cutloss : |out b g r - ∑ i, val b (u i)| ≤ (n + 1) * (4 * H / 2 ^ w) := by
    rw [out_eq fits b, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have each : ∀ i, |cutZero q (val b (u i)) - val b (u i)| ≤ 4 * H / 2 ^ w := by
      intro i
      rcases grid with p | p
      · have : cutZero q (val b (u i)) = val b (u i) := by
          by_contra x
          have l := (lost_iff fits i).mp ((kept_cut fits b i).2.mp x)
          apply l
          rw [kept_eq fits, p, Nat.zero_sub, pow_zero, Nat.div_one, mul_one]
        rw [this, sub_self, abs_zero]; positivity
      · refine (cutZero_grid.err q0 _).le.trans ?_
        rw [le_div_iff₀ wp]; exact p
    refine (Finset.sum_le_sum fun i _ => each i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; exact le_rfl
  -- bringing back
  have outv : out b g r = (if r.neg = 0 then 1 else -1) * (r.mag * 2 ^ ((r.exp : ℤ) + b)) := by unfold out; rw [ulpe]
  have va : val b a'.num = (if r.neg = 0 then 1 else -1) * (((a'.m : ℕ) : ℝ) * 2 ^ ((a'.e : ℤ) + b)) := by rw [← s']; rfl
  have sg : |(if r.neg = 0 then (1:ℝ) else -1)| = 1 := by split_ifs <;> simp
  have pb : (0:ℝ) < 2 ^ b := by positivity
  have r4 : (a'.m : ℝ) * 2 ^ a'.e ≤ r.mag * 2 ^ r.exp := by rw [m', e']; exact_mod_cast n4
  have outH : |out b g r| ≤ H := by
    have : |out b g r| ≤ |∑ i, val b (u i)| + |out b g r - ∑ i, val b (u i)| := by
      have := abs_add_le (∑ i, val b (u i)) (out b g r - ∑ i, val b (u i)); simpa using this
    rw [sumu] at this cutloss; linarith
  have back : |val b a'.num - out b g r| ≤ 2 * H / 2 ^ w := by
    have e1 : val b a'.num - out b g r = (if r.neg = 0 then 1 else -1) * (-(((r.mag : ℝ) * 2 ^ r.exp - a'.m * 2 ^ a'.e) * 2 ^ b)) := by
      rw [va, outv, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast, zpow_natCast]; ring
    have nn : 0 ≤ ((r.mag : ℝ) * 2 ^ r.exp - a'.m * 2 ^ a'.e) * 2 ^ b := mul_nonneg (by linarith) pb.le
    rw [e1, abs_mul, sg, one_mul, abs_neg, abs_of_nonneg nn]
    by_cases c0 : a'.m = 0 ∨ a'.e = 0
    · have : (r.mag : ℝ) * 2 ^ r.exp ≤ a'.m * 2 ^ a'.e := by
        rw [m', e'] at c0 ⊢
        have x := n7; simp only at x; rw [if_pos c0, add_zero] at x; exact_mod_cast x
      have : ((r.mag : ℝ) * 2 ^ r.exp - a'.m * 2 ^ a'.e) * 2 ^ b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) pb.le
      exact this.trans (by positivity)
    · have x1 : (r.mag : ℝ) * 2 ^ r.exp ≤ a'.m * 2 ^ a'.e + 2 ^ a'.e := by
        rw [m', e'] at c0 ⊢
        have x := n7; simp only at x; rw [if_neg c0] at x; exact_mod_cast x
      have big : (2:ℝ) ^ (w - 1) ≤ a'.m := by
        push Not at c0
        rw [m', e'] at *
        rcases n3 with y | y | y
        · exact absurd y c0.1
        · exact absurd y c0.2
        · exact_mod_cast y
      have hh : (a'.m : ℝ) * 2 ^ a'.e * 2 ^ b ≤ H := by
        have o1 : |out b g r| = r.mag * 2 ^ r.exp * 2 ^ b := by
          rw [outv, abs_mul, sg, one_mul, zpow_add₀ (by norm_num), zpow_natCast, abs_of_nonneg (by positivity)]; ring
        rw [o1] at outH
        exact (mul_le_mul_of_nonneg_right r4 pb.le).trans outH
      have x2 : ((r.mag : ℝ) * 2 ^ r.exp - a'.m * 2 ^ a'.e) * 2 ^ b ≤ 2 ^ a'.e * 2 ^ b := mul_le_mul_of_nonneg_right (by linarith) pb.le
      refine x2.trans ?_
      rw [le_div_iff₀ wp, halfw]
      have pe : (0:ℝ) < 2 ^ a'.e * 2 ^ b := by positivity
      have := mul_le_mul_of_nonneg_right big pe.le
      nlinarith
  have tri := abs_add_le (val b a'.num - out b g r) (out b g r - ∑ i, val b (u i))
  rw [sub_add_sub_cancel] at tri
  rw [sumu] at tri cutloss
  refine tri.trans ((add_le_add back cutloss).trans (le_of_eq ?_))
  field_simp; ring

/-- Error of one step, in units of the bound. -/
noncomputable def stepErr (w n : ℕ) (H : ℝ) : ℝ := (4 * (n + 1) + 2) * H / 2 ^ w

theorem run_loss {w c ew J n E L : ℕ} (z : Sizes w c ew J n E L) (b : ℤ) {G H : ℝ} (H0 : 0 ≤ H) (T : ℕ)
    (hH : G + T * stepErr w n H ≤ H) (l : List (Fin n → Num ℕ)) :
    ∀ {k j : ℕ} {S : ℝ} {a : Acc ℕ}, Good w ew E b k S a → k + l.length * n ≤ 2 ^ L → j + l.length ≤ T →
      |S| ≤ G → |val b a.num - S| ≤ j * stepErr w n H →
      (∀ t ∈ l, ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E) →
      (∀ t ∈ l, ∀ i, (t i).m = 0 ∨ (t i).e = 0 ∨ (2:ℝ) ^ (((t i).e : ℤ) + b) * 2 ^ w ≤ 4 * H) →
      (∀ m ≤ l.length, |S + ((l.take m).map fun t => ∑ i, val b (t i)).sum| ≤ G) →
      |val b (runUnit w c ew J l a).num - (S + (l.map fun t => ∑ i, val b (t i)).sum)| ≤ T * stepErr w n H := by
  have e0 : 0 ≤ stepErr w n H := by unfold stepErr; positivity
  induction l with
  | nil =>
    intro k j S a _ _ hj _ hd _ _ _
    simp only [runUnit, List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
    exact hd.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by simpa using hj)) e0)
  | cons t l ih =>
    intro k j S a h hk hj hS hd ht hn hp
    simp only [List.length_cons] at hk hj
    have e1 : (l.length + 1) * n = n + l.length * n := by ring
    rw [e1] at hk
    have jT : ((j + 1 : ℕ) : ℝ) * stepErr w n H ≤ T * stepErr w n H := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega)) e0
    push_cast at jT
    have S1 : |S + ∑ i, val b (t i)| ≤ G := by simpa using hp 1 (by simp)
    have aH : |val b a.num| ≤ H := by
      have := abs_add_le S (val b a.num - S); rw [add_sub_cancel] at this; linarith
    have four : ((n:ℝ) + 1) * (4 * H / 2 ^ w) ≤ stepErr w n H := by
      unfold stepErr; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have hs : |val b a.num + ∑ i, val b (t i)| + (n + 1) * (4 * H / 2 ^ w) ≤ H := by
      have := abs_add_le (S + ∑ i, val b (t i)) (val b a.num - S)
      rw [show S + ∑ i, val b (t i) + (val b a.num - S) = val b a.num + ∑ i, val b (t i) by ring] at this
      linarith
    have sl := step_loss z h (by omega) t (ht t (by simp)) H0 aH (hn t (by simp)) hs
    have sg := (step_good z h (by omega) t (ht t (by simp))).1
    have hd' : |val b (step natOps w c ew J a t).num - (S + ∑ i, val b (t i))| ≤ ((j + 1 : ℕ) : ℝ) * stepErr w n H := by
      have := abs_add_le (val b (step natOps w c ew J a t).num - (val b a.num + ∑ i, val b (t i))) (val b a.num - S)
      rw [show val b (step natOps w c ew J a t).num - (val b a.num + ∑ i, val b (t i)) + (val b a.num - S)
        = val b (step natOps w c ew J a t).num - (S + ∑ i, val b (t i)) by ring] at this
      push_cast; unfold stepErr at hd ⊢; linarith
    have r := ih sg (by omega) (by omega) S1 hd' (fun t' h' => ht t' (by simp [h'])) (fun t' h' => hn t' (by simp [h']))
      (fun m hm => by have := hp (m + 1) (by simpa using hm); simpa [add_assoc] using this)
    have e3 : S + ((t :: l).map fun t => ∑ i, val b (t i)).sum
        = S + ∑ i, val b (t i) + (l.map fun t => ∑ i, val b (t i)).sum := by
      rw [List.map_cons, List.sum_cons]; ring
    rw [e3]; exact r

/-- **The whole unit is never wrong.** Any number of steps. Software reads the register and the flag. With the flag off the
error is 0; with the flag on it is at most `T * (4(n+1) + 2) * H / 2^w`. It answers only if the whole interval rounds
to one number, and then the answer is the correctly rounded exact sum. `G` bounds all partial sums. -/
theorem unit_never_wrong {w c ew J n E L : ℕ} (z : Sizes w c ew J n E L) (b : ℤ) (l : List (Fin n → Num ℕ))
    (hl : l.length * n ≤ 2 ^ L) (ht : ∀ t ∈ l, ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E) {G H : ℝ} (hG : 0 ≤ G) (H0 : 0 ≤ H)
    (hH : G + l.length * stepErr w n H ≤ H)
    (hn : ∀ t ∈ l, ∀ i, (t i).m = 0 ∨ (t i).e = 0 ∨ (2:ℝ) ^ (((t i).e : ℤ) + b) * 2 ^ w ≤ 4 * H)
    (hp : ∀ m ≤ l.length, |((l.take m).map fun t => ∑ i, val b (t i)).sum| ≤ G)
    {R : ℝ → ℝ} (hR : Monotone R) {y : ℝ}
    (hy : certify R (val b (runUnit w c ew J l Acc.zero).num)
      (if (runUnit w c ew J l Acc.zero).flag = 0 then 0 else l.length * stepErr w n H)
      (if (runUnit w c ew J l Acc.zero).flag = 0 then 0 else l.length * stepErr w n H) = some y) :
    y = R (l.map fun t => ∑ i, val b (t i)).sum := by
  by_cases f : (runUnit w c ew J l Acc.zero).flag = 0
  · have e := unit_exact z b l hl ht f
    rw [if_pos f] at hy
    exact certify_sound hR (by rw [e]; simp) (by rw [e]; simp) hy
  · have e := run_loss z b H0 l.length hH l (j := 0) (good_zero w ew E b) (by simpa using hl) (by simp) (by simpa using hG)
      (by simp [Acc.zero, Acc.num, val]) ht hn (by simpa using hp)
    rw [zero_add] at e
    rw [if_neg f] at hy
    have := abs_le.mp e
    exact certify_sound hR (by linarith [this.2]) (by linarith [this.1]) hy

end KC.Hw

#print axioms KC.Hw.unit_never_wrong
