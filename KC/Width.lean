import KC.Window

/-!
# The width a mixed-sign block needs, for any format and any number of terms

A unit aligns its terms to the largest one, keeps `w` bits, cuts toward zero and adds exactly.
Software sees the sum, the scale and one flag saying that something was lost. If the terms can
have both signs and there are at least three of them, software can name the rounded exact sum for
every input exactly when the window covers the full range of the format. The flag does not help.

`w` counts magnitude bits of one aligned term. Sign and carry bits are extra (`register_fits`).
The full range itself is well known: Desrentes, Dupont de Dinechin and de Dinechin (ARITH 2023,
doi 10.1109/ARITH58626.2023.00016, Table I) list
it for exact accumulators, 522 bits for bf16. The idea of the lower bound (cancel the two largest
terms, leave a tiny one) is classical. Our share is the machine-checked statement.
-/

namespace KC
variable {ι : Type*} [Fintype ι]

theorem cutZero_neg {q : ℝ} (hq : 0 < q) (x : ℝ) : cutZero q (-x) = -cutZero q x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have h1 : ¬ 0 ≤ x := not_le.mpr h
    have h2 : 0 ≤ -x := by linarith
    simp [cutZero, h1, h2, neg_div, Int.floor_neg]
  · simp [cutZero, h]
  · have h1 : 0 ≤ x := h.le
    have h2 : ¬ 0 ≤ -x := by linarith
    simp [cutZero, h1, h2, neg_div, Int.ceil_neg]

/-- Exponent of the largest term. -/
noncomputable def scale (t : ι → ℝ) : ℤ := Int.log 2 (⨆ i, |t i|) + 1

/-- Grid of the unit on input `t`. -/
noncomputable def grid (w : ℤ) (t : ι → ℝ) : ℝ := 2 ^ (scale t - w)

/-- What software sees: the sum of the cut terms, the scale, and whether anything was lost. -/
noncomputable def view (w : ℤ) (t : ι → ℝ) : ℝ × ℤ × Prop :=
  (∑ i, cutZero (grid w t) (t i), scale t, ∃ i, cutZero (grid w t) (t i) ≠ t i)

/-- Software can always name the answer: some rule turns the view into `R` of the exact sum. -/
def Decidable' (w : ℤ) (P : Set ℝ) (R : ℝ → ℝ) (ι : Type*) [Fintype ι] : Prop :=
  ∃ D : ℝ × ℤ × Prop → ℝ, ∀ t : ι → ℝ, (∀ i, t i ∈ P) → D (view w t) = R (∑ i, t i)

theorem le_sup (t : ι → ℝ) (i : ι) : |t i| ≤ ⨆ i, |t i| :=
  le_ciSup (f := fun i => |t i|) (Set.finite_range _).bddAbove i

/-- **Not decidable** when a term `x` falls below the grid set by a larger term `M`. -/
theorem not_decidable [DecidableEq ι] {w : ℤ} {P : Set ℝ} {R : ℝ → ℝ} {M x : ℝ} {i j l : ι}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (h0 : (0:ℝ) ∈ P) (hneg : ∀ y ∈ P, -y ∈ P)
    (hM : M ∈ P) (hx : x ∈ P) (xpos : 0 < x) (Mpos : 0 < M)
    (small : x < 2 ^ (Int.log 2 M + 1 - w)) (hR : R x ≠ R (-x)) : ¬ Decidable' w P R ι := by
  rintro ⟨D, hD⟩
  let f : ℝ → ι → ℝ := fun y a => if a = i then M else if a = j then -M else if a = l then y else 0
  have fi : ∀ y, f y i = M := fun y => by simp [f]
  have fj : ∀ y, f y j = -M := fun y => by simp [f, hij.symm]
  have fl : ∀ y, f y l = y := fun y => by simp [f, hil.symm, hjl.symm]
  have fo : ∀ y a, a ≠ i → a ≠ j → a ≠ l → f y a = 0 := fun y a h1 h2 h3 => by simp [f, h1, h2, h3]
  have mem : ∀ y ∈ P, ∀ a, f y a ∈ P := fun y hy a => by
    simp only [f]; split_ifs
    exacts [hM, hneg _ hM, hy, h0]
  have tot : ∀ g : ℝ → ℝ, g 0 = 0 → ∀ y, ∑ a, g (f y a) = g M + g (-M) + g y := fun g hg y => by
    have s : ({i, j, l} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset s (fun a _ ha => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      rw [fo y a ha.1 ha.2.1 ha.2.2, hg])]
    rw [Finset.sum_insert (by simp [hij, hil]), Finset.sum_insert (by simp [hjl]), Finset.sum_singleton,
      fi, fj, fl]; ring
  have ab : ∀ a, |f x a| = |f (-x) a| := fun a => by simp only [f]; split_ifs <;> simp
  have sc : scale (f x) = scale (f (-x)) := by unfold scale; simp only [ab]
  have big : x < grid w (f x) := by
    refine small.trans_le (zpow_le_zpow_right₀ (by norm_num) ?_)
    have h1 : M ≤ ⨆ a, |f x a| := by
      have := le_sup (f x) i; rwa [fi, abs_of_pos Mpos] at this
    have := Int.log_mono_right (b := 2) Mpos h1
    unfold scale; omega
  have gg : grid w (f (-x)) = grid w (f x) := by unfold grid; rw [sc]
  set q := grid w (f x)
  have qp : 0 < q := xpos.trans big
  have cx : cutZero q x = 0 := cutZero_drops q x qp xpos big
  have cn : cutZero q (-x) = 0 := by rw [cutZero_neg qp, cx, neg_zero]
  have c0 : cutZero q 0 = 0 := by simp [cutZero]
  have v : view w (f x) = view w (f (-x)) := by
    unfold view; rw [gg, ← sc]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · change ∑ a, cutZero q (f x a) = ∑ a, cutZero q (f (-x) a)
      rw [tot _ c0, tot _ c0, cx, cn]
    · change (∃ a, cutZero q (f x a) ≠ f x a) = (∃ a, cutZero q (f (-x) a) ≠ f (-x) a)
      refine propext ⟨fun _ => ⟨l, ?_⟩, fun _ => ⟨l, ?_⟩⟩
      · rw [fl, cn]; exact (neg_ne_zero.mpr xpos.ne').symm
      · rw [fl, cx]; exact xpos.ne
  have a := hD (f x) (mem x hx)
  have b := hD (f (-x)) (mem (-x) (hneg x hx))
  have s1 := tot id rfl x
  have s2 := tot id rfl (-x)
  simp only [id] at s1 s2
  rw [s1] at a; rw [s2] at b
  rw [v, b] at a
  apply hR
  simpa using a.symm

/-- The same with a fourth term `y` that sits on a rounding boundary: `R (y + x) ≠ R (y - x)`.
This covers real output formats, where `R x = R (-x) = 0` for tiny `x`. -/
theorem not_decidable_tie [DecidableEq ι] {w : ℤ} {P : Set ℝ} {R : ℝ → ℝ} {M x y : ℝ} {i j l m : ι}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (him : i ≠ m) (hjm : j ≠ m) (hlm : l ≠ m)
    (h0 : (0:ℝ) ∈ P) (hneg : ∀ y ∈ P, -y ∈ P) (hM : M ∈ P) (hx : x ∈ P) (hy : y ∈ P)
    (xpos : 0 < x) (Mpos : 0 < M) (small : x < 2 ^ (Int.log 2 M + 1 - w))
    (hR : R (y + x) ≠ R (y - x)) : ¬ Decidable' w P R ι := by
  rintro ⟨D, hD⟩
  let f : ℝ → ι → ℝ := fun z a =>
    if a = i then M else if a = j then -M else if a = l then z else if a = m then y else 0
  have fi : ∀ z, f z i = M := fun z => by simp [f]
  have fj : ∀ z, f z j = -M := fun z => by simp [f, hij.symm]
  have fl : ∀ z, f z l = z := fun z => by simp [f, hil.symm, hjl.symm]
  have fm : ∀ z, f z m = y := fun z => by simp [f, him.symm, hjm.symm, hlm.symm]
  have fo : ∀ z a, a ≠ i → a ≠ j → a ≠ l → a ≠ m → f z a = 0 := fun z a h1 h2 h3 h4 => by
    simp [f, h1, h2, h3, h4]
  have mem : ∀ z ∈ P, ∀ a, f z a ∈ P := fun z hz a => by
    simp only [f]; split_ifs
    exacts [hM, hneg _ hM, hz, hy, h0]
  have tot : ∀ g : ℝ → ℝ, g 0 = 0 → ∀ z, ∑ a, g (f z a) = g M + g (-M) + g z + g y := fun g hg z => by
    have s : ({i, j, l, m} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset s (fun a _ ha => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      rw [fo z a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2, hg])]
    rw [Finset.sum_insert (by simp [hij, hil, him]), Finset.sum_insert (by simp [hjl, hjm]),
      Finset.sum_insert (by simp [hlm]), Finset.sum_singleton, fi, fj, fl, fm]; ring
  have ab : ∀ a, |f x a| = |f (-x) a| := fun a => by simp only [f]; split_ifs <;> simp
  have sc : scale (f x) = scale (f (-x)) := by unfold scale; simp only [ab]
  have big : x < grid w (f x) := by
    refine small.trans_le (zpow_le_zpow_right₀ (by norm_num) ?_)
    have h1 : M ≤ ⨆ a, |f x a| := by
      have := le_sup (f x) i; rwa [fi, abs_of_pos Mpos] at this
    have := Int.log_mono_right (b := 2) Mpos h1
    unfold scale; omega
  have gg : grid w (f (-x)) = grid w (f x) := by unfold grid; rw [sc]
  set q := grid w (f x)
  have qp : 0 < q := xpos.trans big
  have cx : cutZero q x = 0 := cutZero_drops q x qp xpos big
  have cn : cutZero q (-x) = 0 := by rw [cutZero_neg qp, cx, neg_zero]
  have c0 : cutZero q 0 = 0 := by simp [cutZero]
  have v : view w (f x) = view w (f (-x)) := by
    unfold view; rw [gg, ← sc]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · change ∑ a, cutZero q (f x a) = ∑ a, cutZero q (f (-x) a)
      rw [tot _ c0, tot _ c0, cx, cn]
    · change (∃ a, cutZero q (f x a) ≠ f x a) = (∃ a, cutZero q (f (-x) a) ≠ f (-x) a)
      refine propext ⟨fun _ => ⟨l, ?_⟩, fun _ => ⟨l, ?_⟩⟩
      · rw [fl, cn]; exact (neg_ne_zero.mpr xpos.ne').symm
      · rw [fl, cx]; exact xpos.ne
  have a := hD (f x) (mem x hx)
  have b := hD (f (-x)) (mem (-x) (hneg x hx))
  have s1 := tot id rfl x
  have s2 := tot id rfl (-x)
  simp only [id] at s1 s2
  rw [s1] at a; rw [s2] at b
  rw [v, b] at a
  apply hR
  rw [show y + x = M + -M + x + y by ring, show y - x = M + -M + -x + y by ring]; exact a.symm

/-- The rounding tells apart two exact values that differ only in the smallest term `x`. -/
def Sees (P : Set ℝ) (R : ℝ → ℝ) (x : ℝ) (n : ℕ) : Prop :=
  (3 ≤ n ∧ R x ≠ R (-x)) ∨ (4 ≤ n ∧ ∃ y ∈ P, R (y + x) ≠ R (y - x))

/-- **Exact width, any term set, any length of at least 3.** All terms are multiples of `2^lo`, `2^lo`
itself is a term, and the largest term has exponent `k`. -/
theorem width_iff' [DecidableEq ι] {w k lo : ℤ} {P : Set ℝ} {R : ℝ → ℝ} {M : ℝ}
    (h0 : (0:ℝ) ∈ P) (hneg : ∀ y ∈ P, -y ∈ P) (hmul : ∀ y ∈ P, ∃ n : ℤ, y = n * 2 ^ lo)
    (hlo : (2:ℝ) ^ lo ∈ P) (hM : M ∈ P) (Mpos : 0 < M) (hk : Int.log 2 M + 1 = k)
    (hmax : ∀ y ∈ P, |y| ≤ M) (hR : Sees P R (2 ^ lo) (Fintype.card ι)) :
    Decidable' w P R ι ↔ k - w ≤ lo := by
  constructor
  · intro H
    by_contra h
    push_neg at h
    have small : (2:ℝ) ^ lo < 2 ^ (Int.log 2 M + 1 - w) := by
      rw [hk]; exact zpow_lt_zpow_right₀ (by norm_num) h
    rcases hR with ⟨h3, hR⟩ | ⟨h4, y, hy, hR⟩
    · obtain ⟨e⟩ := (Function.Embedding.nonempty_of_card_le (α := Fin 3) (β := ι) (by simpa using h3))
      exact not_decidable (i := e 0) (j := e 1) (l := e 2) (e.injective.ne (by decide))
        (e.injective.ne (by decide)) (e.injective.ne (by decide)) h0 hneg hM hlo (by positivity) Mpos
        small hR H
    · obtain ⟨e⟩ := (Function.Embedding.nonempty_of_card_le (α := Fin 4) (β := ι) (by simpa using h4))
      exact not_decidable_tie (i := e 0) (j := e 1) (l := e 2) (m := e 3) (e.injective.ne (by decide))
        (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
        (e.injective.ne (by decide)) (e.injective.ne (by decide)) h0 hneg hM hlo hy (by positivity) Mpos
        small hR H
  · intro h
    refine ⟨fun v => R v.1, fun t ht => ?_⟩
    change R (∑ i, cutZero (grid w t) (t i)) = _
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hz : t i = 0
    · simp [hz, cutZero]
    · have : Nonempty ι := ⟨i⟩
      have sp : 0 < ⨆ a, |t a| := (abs_pos.mpr hz).trans_le (le_sup t i)
      have sM : (⨆ a, |t a|) ≤ M := ciSup_le fun a => hmax _ (ht a)
      have hs : scale t ≤ k := by
        have := Int.log_mono_right (b := 2) sp sM
        unfold scale; omega
      obtain ⟨n, hn⟩ := hmul _ (ht i)
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ lo - (scale t - w) by omega)
      have e : (2:ℝ) ^ lo = ((2 ^ m : ℤ) : ℝ) * 2 ^ (scale t - w) := by
        push_cast; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
      have := cutZero_grid.fix (q := grid w t) (by unfold grid; positivity) (n * 2 ^ m)
      rw [hn, e, ← mul_assoc, ← Int.cast_mul]; exact this

/-- The version for three or more terms and a rounding that tells `2^lo` from `-2^lo`. -/
theorem width_iff [DecidableEq ι] (h3 : 3 ≤ Fintype.card ι) {w k lo : ℤ} {P : Set ℝ} {R : ℝ → ℝ} {M : ℝ}
    (h0 : (0:ℝ) ∈ P) (hneg : ∀ y ∈ P, -y ∈ P) (hmul : ∀ y ∈ P, ∃ n : ℤ, y = n * 2 ^ lo)
    (hlo : (2:ℝ) ^ lo ∈ P) (hM : M ∈ P) (Mpos : 0 < M) (hk : Int.log 2 M + 1 = k)
    (hmax : ∀ y ∈ P, |y| ≤ M) (hR : R (2 ^ lo) ≠ R (-2 ^ lo)) :
    Decidable' w P R ι ↔ k - w ≤ lo :=
  width_iff' h0 hneg hmul hlo hM Mpos hk hmax (Or.inl ⟨h3, hR⟩)

/-- **Sign and carries are extra.** `w` counts magnitude bits of one aligned term. The sum of `n`
cut terms is an integer `N` times the grid with `|N| ≤ n·2^w`, so a register that also holds the sum
needs `⌈log2 n⌉` carry bits (one more if `|N| = n·2^w` could occur) and a sign bit on top of `w`. -/
theorem register_fits [Nonempty ι] {w : ℤ} (hw : 0 ≤ w) (t : ι → ℝ) :
    ∃ N : ℤ, ∑ i, cutZero (grid w t) (t i) = N * grid w t ∧ |(N:ℝ)| ≤ Fintype.card ι * 2 ^ w := by
  have qp : 0 < grid w t := by unfold grid; positivity
  have each : ∀ i, ∃ n : ℤ, cutZero (grid w t) (t i) = n * grid w t ∧ |(n:ℝ)| ≤ 2 ^ w := fun i => by
    have b : |t i / grid w t| ≤ 2 ^ w := by
      rw [abs_div, abs_of_pos qp, div_le_iff₀ qp]
      refine (le_sup t i).trans ?_
      have h := (Int.lt_zpow_succ_log_self (b := 2) (by norm_num) (⨆ i, |t i|)).le
      have e : (2:ℝ) ^ w * grid w t = 2 ^ (Int.log 2 (⨆ i, |t i|) + 1) := by
        unfold grid scale; rw [← zpow_add₀ (by norm_num)]; congr 1; omega
      rw [e]; exact_mod_cast h
    obtain ⟨W, hW⟩ := Int.eq_ofNat_of_zero_le hw
    have zW : (2:ℝ) ^ w = ((2 ^ W : ℤ) : ℝ) := by rw [hW]; push_cast; simp
    rw [zW] at b ⊢
    have b' := abs_le.mp b
    by_cases h : 0 ≤ t i
    · refine ⟨⌊t i / grid w t⌋, by simp [cutZero, h], ?_⟩
      have h1 : 0 ≤ ⌊t i / grid w t⌋ := Int.floor_nonneg.mpr (div_nonneg h qp.le)
      rw [abs_of_nonneg (by exact_mod_cast h1)]
      exact (Int.floor_le _).trans b'.2
    · refine ⟨⌈t i / grid w t⌉, by simp [cutZero, h], ?_⟩
      have h1 : ⌈t i / grid w t⌉ ≤ 0 :=
        Int.ceil_le.mpr (by simpa using div_nonpos_of_nonpos_of_nonneg (not_le.mp h).le qp.le)
      rw [abs_of_nonpos (by exact_mod_cast h1)]
      linarith [Int.le_ceil (t i / grid w t), b'.1]
  choose n hn hb using each
  refine ⟨∑ i, n i, ?_, ?_⟩
  · push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => hn i
  · push_cast
    calc |∑ i, (n i : ℝ)| ≤ ∑ i, |(n i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, (2:ℝ) ^ w := Finset.sum_le_sum fun i _ => hb i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ## Products of a floating-point format -/

/-- Finite numbers with `p` significant bits and last-place exponents from `a` to `b`
(subnormals included): bf16 is `p = 8`, `a = -133`, `b = 120`. -/
def Floats (p : ℕ) (a b : ℤ) : Set ℝ := {x | ∃ m e : ℤ, |m| ≤ 2 ^ p - 1 ∧ a ≤ e ∧ e ≤ b ∧ x = m * 2 ^ e}

def Products (p : ℕ) (a b : ℤ) : Set ℝ := {z | ∃ x ∈ Floats p a b, ∃ y ∈ Floats p a b, z = x * y}

theorem log_of_bounds {M : ℝ} {k : ℤ} (hM : 0 < M) (lo : (2:ℝ) ^ (k - 1) ≤ M) (up : M < 2 ^ k) :
    Int.log 2 M + 1 = k := by
  have h1 := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) hM).mp (by exact_mod_cast up)
  have h2 := (Int.zpow_le_iff_le_log (b := 2) (by norm_num) hM).mp (by exact_mod_cast lo)
  omega

/-- **Width for a format.** With at least three products of mixed sign, a unit can always be
decided, with or without the lost flag, exactly when `w ≥ 2p + 2(b - a)`. -/
theorem format_width' [DecidableEq ι] {p : ℕ} (hp : 2 ≤ p) {a b w : ℤ} (hab : a ≤ b)
    {R : ℝ → ℝ} (hR : Sees (Products p a b) R (2 ^ (2 * a)) (Fintype.card ι)) :
    Decidable' w (Products p a b) R ι ↔ 2 * p + 2 * (b - a) ≤ w := by
  have p4 : (4:ℤ) ≤ 2 ^ p := by
    calc (4:ℤ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
  have r4 : (4:ℝ) ≤ 2 ^ p := by exact_mod_cast p4
  set M : ℝ := ((2 ^ p - 1) * 2 ^ b) * ((2 ^ p - 1) * 2 ^ b) with hM
  have bpos : (0:ℝ) < 2 ^ b := by positivity
  have xpos : (0:ℝ) < (2 ^ p - 1) * 2 ^ b := mul_pos (by linarith) bpos
  have fmax : ∀ x ∈ Floats p a b, |x| ≤ (2 ^ p - 1) * 2 ^ b := by
    rintro x ⟨m, e, hm, _, he, rfl⟩
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 2 ^ e by positivity)]
    have : |(m:ℝ)| ≤ 2 ^ p - 1 := by exact_mod_cast hm
    exact mul_le_mul this (zpow_le_zpow_right₀ (by norm_num) he) (by positivity) (by linarith)
  have fone : ∀ e, a ≤ e → e ≤ b → (2:ℝ) ^ e ∈ Floats p a b := fun e h1 h2 =>
    ⟨1, e, by rw [abs_one]; omega, h1, h2, by simp⟩
  have f0 : (0:ℝ) ∈ Floats p a b := ⟨0, a, by rw [abs_zero]; omega, le_rfl, hab, by simp⟩
  have ftop : ((2:ℝ) ^ p - 1) * 2 ^ b ∈ Floats p a b :=
    ⟨2 ^ p - 1, b, by rw [abs_of_nonneg (by omega)], hab, le_rfl, by push_cast; ring⟩
  have hlog : Int.log 2 M + 1 = 2 * p + 2 * b := by
    have up : M < 2 ^ (2 * (p:ℤ) + 2 * b) := by
      have : (2:ℝ) ^ (2 * (p:ℤ) + 2 * b) = (2 ^ p * 2 ^ b) * (2 ^ p * 2 ^ b) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; congr 1; ring
      rw [this]
      have : ((2:ℝ) ^ p - 1) * 2 ^ b < 2 ^ p * 2 ^ b := by linarith [sub_one_mul ((2:ℝ) ^ p) (2 ^ b)]
      exact mul_lt_mul'' this this xpos.le xpos.le
    have lo : (2:ℝ) ^ (2 * (p:ℤ) + 2 * b - 1) ≤ M := by
      have : (2:ℝ) ^ (2 * (p:ℤ) + 2 * b - 1) = (2 ^ p * 2 ^ p / 2) * (2 ^ b * 2 ^ b) := by
        rw [zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num), two_mul, two_mul, zpow_add₀ (by norm_num),
          zpow_add₀ (by norm_num), zpow_natCast]; ring
      rw [this, show M = ((2 ^ p - 1) * (2 ^ p - 1)) * (2 ^ b * 2 ^ b) by rw [hM]; ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    exact log_of_bounds (mul_pos xpos xpos) lo up
  have key := width_iff' (ι := ι) (w := w) (k := 2 * p + 2 * b) (lo := 2 * a) (P := Products p a b) (R := R) (M := M)
    ⟨0, f0, 0, f0, by simp⟩
    (by
      rintro y ⟨u, ⟨m, e, hm, h1, h2, rfl⟩, v, hv, rfl⟩
      exact ⟨-(m * 2 ^ e), ⟨-m, e, by rwa [abs_neg], h1, h2, by push_cast; ring⟩, v, hv, by ring⟩)
    (by
      rintro y ⟨u, ⟨m, e, _, h1, _, rfl⟩, v, ⟨n, f, _, h2, _, rfl⟩, rfl⟩
      obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ e + f - 2 * a by omega)
      refine ⟨m * n * 2 ^ c, ?_⟩
      have : (2:ℝ) ^ e * 2 ^ f = 2 ^ c * 2 ^ (2 * a) := by
        rw [← zpow_add₀ (by norm_num), ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
      push_cast
      calc (m:ℝ) * 2 ^ e * (n * 2 ^ f) = m * n * (2 ^ e * 2 ^ f) := by ring
        _ = _ := by rw [this]; ring)
    ⟨2 ^ a, fone a le_rfl hab, 2 ^ a, fone a le_rfl hab, by rw [← zpow_add₀ (by norm_num)]; congr 1; ring⟩
    ⟨_, ftop, _, ftop, rfl⟩ (mul_pos xpos xpos) hlog
    (by
      rintro y ⟨u, hu, v, hv, rfl⟩
      rw [abs_mul]; exact mul_le_mul (fmax u hu) (fmax v hv) (abs_nonneg _) xpos.le)
    hR
  rw [key]; constructor <;> intro h <;> omega

theorem format_width [DecidableEq ι] (h3 : 3 ≤ Fintype.card ι) {p : ℕ} (hp : 2 ≤ p) {a b w : ℤ} (hab : a ≤ b)
    {R : ℝ → ℝ} (hR : R (2 ^ (2 * a)) ≠ R (-2 ^ (2 * a))) :
    Decidable' w (Products p a b) R ι ↔ 2 * p + 2 * (b - a) ≤ w :=
  format_width' hp hab (Or.inl ⟨h3, hR⟩)

/-- bf16: 522 bits for three or more products, if the output rounding has unlimited exponent range. -/
theorem bf16_width [DecidableEq ι] (h3 : 3 ≤ Fintype.card ι) {w : ℤ} {R : ℝ → ℝ}
    (hR : R (2 ^ (2 * (-133) : ℤ)) ≠ R (-2 ^ (2 * (-133) : ℤ))) :
    Decidable' w (Products 8 (-133) 120) R ι ↔ 522 ≤ w := by
  rw [format_width h3 (by norm_num) (by norm_num) hR]; norm_num

/-- Rounding to a multiple of `d` separates `d/2 + x` from `d/2 - x`. -/
theorem tie_seen {d x : ℝ} (hd : 0 < d) (hx : 0 < x) (hx2 : x < d / 2) :
    (round ((d / 2 + x) / d) : ℝ) * d ≠ round ((d / 2 - x) / d) * d := by
  have e : x / d < 1 / 2 := by rw [div_lt_iff₀ hd]; linarith
  have e0 : 0 < x / d := div_pos hx hd
  have a : round ((d / 2 + x) / d) = 1 := by
    rw [round_eq, Int.floor_eq_iff]
    have : (d / 2 + x) / d = 1 / 2 + x / d := by field_simp
    rw [this]; push_cast; constructor <;> linarith
  have b : round ((d / 2 - x) / d) = 0 := by
    rw [round_eq, Int.floor_eq_iff]
    have : (d / 2 - x) / d = 1 / 2 - x / d := by field_simp
    rw [this]; push_cast; constructor <;> linarith
  rw [a, b]; simp [hd.ne']

/-- **Real output formats.** If near zero the output is rounded to the nearest multiple of its smallest
step `2^s` (as in bf16, `s = -133`, or fp32, `s = -149`), four or more products need the full width. -/
theorem format_width_out [DecidableEq ι] (h4 : 4 ≤ Fintype.card ι) {p : ℕ} (hp : 2 ≤ p) {a b w s : ℤ}
    (hab : a ≤ b) (s1 : 2 * a < s - 1) (s2 : s - 1 ≤ 2 * b) {R : ℝ → ℝ}
    (hR : ∀ z : ℝ, 0 ≤ z → z ≤ 2 ^ s → R z = round (z / 2 ^ s) * 2 ^ s) :
    Decidable' w (Products p a b) R ι ↔ 2 * p + 2 * (b - a) ≤ w := by
  refine format_width' hp hab (Or.inr ⟨h4, 2 ^ (s - 1), ?_, ?_⟩)
  · have p4 : (4:ℤ) ≤ 2 ^ p := by
      calc (4:ℤ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
    have fone : ∀ e, a ≤ e → e ≤ b → (2:ℝ) ^ e ∈ Floats p a b := fun e h1 h2 =>
      ⟨1, e, by rw [abs_one]; omega, h1, h2, by simp⟩
    refine ⟨2 ^ ((s - 1) / 2), fone _ (by omega) (by omega), 2 ^ (s - 1 - (s - 1) / 2),
      fone _ (by omega) (by omega), ?_⟩
    rw [← zpow_add₀ (by norm_num)]; congr 1; omega
  · have half : (2:ℝ) ^ (s - 1) = 2 ^ s / 2 := by rw [zpow_sub₀ (by norm_num), zpow_one]
    have dp : (0:ℝ) < 2 ^ s := by positivity
    have xp : (0:ℝ) < 2 ^ (2 * a) := by positivity
    have lt : (2:ℝ) ^ (2 * a) < 2 ^ s / 2 := by rw [← half]; exact zpow_lt_zpow_right₀ (by norm_num) s1
    rw [half, hR _ (by linarith) (by linarith), hR _ (by linarith) (by linarith)]
    exact tie_seen dp xp lt

/-- bf16 products, bf16 output with subnormals, four or more products: 522 bits. -/
theorem bf16_width_out [DecidableEq ι] (h4 : 4 ≤ Fintype.card ι) {w : ℤ} {R : ℝ → ℝ}
    (hR : ∀ z : ℝ, 0 ≤ z → z ≤ 2 ^ (-133 : ℤ) → R z = round (z / 2 ^ (-133 : ℤ)) * 2 ^ (-133 : ℤ)) :
    Decidable' w (Products 8 (-133) 120) R ι ↔ 522 ≤ w := by
  rw [format_width_out h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR]; norm_num

/-! ## "Right, or not sure" -/

open Classical in
/-- Answer only if every value within the known error gives the same rounded number. -/
noncomputable def certify (R : ℝ → ℝ) (s l u : ℝ) : Option ℝ :=
  if R (s - l) = R (s + u) then some (R (s - l)) else none

/-- It is never wrong: whatever it answers is the rounded exact value. -/
theorem certify_sound {R : ℝ → ℝ} (hR : Monotone R) {s l u x y : ℝ} (h1 : s - l ≤ x) (h2 : x ≤ s + u)
    (h : certify R s l u = some y) : y = R x := by
  unfold certify at h
  split_ifs at h with e
  have := Option.some.inj h
  have a := hR h1
  have b := hR h2
  rw [← this]; exact le_antisymm a (by rw [e]; exact b)

end KC

#print axioms KC.width_iff
#print axioms KC.width_iff'
#print axioms KC.register_fits
#print axioms KC.format_width_out
#print axioms KC.bf16_width_out
#print axioms KC.format_width
#print axioms KC.bf16_width
#print axioms KC.certify_sound
