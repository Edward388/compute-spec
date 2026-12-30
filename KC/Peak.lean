import KC.Bound

/-!
# Next version: the circuit keeps the largest scale it has used

`peakStep` has one more exponent in the register. The error bound is then read from the registers alone and no number has to be
supplied from outside (`never_wrong_peak`). Not part of version 1.0.
-/

namespace KC.Hw

/-- One step of the unit that also keeps the largest scale used so far. -/
def peakStep {β : Type} (o : Ops β) (w c ew J : ℕ) {n : ℕ} (a : Acc β) (pk : β) (t : Fin n → Num β) : Acc β × β :=
  (step o w c ew J a t, o.max ew pk (top o ⟨w, ew, w, c⟩ (Fin.cons a.num t : Fin (n + 1) → Num β)))

/-- The scale of a register; a zero has none. -/
def scaleOf (a : Acc ℕ) : ℕ := if a.m = 0 then 0 else a.e

/-- One step moves the register from the exact value by less than one unit of the scale per term, plus one unit of the new scale. -/
theorem step_loss_scale {w c ew J n E L : ℕ} (z : Sizes w c ew J n E L) {b : ℤ} {k : ℕ} {S : ℝ} {a : Acc ℕ}
    (h : Good w ew E b k S a) (hk : k ≤ 2 ^ L) (t : Fin n → Num ℕ) (ht : ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E) {M : ℕ}
    (h1 : top natOps ⟨w, ew, w, c⟩ (Fin.cons a.num t : Fin (n + 1) → Num ℕ) ≤ M) (h2 : scaleOf (step natOps w c ew J a t) ≤ M) :
    |val b (step natOps w c ew J a t).num - (val b a.num + ∑ i, val b (t i))| ≤ (n + 2) * 2 ^ ((M : ℤ) + b) := by
  obtain ⟨fits, topb⟩ := step_setup z h hk t ht
  set g : Cfg := ⟨w, ew, w, c⟩ with hg
  set u : Fin (n + 1) → Num ℕ := Fin.cons a.num t with hu
  have room := z.room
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
  have mono : ∀ x : ℕ, x ≤ M → (2:ℝ) ^ ((x : ℤ) + b) ≤ 2 ^ ((M : ℤ) + b) := fun x hx =>
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  set q := ulp b g (top natOps g u) with hq
  have q0 : 0 < q := by rw [hq]; unfold ulp; positivity
  have qM : q ≤ 2 ^ ((M : ℤ) + b) := by rw [hq, ulpe]; exact mono _ h1
  have sumu : ∑ i, val b (u i) = val b a.num + ∑ i, val b (t i) := by rw [Fin.sum_univ_succ]; rfl
  have cutloss : |out b g r - ∑ i, val b (u i)| ≤ (n + 1) * 2 ^ ((M : ℤ) + b) := by
    rw [out_eq fits b, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => ((cutZero_grid.err q0 _).le.trans qM : |cutZero q (val b (u i)) - val b (u i)| ≤ _)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; exact le_rfl
  have outv : out b g r = (if r.neg = 0 then 1 else -1) * (r.mag * 2 ^ ((r.exp : ℤ) + b)) := by unfold out; rw [ulpe]
  have va : val b a'.num = (if r.neg = 0 then 1 else -1) * (((a'.m : ℕ) : ℝ) * 2 ^ ((a'.e : ℤ) + b)) := by rw [← s']; rfl
  have sg : |(if r.neg = 0 then (1:ℝ) else -1)| = 1 := by split_ifs <;> simp
  have pb : (0:ℝ) < 2 ^ b := by positivity
  have r4 : (a'.m : ℝ) * 2 ^ a'.e ≤ r.mag * 2 ^ r.exp := by rw [m', e']; exact_mod_cast n4
  have back : |val b a'.num - out b g r| ≤ 2 ^ ((M : ℤ) + b) := by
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
      have sc : a'.e ≤ M := by
        push Not at c0
        have : scaleOf a' = a'.e := if_neg c0.1
        rw [← this]; exact h2
      refine (mul_le_mul_of_nonneg_right (by linarith : (r.mag : ℝ) * 2 ^ r.exp - a'.m * 2 ^ a'.e ≤ 2 ^ a'.e) pb.le).trans ?_
      have := mono _ sc
      rwa [zpow_add₀ (by norm_num), zpow_natCast] at this
  have tri := abs_add_le (val b a'.num - out b g r) (out b g r - ∑ i, val b (u i))
  rw [sub_add_sub_cancel] at tri
  rw [sumu] at tri cutloss
  linarith

/-- The unit that keeps the largest scale, after a list of blocks. -/
def runPeak (w c ew J : ℕ) {n : ℕ} (l : List (Fin n → Num ℕ)) (a : Acc ℕ × ℕ) : Acc ℕ × ℕ :=
  l.foldl (fun a t => peakStep natOps w c ew J a.1 a.2 t) a

/-- Keeping the largest scale changes nothing else. -/
theorem runPeak_fst (w c ew J : ℕ) {n : ℕ} (l : List (Fin n → Num ℕ)) : ∀ a : Acc ℕ × ℕ,
    (runPeak w c ew J l a).1 = runUnit w c ew J l a.1 := by
  induction l with
  | nil => intro a; rfl
  | cons t l ih => intro a; exact ih _

theorem peak_loss {w c ew J n E L : ℕ} (z : Sizes w c ew J n E L) (b : ℤ) (l : List (Fin n → Num ℕ)) :
    ∀ {k j : ℕ} {S : ℝ} {a : Acc ℕ} {pk : ℕ}, Good w ew E b k S a → pk < 2 ^ ew → k + l.length * n ≤ 2 ^ L →
      (∀ t ∈ l, ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E) →
      |val b a.num - S| ≤ j * ((n + 2) * 2 ^ (((max pk (scaleOf a) : ℕ) : ℤ) + b)) →
      |val b (runPeak w c ew J l (a, pk)).1.num - (S + (l.map fun t => ∑ i, val b (t i)).sum)|
        ≤ (j + l.length : ℕ) * ((n + 2) * 2 ^ (((max (runPeak w c ew J l (a, pk)).2 (scaleOf (runPeak w c ew J l (a, pk)).1) : ℕ) : ℤ) + b)) := by
  induction l with
  | nil => intro k j S a pk _ _ _ _ hd; simpa [runPeak] using hd
  | cons t l ih =>
    intro k j S a pk h hpk hk ht hd
    simp only [List.length_cons] at hk
    have e1 : (l.length + 1) * n = n + l.length * n := by ring
    rw [e1] at hk
    have ht0 := ht t (by simp)
    obtain ⟨fits, _⟩ := step_setup z h (by omega) t ht0
    set u : Fin (n + 1) → Num ℕ := Fin.cons a.num t with hu
    have ts := top_spec fits
    set tp := top natOps ⟨w, ew, w, c⟩ u with htp
    have tlt : tp < 2 ^ ew := ts.1
    set a' := step natOps w c ew J a t with ha'
    have pk' : (peakStep natOps w c ew J a pk t).2 = max pk tp := Nat.mod_eq_of_lt (Nat.max_lt.mpr ⟨hpk, tlt⟩)
    have run : runPeak w c ew J (t :: l) (a, pk) = runPeak w c ew J l (a', max pk tp) := by
      show runPeak w c ew J l (peakStep natOps w c ew J a pk t) = _
      rw [← pk']; rfl
    have old : scaleOf a ≤ tp := by have := ts.2 0; rw [ex_eq fits] at this; exact this
    set M := max (max pk tp) (scaleOf a') with hM
    have M1 : max pk (scaleOf a) ≤ M := max_le ((le_max_left _ _).trans (le_max_left _ _)) (old.trans ((le_max_right _ _).trans (le_max_left _ _)))
    have sl := step_loss_scale z h (by omega) t ht0 (M := M) ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _)
    have sg := (step_good z h (by omega) t ht0).1
    have mono : (2:ℝ) ^ (((max pk (scaleOf a) : ℕ) : ℤ) + b) ≤ 2 ^ ((M : ℤ) + b) :=
      zpow_le_zpow_right₀ (by norm_num) (by have : ((max pk (scaleOf a) : ℕ) : ℤ) ≤ (M : ℤ) := by exact_mod_cast M1
                                            omega)
    have hd' : |val b a'.num - (S + ∑ i, val b (t i))| ≤ ((j + 1 : ℕ) : ℝ) * ((n + 2) * 2 ^ ((M : ℤ) + b)) := by
      have := abs_add_le (val b a'.num - (val b a.num + ∑ i, val b (t i))) (val b a.num - S)
      rw [show val b a'.num - (val b a.num + ∑ i, val b (t i)) + (val b a.num - S) = val b a'.num - (S + ∑ i, val b (t i)) by ring] at this
      have o : |val b a.num - S| ≤ j * ((n + 2) * 2 ^ ((M : ℤ) + b)) :=
        hd.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mono (by positivity)) (by positivity))
      push_cast; linarith
    have r := ih (j := j + 1) sg (Nat.max_lt.mpr ⟨hpk, tlt⟩) (by omega) (fun t' h' => ht t' (by simp [h'])) hd'
    have e3 : S + ((t :: l).map fun t => ∑ i, val b (t i)).sum = S + ∑ i, val b (t i) + (l.map fun t => ∑ i, val b (t i)).sum := by
      rw [List.map_cons, List.sum_cons]; ring
    rw [run, e3, show j + (t :: l).length = j + 1 + l.length by rw [List.length_cons]; ring]
    exact r

/-- **Never wrong, with nothing supplied from outside.** The unit also keeps the largest scale `pk` it has used. With the flag on,
software takes the error to be `T * (n+2) * 2^M`, where `M` is the larger of `pk` and the exponent in the register. Every
answer it then gives is the correctly rounded exact sum. No bound on the inputs has to be known. -/
theorem never_wrong_peak {w c ew J n E L : ℕ} (z : Sizes w c ew J n E L) (b : ℤ) (l : List (Fin n → Num ℕ))
    (hl : l.length * n ≤ 2 ^ L) (ht : ∀ t ∈ l, ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E) {R : ℝ → ℝ} (hR : Monotone R) {y : ℝ} :
    let r := runPeak w c ew J l (Acc.zero, 0)
    let err : ℝ := if r.1.flag = 0 then 0 else l.length * ((n + 2) * 2 ^ (((max r.2 r.1.e : ℕ) : ℤ) + b))
    certify R (val b r.1.num) err err = some y → y = R (l.map fun t => ∑ i, val b (t i)).sum := by
  intro r err hy
  have r1 : r.1 = runUnit w c ew J l Acc.zero := runPeak_fst w c ew J l _
  by_cases f : r.1.flag = 0
  · have e := unit_exact z b l hl ht (by rw [← r1]; exact f)
    rw [← r1] at e
    have e0 : err = 0 := if_pos f
    rw [e0] at hy
    exact certify_sound hR (by rw [e]; simp) (by rw [e]; simp) hy
  · have e := peak_loss z b l (k := 0) (j := 0) (pk := 0) (good_zero w ew E b) (by positivity) (by simpa using hl) ht
      (by simp [Acc.zero, Acc.num, val])
    rw [zero_add, zero_add] at e
    have sc : scaleOf r.1 ≤ r.1.e := by unfold scaleOf; split_ifs <;> omega
    have mm : (2:ℝ) ^ (((max r.2 (scaleOf r.1) : ℕ) : ℤ) + b) ≤ 2 ^ (((max r.2 r.1.e : ℕ) : ℤ) + b) :=
      zpow_le_zpow_right₀ (by norm_num) (by
        have : ((max r.2 (scaleOf r.1) : ℕ) : ℤ) ≤ ((max r.2 r.1.e : ℕ) : ℤ) := by exact_mod_cast max_le_max le_rfl sc
        omega)
    have e0 : err = l.length * ((n + 2) * 2 ^ (((max r.2 r.1.e : ℕ) : ℤ) + b)) := if_neg f
    have e2 : |val b r.1.num - (l.map fun t => ∑ i, val b (t i)).sum| ≤ err := by
      rw [e0]; exact e.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mm (by positivity)) (by positivity))
    have := abs_le.mp e2
    exact certify_sound hR (by linarith [this.2]) (by linarith [this.1]) hy

end KC.Hw

#print axioms KC.Hw.never_wrong_peak
