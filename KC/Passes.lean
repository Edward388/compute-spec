import KC.Bound

/-!
# Computing an undecided output again always ends

The products are taken in passes, largest exponents first: a pass takes the products whose exponent is less than `D` below the
largest one that is left; everything else enters as zero. Proved here: a pass that is narrow enough never raises the flag
(`narrow_no_flag`), after `E / D + 1` passes nothing is left (`left_empty`), and the registers of the passes add up to the exact
sum (`passes_exact`). So there is a last pass, and after it nothing is undecided. Not part of version 1.0.
-/

namespace KC.Hw

/-! ## Which products a pass takes -/
section bands
variable {ι : Type*} [DecidableEq ι] (D : ℕ) (e : ι → ℕ)

/-- What is left after one pass over `s`. -/
def rest (s : Finset ι) : Finset ι := s.filter fun i => e i + D ≤ s.sup e
/-- What is left after `k` passes. -/
def left (s : Finset ι) : ℕ → Finset ι
  | 0 => s
  | k + 1 => rest D e (left s k)
/-- What pass `k` takes. -/
def band (s : Finset ι) (k : ℕ) : Finset ι := left D e s k \ left D e s (k + 1)

theorem left_sub (s : Finset ι) (k : ℕ) : left D e s (k + 1) ⊆ left D e s k := Finset.filter_subset _ _

theorem rest_sup {s : Finset ι} (h : (rest D e s).Nonempty) : (rest D e s).sup e + D ≤ s.sup e := by
  obtain ⟨i, hi, h1⟩ := Finset.exists_mem_eq_sup _ h e
  rw [h1]; exact (Finset.mem_filter.mp hi).2

theorem left_sup (s : Finset ι) : ∀ k, (left D e s k).Nonempty → (left D e s k).sup e + k * D ≤ s.sup e := by
  intro k
  induction k with
  | zero => intro _; simp [left]
  | succ k ih =>
    intro h
    have a : (left D e s (k + 1)).sup e + D ≤ (left D e s k).sup e := rest_sup D e h
    have b := ih (h.mono (left_sub D e s k))
    have c : (k + 1) * D = k * D + D := by ring
    omega

/-- **The passes end**: with exponents up to `E`, nothing is left after `k` passes once `E < k * D`. -/
theorem left_empty {s : Finset ι} {E k : ℕ} (hE : ∀ i ∈ s, e i ≤ E) (hk : E < k * D) : left D e s k = ∅ := by
  by_contra q
  have a := left_sup D e s k (Finset.nonempty_iff_ne_empty.mpr q)
  have b : s.sup e ≤ E := Finset.sup_le hE
  omega

theorem left_sum (f : ι → ℝ) (s : Finset ι) (k : ℕ) :
    ∑ j ∈ Finset.range k, ∑ i ∈ band D e s j, f i + ∑ i ∈ left D e s k, f i = ∑ i ∈ s, f i := by
  induction k with
  | zero => simp [left]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, add_assoc]; congr 1
    exact Finset.sum_sdiff (left_sub D e s k)

theorem band_range {s : Finset ι} {k : ℕ} {i : ι} (h : i ∈ band D e s k) :
    i ∈ s ∧ e i ≤ (left D e s k).sup e ∧ (left D e s k).sup e < e i + D := by
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
  have sub : ∀ k, left D e s k ⊆ s := by
    intro k
    induction k with
    | zero => exact fun _ h => h
    | succ k ih => exact (left_sub D e s k).trans ih
  refine ⟨sub k h1, Finset.le_sup h1, ?_⟩
  by_contra q
  exact h2 (Finset.mem_filter.mpr ⟨h1, not_lt.mp q⟩)
end bands

/-! ## A narrow pass never raises the flag -/

/-- Normalizing cuts nothing if the sum is a multiple of `2^lo` and fits `w` bits above `lo`. -/
theorem renorm_exact {w c ew J n E L : ℕ} (z : Sizes w c ew J n E L) {mag e lo : ℕ} (hm : mag < 2 ^ (w + c)) (he : e + c < 2 ^ ew)
    (hd : 2 ^ lo ∣ mag * 2 ^ e) (hs : mag * 2 ^ e < 2 ^ (w + lo)) :
    let r := renorm natOps w c ew J mag e
    r.2.2 = 0 ∧ (r.1 = 0 ∨ r.2.1 ≤ lo) := by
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
  have a4' : v * 2 ^ f = mag * 2 ^ e * 2 ^ c := by
    refine a4.trans ?_
    show mag * 2 ^ (e + c) = _
    rw [pow_add]; ring
  have key : v = 0 ∨ f ≤ lo := by
    rcases a3 with q | q | q
    · exact Or.inl q
    · right; have : f < 1 := q; omega
    · right
      have q' : 2 ^ (w + c - 1) ≤ v := q
      have w1 := z.w1
      have x : 2 ^ (w + c - 1 + f) < 2 ^ (w + lo + c) := by
        calc 2 ^ (w + c - 1 + f) = 2 ^ (w + c - 1) * 2 ^ f := pow_add _ _ _
          _ ≤ v * 2 ^ f := Nat.mul_le_mul_right _ q'
          _ = mag * 2 ^ e * 2 ^ c := a4'
          _ < 2 ^ (w + lo) * 2 ^ c := Nat.mul_lt_mul_of_pos_right hs (by positivity)
          _ = 2 ^ (w + lo + c) := (pow_add _ _ _).symm
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp x
      omega
  have dv : 2 ^ c ∣ v := by
    rcases key with q | q
    · rw [q]; exact dvd_zero _
    · obtain ⟨y, hy⟩ := hd
      refine ⟨2 ^ (lo - f) * y, Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ f) ?_⟩
      rw [a4', hy, show 2 ^ lo = 2 ^ (lo - f) * 2 ^ f by rw [← pow_add]; congr 1; omega]; ring
  refine ⟨?_, ?_⟩
  · rw [r3, if_pos (Nat.div_mul_cancel dv)]; norm_num
  · rw [r1, r2]
    rcases key with q | q
    · left; rw [q]; simp
    · exact Or.inr q

/-- A term that needs no cut on the grid `2^lo`. -/
def OnGrid (lo : ℕ) (x : Num ℕ) : Prop := x.m = 0 ∨ (x.e ≤ lo ∧ 2 ^ lo ∣ x.m * 2 ^ x.e)

theorem onGrid_int {lo : ℕ} {x : Num ℕ} (h : OnGrid lo x) : ∃ Z : ℤ, val 0 x = Z * 2 ^ lo := by
  have : ∃ y : ℕ, x.m * 2 ^ x.e = 2 ^ lo * y := by
    rcases h with q | ⟨_, q⟩
    · exact ⟨0, by rw [q]; simp⟩
    · exact q
  obtain ⟨y, hy⟩ := this
  have hy' : (x.m : ℝ) * 2 ^ x.e = 2 ^ lo * y := by exact_mod_cast hy
  refine ⟨if x.s = 0 then y else -y, ?_⟩
  unfold val
  rw [add_zero, zpow_natCast, hy']
  split_ifs <;> push_cast <;> ring

theorem narrow_step {w c ew J n E L : ℕ} (z : Sizes w c ew J n E L) {k lo : ℕ} {S : ℝ} {a : Acc ℕ}
    (h : Good w ew E 0 k S a) (hk : k ≤ 2 ^ L) (t : Fin n → Num ℕ) (ht : ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E)
    (ha : a.flag = 0) (ga : OnGrid lo a.num) (gt : ∀ i, OnGrid lo (t i)) (hs : |S + ∑ i, val 0 (t i)| < 2 ^ w * 2 ^ lo) :
    (step natOps w c ew J a t).flag = 0 ∧ OnGrid lo (step natOps w c ew J a t).num := by
  obtain ⟨fits, topb⟩ := step_setup z h hk t ht
  set g : Cfg := ⟨w, ew, w, c⟩ with hg
  set u : Fin (n + 1) → Num ℕ := Fin.cons a.num t with hu
  have room := z.room
  have gu : ∀ i, OnGrid lo (u i) := by
    intro i; refine Fin.cases ga (fun i => gt i) i
  have exl : ∀ i, ex natOps g u i ≤ lo := by
    intro i; rw [ex_eq fits]; split_ifs with q
    · exact Nat.zero_le _
    · exact ((gu i).resolve_left q).1
  have tl : top natOps g u ≤ lo := by
    have z0 : natOps.lit g.ew 0 = 0 := by simp [natOps]
    have := fold_max_mem (w := g.ew) (ex natOps g u) (ex_lt fits)
    unfold top; rw [z0]
    rcases this with q | ⟨i, q⟩
    · rw [q]; exact Nat.zero_le _
    · rw [q]; exact exl i
  have l0 : ∀ i, lost natOps g u i = 0 := by
    intro i; by_contra q
    refine (lost_iff fits i).mp q ?_
    rw [kept_eq fits]
    refine Nat.div_mul_cancel ?_
    have gw : g.w - g.mw = 0 := Nat.sub_self w
    rw [gw, pow_zero, mul_one]
    rcases gu i with m0 | ⟨g1, g2⟩
    · rw [m0]; exact dvd_zero _
    · by_cases m0 : (u i).m = 0
      · rw [m0]; exact dvd_zero _
      rw [ex_eq fits, if_neg m0]
      have : 2 ^ (lo - (u i).e) ∣ (u i).m := by
        refine Nat.dvd_of_mul_dvd_mul_right (by positivity : 0 < 2 ^ (u i).e) ?_
        rw [← pow_add, Nat.sub_add_cancel g1]; exact g2
      exact (Nat.pow_dvd_pow 2 (by omega)).trans this
  set r := block natOps g u with hr
  have lp : r.lostPos = 0 := by
    by_contra q
    obtain ⟨i, hi⟩ := (orAll_ne _).mp q
    apply hi; rw [l0 i]; show (if (u i).s = 0 then 0 else 0 % 2 ^ 1) % 2 ^ 1 = 0; split_ifs <;> rfl
  have ln : r.lostNeg = 0 := by
    by_contra q
    obtain ⟨i, hi⟩ := (orAll_ne _).mp q
    apply hi; rw [l0 i]; show (if (u i).s = 0 then 0 % 2 ^ 1 else 0) % 2 ^ 1 = 0; split_ifs <;> rfl
  have rmag : r.mag < 2 ^ (w + c) := Nat.mod_lt _ (by positivity)
  have rexp : r.exp = top natOps g u := rfl
  have ulpe : ulp 0 g r.exp = 2 ^ r.exp := by
    unfold ulp; rw [← zpow_natCast]; congr 1; show (r.exp : ℤ) + 0 + (w : ℤ) - (w : ℤ) = _; ring
  have ov : out 0 g r = S + ∑ i, val 0 (t i) := by
    rw [out_eq fits 0]
    have : ∀ i, cutZero (ulp 0 g (top natOps g u)) (val 0 (u i)) = val 0 (u i) := by
      intro i; by_contra q; exact (kept_cut fits 0 i).2.mp q (l0 i)
    rw [Finset.sum_congr rfl fun i _ => this i, Fin.sum_univ_succ, ← h.exact ha]; rfl
  have absN : ((r.mag * 2 ^ r.exp : ℕ) : ℝ) = |S + ∑ i, val 0 (t i)| := by
    rw [← ov]; unfold out; rw [ulpe]
    have pos : (0:ℝ) ≤ r.mag * 2 ^ r.exp := by positivity
    push_cast
    split_ifs
    · rw [one_mul, abs_of_nonneg pos]
    · rw [neg_one_mul, abs_neg, abs_of_nonneg pos]
  have hN : r.mag * 2 ^ r.exp < 2 ^ (w + lo) := by
    rw [← absN] at hs; rw [pow_add]; exact_mod_cast hs
  have dN : 2 ^ lo ∣ r.mag * 2 ^ r.exp := by
    choose Z hZ using fun i => onGrid_int (gu i)
    have e1 : S + ∑ i, val 0 (t i) = ((∑ i, Z i : ℤ) : ℝ) * 2 ^ lo := by
      rw [← h.exact ha]
      have : ∑ i, val 0 (u i) = val 0 a.num + ∑ i, val 0 (t i) := by rw [Fin.sum_univ_succ]; rfl
      rw [← this, Finset.sum_congr rfl fun i _ => hZ i, ← Finset.sum_mul]; push_cast; rfl
    rw [e1, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 ^ lo), ← Int.cast_abs, Int.abs_eq_natAbs] at absN
    refine ⟨(∑ i, Z i).natAbs, ?_⟩
    have : r.mag * 2 ^ r.exp = (∑ i, Z i).natAbs * 2 ^ lo := by exact_mod_cast absN
    rw [this]; ring
  have hroom : r.exp + c < 2 ^ ew := by rw [rexp]; omega
  obtain ⟨x1, x2⟩ := renorm_exact z rmag hroom dN hN
  obtain ⟨_, _, _, _, n5, _⟩ := renorm_ok z rmag hroom
  have me := n5 x1
  constructor
  · show or1 natOps a.flag (or1 natOps (or1 natOps r.lostPos r.lostNeg) (renorm natOps w c ew J r.mag r.exp).2.2) = 0
    rw [ha, lp, ln, x1]; rfl
  · show (renorm natOps w c ew J r.mag r.exp).1 = 0 ∨ ((renorm natOps w c ew J r.mag r.exp).2.1 ≤ lo ∧
      2 ^ lo ∣ (renorm natOps w c ew J r.mag r.exp).1 * 2 ^ (renorm natOps w c ew J r.mag r.exp).2.1)
    rcases x2 with q | q
    · exact Or.inl q
    · exact Or.inr ⟨q, by rw [me]; exact dN⟩

theorem narrow_run {w c ew J n E L : ℕ} (z : Sizes w c ew J n E L) {lo : ℕ} (l : List (Fin n → Num ℕ)) :
    ∀ {k : ℕ} {S : ℝ} {a : Acc ℕ}, Good w ew E 0 k S a → k + l.length * n ≤ 2 ^ L →
      (∀ t ∈ l, ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E) → a.flag = 0 → OnGrid lo a.num → (∀ t ∈ l, ∀ i, OnGrid lo (t i)) →
      |S| + (l.map fun t => ∑ i, |val 0 (t i)|).sum < 2 ^ w * 2 ^ lo → (runUnit w c ew J l a).flag = 0 := by
  induction l with
  | nil => intro k S a _ _ _ ha _ _ _; exact ha
  | cons t l ih =>
    intro k S a h hk ht ha ga gt hs
    simp only [List.length_cons] at hk
    have e1 : (l.length + 1) * n = n + l.length * n := by ring
    rw [e1] at hk
    rw [List.map_cons, List.sum_cons] at hs
    have nn : 0 ≤ (l.map fun t => ∑ i, |val 0 (t i)|).sum :=
      List.sum_nonneg (by intro x hx; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact Finset.sum_nonneg fun i _ => abs_nonneg _)
    have tri : |S + ∑ i, val 0 (t i)| ≤ |S| + ∑ i, |val 0 (t i)| :=
      (abs_add_le _ _).trans (by have := Finset.abs_sum_le_sum_abs (fun i => val 0 (t i)) Finset.univ; linarith)
    obtain ⟨s1, s2⟩ := narrow_step z h (by omega) t (ht t (by simp)) ha ga (gt t (by simp)) (by linarith)
    exact ih (step_good z h (by omega) t (ht t (by simp))).1 (by omega) (fun t' h' => ht t' (by simp [h'])) s1 s2
      (fun t' h' => gt t' (by simp [h'])) (by linarith)

/-- **A narrow pass never raises the flag.** All terms are multiples of `2^lo`, none has an exponent above `lo`, and the sum of
their absolute values stays below `2^(w + lo)`. -/
theorem narrow_no_flag {w c ew J n E L : ℕ} (z : Sizes w c ew J n E L) {lo : ℕ} (l : List (Fin n → Num ℕ))
    (hl : l.length * n ≤ 2 ^ L) (ht : ∀ t ∈ l, ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E) (hg : ∀ t ∈ l, ∀ i, OnGrid lo (t i))
    (hs : (l.map fun t => ∑ i, |val 0 (t i)|).sum < 2 ^ w * 2 ^ lo) : (runUnit w c ew J l Acc.zero).flag = 0 :=
  narrow_run z l (good_zero w ew E 0) (by simpa using hl) ht rfl (Or.inl rfl) hg (by simpa using hs)

/-! ## All passes together -/

theorem place_m {w mw : ℕ} (hw : mw ≤ w) (h32 : w < 2 ^ 32) {x : Num ℕ} (hx : x.m < 2 ^ mw) :
    (place natOps w mw x).m = x.m * 2 ^ (w - mw) := by
  have lt : x.m * 2 ^ (w - mw) < 2 ^ w := by
    calc x.m * 2 ^ (w - mw) < 2 ^ mw * 2 ^ (w - mw) := Nat.mul_lt_mul_of_pos_right hx (by positivity)
      _ = 2 ^ w := by rw [← pow_add]; congr 1; omega
  show (x.m * 2 ^ ((w - mw) % 2 ^ 32)) % 2 ^ w = _
  rw [Nat.mod_eq_of_lt (by omega : w - mw < 2 ^ 32), Nat.mod_eq_of_lt lt]

/-- Pass `k`: the products of the band at their places, zeros elsewhere. `T` steps of `n` products with `mw`-bit significands. -/
def passList (w mw D T n : ℕ) (q : Fin T × Fin n → Num ℕ) (k : ℕ) : List (Fin n → Num ℕ) :=
  List.ofFn fun a : Fin T => fun i : Fin n =>
    if (a, i) ∈ band D (fun j => (q j).e) (Finset.univ.filter fun j => (q j).m ≠ 0) k then place natOps w mw (q (a, i)) else ⟨0, 0, 0⟩

/-- **Computing again always ends, and then the answer is exact.** `T` steps of `n` products with `mw`-bit significands and
exponents up to `E`; `D` with `2^D * (T * n) < 2^(w - mw + 1)`. No pass ever raises the flag, and after any `K` passes with
`E < K * D` the registers of the passes add up to the exact sum. -/
theorem passes_exact {w c ew J n E L mw D T K : ℕ} (z : Sizes w c ew J n E L) (hmw : mw ≤ w) (hl : T * n ≤ 2 ^ L)
    (q : Fin T × Fin n → Num ℕ) (hq : ∀ j, (q j).m < 2 ^ mw ∧ (q j).e ≤ E) (hD : 2 ^ D * (T * n) < 2 ^ (w - mw + 1))
    (hK : E < K * D) (b : ℤ) :
    (∀ k, (runUnit w c ew J (passList w mw D T n q k) Acc.zero).flag = 0) ∧
      ∑ k ∈ Finset.range K, val (b - ((w : ℤ) - mw)) (runUnit w c ew J (passList w mw D T n q k) Acc.zero).num = ∑ j, val b (q j) := by
  have w32 : w < 2 ^ 32 := by have := z.small; omega
  set s0 : Finset (Fin T × Fin n) := Finset.univ.filter fun j => (q j).m ≠ 0 with hs0
  set e : Fin T × Fin n → ℕ := fun j => (q j).e with he
  have w0 : 0 < 2 ^ w := by positivity
  have len : ∀ k, (passList w mw D T n q k).length = T := fun k => by unfold passList; simp
  have mem : ∀ k, ∀ t ∈ passList w mw D T n q k, ∀ i, ∃ a : Fin T, t i = if (a, i) ∈ band D e s0 k then place natOps w mw (q (a, i)) else ⟨0, 0, 0⟩ := by
    intro k t ht i
    obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).mp ht
    exact ⟨a, rfl⟩
  have rng : ∀ k, ∀ t ∈ passList w mw D T n q k, ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E := by
    intro k t ht i
    obtain ⟨a, ha⟩ := mem k t ht i
    rw [ha]; split_ifs
    · exact ⟨(place_val hmw w32 (hq _).1 0).2, (hq _).2⟩
    · exact ⟨w0, Nat.zero_le _⟩
  have sums : ∀ (f : Num ℕ → ℝ) (_ : f ⟨0, 0, 0⟩ = 0) (k : ℕ), ((passList w mw D T n q k).map fun t => ∑ i, f (t i)).sum
      = ∑ j ∈ band D e s0 k, f (place natOps w mw (q j)) := by
    intro f f0 k
    have pt : ∀ (a : Fin T) (i : Fin n), f (if (a, i) ∈ band D e s0 k then place natOps w mw (q (a, i)) else ⟨0, 0, 0⟩)
        = if (a, i) ∈ band D e s0 k then f (place natOps w mw (q (a, i))) else 0 := by
      intro a i; split_ifs
      · rfl
      · exact f0
    have e1 : ((passList w mw D T n q k).map fun t => ∑ i, f (t i)).sum
        = ∑ a : Fin T, ∑ i : Fin n, if (a, i) ∈ band D e s0 k then f (place natOps w mw (q (a, i))) else 0 := by
      unfold passList
      rw [List.map_ofFn, List.sum_ofFn]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => pt a i
    rw [e1, ← Fintype.sum_prod_type (f := fun j : Fin T × Fin n => if j ∈ band D e s0 k then f (place natOps w mw (q j)) else 0),
      Finset.sum_ite_mem, Finset.univ_inter]
  have noflag : ∀ k, (runUnit w c ew J (passList w mw D T n q k) Acc.zero).flag = 0 := by
    intro k
    set M := (left D e s0 k).sup e with hM
    have v0 : |val 0 (⟨0, 0, 0⟩ : Num ℕ)| = 0 := by simp [val]
    refine narrow_no_flag z (lo := M + (w - mw) + 1 - D) _ (by rw [len]; exact hl) (rng k) ?_ ?_
    · intro t ht i
      obtain ⟨a, ha⟩ := mem k t ht i
      rw [ha]; split_ifs with hb
      · obtain ⟨_, r1, r2⟩ := band_range D e hb
        have hTn : 0 < T * n := Nat.mul_pos (Fin.pos a) (Fin.pos i)
        have hD' : D < w - mw + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp ((Nat.le_mul_of_pos_right _ hTn).trans_lt hD)
        rw [← hM] at r1 r2
        right
        refine ⟨?_, ?_⟩
        · show e (a, i) ≤ _; omega
        · rw [place_m hmw w32 (hq _).1]
          show _ ∣ (q (a, i)).m * 2 ^ (w - mw) * 2 ^ e (a, i)
          rw [mul_assoc, ← pow_add]
          exact Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 (by omega)) _
      · exact Or.inl rfl
    · rw [sums (fun x => |val 0 x|) v0 k]
      rcases Finset.eq_empty_or_nonempty (band D e s0 k) with q0 | ⟨j0, hj0⟩
      · rw [q0, Finset.sum_empty]; positivity
      have hTn : 0 < T * n := Nat.mul_pos (Fin.pos j0.1) (Fin.pos j0.2)
      have hD' : D < w - mw + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp ((Nat.le_mul_of_pos_right _ hTn).trans_lt hD)
      have each : ∀ j ∈ band D e s0 k, |val 0 (place natOps w mw (q j))| ≤ 2 ^ w * 2 ^ M := by
        intro j hj
        rw [abs_val, add_zero, zpow_natCast]
        have x1 : ((place natOps w mw (q j)).m : ℝ) ≤ 2 ^ w := by exact_mod_cast (place_val hmw w32 (hq j).1 0).2.le
        have x2 : (2:ℝ) ^ (place natOps w mw (q j)).e ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) (band_range D e hj).2.1
        exact mul_le_mul x1 x2 (by positivity) (by positivity)
      have card : ((band D e s0 k).card : ℝ) ≤ T * n := by
        have : (band D e s0 k).card ≤ T * n := (Finset.card_le_univ _).trans (by simp)
        exact_mod_cast this
      have hD2 : (2:ℝ) ^ D * (T * n) < 2 ^ (w - mw + 1) := by exact_mod_cast hD
      have plo : (2:ℝ) ^ (M + (w - mw) + 1 - D) * 2 ^ D = 2 ^ M * 2 ^ (w - mw + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have pD : (0:ℝ) < 2 ^ D := by positivity
      have small : (T * n : ℝ) * 2 ^ M < 2 ^ (M + (w - mw) + 1 - D) := by
        refine lt_of_mul_lt_mul_right ?_ pD.le
        rw [plo]
        calc (T * n : ℝ) * 2 ^ M * 2 ^ D = 2 ^ M * (2 ^ D * (T * n)) := by ring
          _ < 2 ^ M * 2 ^ (w - mw + 1) := mul_lt_mul_of_pos_left hD2 (by positivity)
      calc ∑ j ∈ band D e s0 k, |val 0 (place natOps w mw (q j))| ≤ (band D e s0 k).card • ((2:ℝ) ^ w * 2 ^ M) :=
            Finset.sum_le_card_nsmul _ _ _ each
        _ = (band D e s0 k).card * ((2:ℝ) ^ w * 2 ^ M) := nsmul_eq_mul _ _
        _ ≤ (T * n) * ((2:ℝ) ^ w * 2 ^ M) := mul_le_mul_of_nonneg_right card (by positivity)
        _ = 2 ^ w * ((T * n) * 2 ^ M) := by ring
        _ < 2 ^ w * 2 ^ (M + (w - mw) + 1 - D) := mul_lt_mul_of_pos_left small (by positivity)
  refine ⟨noflag, ?_⟩
  have one : ∀ k, val (b - ((w : ℤ) - mw)) (runUnit w c ew J (passList w mw D T n q k) Acc.zero).num = ∑ j ∈ band D e s0 k, val b (q j) := by
    intro k
    rw [unit_exact z _ _ (by rw [len]; exact hl) (rng k) (noflag k), sums (val (b - ((w : ℤ) - mw))) (by simp [val]) k]
    exact Finset.sum_congr rfl fun j _ => (place_val hmw w32 (hq j).1 b).1
  rw [Finset.sum_congr rfl fun k _ => one k]
  have fin := left_sum D e (fun j => val b (q j)) s0 K
  rw [left_empty D e (s := s0) (E := E) (fun j _ => (hq j).2) hK, Finset.sum_empty, add_zero] at fin
  rw [fin, hs0]
  refine Finset.sum_filter_of_ne fun j _ h m0 => h ?_
  unfold val; rw [m0]; simp

/-- **bf16, window 36, 8 products per step.** For fewer than 2^13 = 8,192 products a pass can take exponents within `D = 8`, and 64 passes always suffice.
The bound is for the worst inputs; on the models we measured, 3 passes were the most. -/
theorem bf16_passes36 {T : ℕ} (hT : T * 8 < 2 ^ 13) (q : Fin T × Fin 8 → Num ℕ) (hq : ∀ j, (q j).m < 2 ^ 16 ∧ (q j).e ≤ 508) (b : ℤ) :
    (∀ k, (runUnit 36 4 10 5 (passList 36 16 8 T 8 q k) Acc.zero).flag = 0) ∧
      ∑ k ∈ Finset.range 64, val (b - 20) (runUnit 36 4 10 5 (passList 36 16 8 T 8 q k) Acc.zero).num = ∑ j, val b (q j) := by
  have := passes_exact (K := 64) (D := 8) bf16_sizes36 (by norm_num : 16 ≤ 36) (by omega) q hq (by norm_num; omega) (by norm_num) b
  norm_num at this ⊢; exact this

end KC.Hw

#print axioms KC.Hw.left_empty
#print axioms KC.Hw.narrow_no_flag
#print axioms KC.Hw.passes_exact
#print axioms KC.Hw.bf16_passes36
