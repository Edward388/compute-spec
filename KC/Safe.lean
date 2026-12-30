import KC.Bound

/-!
# A bound `H` that is always large enough

`unit_never_wrong` (`KC/Bound.lean`) needs a number `H` from outside. If `H` is too small, the interval is too narrow and a
wrong answer can be accepted without any sign of it. Ways to get a safe one; nothing is added to the circuit:

* `never_wrong_from_inputs`: `H = 2 * A`, where `A` is at least the sum of the absolute values of all products.
* `never_wrong_from_norms`: `A = X * Y`, where `X` is at least every `|x|` of the row and `Y` at least the sum of `|w|` of the
  column. With weights known in advance `Y` is computed once per column.

`never_wrong_of_total` is the general form; `total_le_euclid` says that Euclidean norms may be used for `A` too.
All allow any larger number, so software must round upwards when it computes them.
-/

namespace KC.Hw

theorem abs_sum_take_le {n : ℕ} (b : ℤ) (l : List (Fin n → Num ℕ)) (m : ℕ) :
    |((l.take m).map fun t => ∑ i, val b (t i)).sum| ≤ (l.map fun t => ∑ i, |val b (t i)|).sum := by
  induction l generalizing m with
  | nil => simp
  | cons t l ih =>
    have nn : 0 ≤ (l.map fun t => ∑ i, |val b (t i)|).sum :=
      List.sum_nonneg (by intro x hx; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact Finset.sum_nonneg fun i _ => abs_nonneg _)
    cases m with
    | zero => simp only [List.take_zero, List.map_nil, List.sum_nil, abs_zero, List.map_cons, List.sum_cons]
              exact add_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) nn
    | succ m =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) (ih m))

theorem abs_le_total {n : ℕ} (b : ℤ) (l : List (Fin n → Num ℕ)) {t : Fin n → Num ℕ} (ht : t ∈ l) (i : Fin n) :
    |val b (t i)| ≤ (l.map fun t => ∑ i, |val b (t i)|).sum := by
  refine (Finset.single_le_sum (f := fun i => |val b (t i)|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans ?_
  exact List.single_le_sum (by intro x hx; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact Finset.sum_nonneg fun i _ => abs_nonneg _)
    _ (List.mem_map.mpr ⟨t, ht, rfl⟩)

/-- Any `A` at least the sum of the absolute products, and any `H` with room for the error itself (`hH`), are safe.
`hm`: products of normal numbers have one of their two top bits set (no subnormal inputs, zero is fine). -/
theorem never_wrong_of_total {w c ew J n E L : ℕ} (z : Sizes w c ew J n E L) (b : ℤ) (l : List (Fin n → Num ℕ))
    (hl : l.length * n ≤ 2 ^ L) (ht : ∀ t ∈ l, ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E)
    (hm : ∀ t ∈ l, ∀ i, (t i).m = 0 ∨ 2 ^ w ≤ 4 * (t i).m) {A H : ℝ}
    (hA : (l.map fun t => ∑ i, |val b (t i)|).sum ≤ A) (hH : A + l.length * stepErr w n H ≤ H) (hAH : A ≤ H)
    {R : ℝ → ℝ} (hR : Monotone R) {y : ℝ} :
    let r := runUnit w c ew J l Acc.zero
    let err : ℝ := if r.flag = 0 then 0 else l.length * stepErr w n H
    certify R (val b r.num) err err = some y → y = R (l.map fun t => ∑ i, val b (t i)).sum := by
  intro r err hy
  have A0 : 0 ≤ A := (abs_nonneg _).trans ((abs_sum_take_le b l 0).trans hA)
  refine unit_never_wrong z b l hl ht (G := A) (H := H) A0 (A0.trans hAH) hH ?_ (fun m _ => (abs_sum_take_le b l m).trans hA) hR hy
  intro t h i
  rcases hm t h i with q | q
  · exact Or.inl q
  · right; right
    have q' : (2:ℝ) ^ w ≤ 4 * (t i).m := by exact_mod_cast q
    have v := ((abs_le_total b l h i).trans hA).trans hAH
    rw [abs_val] at v
    have p : (0:ℝ) < 2 ^ (((t i).e : ℤ) + b) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left q' p.le]

/-- **A safe `H` from the inputs:** `H = 2 * A`, with `A` at least the sum of the absolute values of all products.
`hT` holds for window 36 and 8 products per step up to 904 million steps. -/
theorem never_wrong_from_inputs {w c ew J n E L : ℕ} (z : Sizes w c ew J n E L) (b : ℤ) (l : List (Fin n → Num ℕ))
    (hl : l.length * n ≤ 2 ^ L) (ht : ∀ t ∈ l, ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E)
    (hm : ∀ t ∈ l, ∀ i, (t i).m = 0 ∨ 2 ^ w ≤ 4 * (t i).m) (hT : 2 * (l.length * (4 * (n + 1) + 2)) ≤ 2 ^ w) {A : ℝ}
    (hA : (l.map fun t => ∑ i, |val b (t i)|).sum ≤ A) {R : ℝ → ℝ} (hR : Monotone R) {y : ℝ} :
    let r := runUnit w c ew J l Acc.zero
    let err : ℝ := if r.flag = 0 then 0 else l.length * stepErr w n (2 * A)
    certify R (val b r.num) err err = some y → y = R (l.map fun t => ∑ i, val b (t i)).sum := by
  have A0 : 0 ≤ A := (abs_nonneg _).trans ((abs_sum_take_le b l 0).trans hA)
  refine never_wrong_of_total z b l hl ht hm hA ?_ (by linarith) hR
  have wp : (0:ℝ) < 2 ^ w := by positivity
  have hT' : 2 * ((l.length : ℝ) * (4 * (n + 1) + 2)) ≤ 2 ^ w := by exact_mod_cast hT
  have : (l.length : ℝ) * stepErr w n (2 * A) ≤ A := by
    unfold stepErr
    rw [← mul_div_assoc, div_le_iff₀ wp]; nlinarith
  linarith

/-- Largest entry of the row times the sum of the absolute weights bounds the sum of the absolute products. `L` lists the factors. -/
theorem total_le_norms {n : ℕ} (b : ℤ) {l : List (Fin n → Num ℕ)} {L : List (Fin n → ℝ × ℝ)}
    (hL : List.Forall₂ (fun t f => ∀ i, val b (t i) = (f i).1 * (f i).2) l L) {X : ℝ} (hX : ∀ f ∈ L, ∀ i, |(f i).1| ≤ X) :
    (l.map fun t => ∑ i, |val b (t i)|).sum ≤ X * (L.map fun f => ∑ i, |(f i).2|).sum := by
  induction hL with
  | nil => simp
  | @cons t f l L h _ ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    refine add_le_add ?_ (ih fun f' h' => hX f' (by simp [h']))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [h i, abs_mul]; exact mul_le_mul_of_nonneg_right (hX f (by simp) i) (abs_nonneg _)

/-- **A safe `H` from the weights and the largest input:** `H = 2 * X * Y`. -/
theorem never_wrong_from_norms {w c ew J n E K : ℕ} (z : Sizes w c ew J n E K) (b : ℤ) (l : List (Fin n → Num ℕ))
    (hl : l.length * n ≤ 2 ^ K) (ht : ∀ t ∈ l, ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E)
    (hm : ∀ t ∈ l, ∀ i, (t i).m = 0 ∨ 2 ^ w ≤ 4 * (t i).m) (hT : 2 * (l.length * (4 * (n + 1) + 2)) ≤ 2 ^ w)
    {L : List (Fin n → ℝ × ℝ)} (hL : List.Forall₂ (fun t f => ∀ i, val b (t i) = (f i).1 * (f i).2) l L) {X Y : ℝ} (hX0 : 0 ≤ X)
    (hX : ∀ f ∈ L, ∀ i, |(f i).1| ≤ X) (hY : (L.map fun f => ∑ i, |(f i).2|).sum ≤ Y) {R : ℝ → ℝ} (hR : Monotone R) {y : ℝ} :
    let r := runUnit w c ew J l Acc.zero
    let err : ℝ := if r.flag = 0 then 0 else l.length * stepErr w n (2 * (X * Y))
    certify R (val b r.num) err err = some y → y = R (l.map fun t => ∑ i, val b (t i)).sum :=
  never_wrong_from_inputs z b l hl ht hm hT ((total_le_norms b hL hX).trans (mul_le_mul_of_nonneg_left hY hX0)) hR

/-- Euclidean norms also bound the sum of the absolute products (Cauchy-Schwarz): with `U`, `V` at least the sums of squares of the
row and of the column, `A = sqrt U * sqrt V` may be used in `never_wrong_of_total`. -/
theorem total_le_euclid {n : ℕ} (b : ℤ) {l : List (Fin n → Num ℕ)} {L : List (Fin n → ℝ × ℝ)}
    (hL : List.Forall₂ (fun t f => ∀ i, val b (t i) = (f i).1 * (f i).2) l L) :
    (l.map fun t => ∑ i, |val b (t i)|).sum
      ≤ √(L.map fun f => ∑ i, (f i).1 ^ 2).sum * √(L.map fun f => ∑ i, (f i).2 ^ 2).sum := by
  have nn : ∀ (g : ℝ × ℝ → ℝ) (L : List (Fin n → ℝ × ℝ)), 0 ≤ (L.map fun f => ∑ i, (g (f i)) ^ 2).sum := fun g L =>
    List.sum_nonneg (by intro x hx; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact Finset.sum_nonneg fun i _ => sq_nonneg _)
  induction hL with
  | nil => simp
  | @cons t f l L h _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have one : ∑ i, |val b (t i)| ≤ √(∑ i, (f i).1 ^ 2) * √(∑ i, (f i).2 ^ 2) := by
      have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |(f i).1|) (fun i => |(f i).2|)
      simp only [sq_abs] at this
      refine (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)).trans this
      rw [h i, abs_mul]
    have p1 : 0 ≤ ∑ i, (f i).1 ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have p2 : 0 ≤ ∑ i, (f i).2 ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have q1 := nn (fun x => x.1) L
    have q2 := nn (fun x => x.2) L
    refine (add_le_add one ih).trans ?_
    rw [← Real.sqrt_mul (add_nonneg p1 q1)]
    refine Real.le_sqrt_of_sq_le ?_
    have s1 := Real.sq_sqrt p1; have s2 := Real.sq_sqrt p2; have s3 := Real.sq_sqrt q1; have s4 := Real.sq_sqrt q2
    set x1 := √(∑ i, (f i).1 ^ 2); set x2 := √(∑ i, (f i).2 ^ 2)
    set y1 := √(L.map fun f => ∑ i, (f i).1 ^ 2).sum; set y2 := √(L.map fun f => ∑ i, (f i).2 ^ 2).sum
    rw [← s1, ← s2, ← s3, ← s4]
    nlinarith [sq_nonneg (x1 * y2 - y1 * x2)]

/-- **`H = 1.02 * |x| * |w|` with Euclidean norms is safe** as long as `51 * T * (4(n+1) + 2) <= 2^w`. This is the `H` behind our published
"not sure" rates. For window 36 and 8 products per step: up to 35 million steps, far beyond `bf16_sizes36`. `U`, `V`: at least the sums of squares. -/
theorem never_wrong_euclid {w c ew J n E K : ℕ} (z : Sizes w c ew J n E K) (b : ℤ) (l : List (Fin n → Num ℕ))
    (hl : l.length * n ≤ 2 ^ K) (ht : ∀ t ∈ l, ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E)
    (hm : ∀ t ∈ l, ∀ i, (t i).m = 0 ∨ 2 ^ w ≤ 4 * (t i).m) (hT : 51 * (l.length * (4 * (n + 1) + 2)) ≤ 2 ^ w)
    {L : List (Fin n → ℝ × ℝ)} (hL : List.Forall₂ (fun t f => ∀ i, val b (t i) = (f i).1 * (f i).2) l L) {U V : ℝ}
    (hU : (L.map fun f => ∑ i, (f i).1 ^ 2).sum ≤ U) (hV : (L.map fun f => ∑ i, (f i).2 ^ 2).sum ≤ V)
    {R : ℝ → ℝ} (hR : Monotone R) {y : ℝ} :
    let r := runUnit w c ew J l Acc.zero
    let err : ℝ := if r.flag = 0 then 0 else l.length * stepErr w n (1.02 * (√U * √V))
    certify R (val b r.num) err err = some y → y = R (l.map fun t => ∑ i, val b (t i)).sum := by
  have A0 : 0 ≤ √U * √V := by positivity
  refine never_wrong_of_total z b l hl ht hm ((total_le_euclid b hL).trans
    (mul_le_mul (Real.sqrt_le_sqrt hU) (Real.sqrt_le_sqrt hV) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) ?_ (by linarith) hR
  have wp : (0:ℝ) < 2 ^ w := by positivity
  have hT' : 51 * ((l.length : ℝ) * (4 * (n + 1) + 2)) ≤ 2 ^ w := by exact_mod_cast hT
  have : (l.length : ℝ) * stepErr w n (1.02 * (√U * √V)) ≤ 0.02 * (√U * √V) := by
    unfold stepErr
    rw [← mul_div_assoc, div_le_iff₀ wp]; nlinarith
  linarith

/-! ## The norms computed in fp32 -/

/-- A sum in any order: leaves are the exact squares, every node is one addition. A plain loop is a chain. -/
inductive STree
  | leaf (v : ℝ)
  | node (l r : STree)

namespace STree
/-- Exact sum. -/
def sum : STree → ℝ | leaf v => v | node l r => l.sum + r.sum
/-- Computed sum: every square and every addition is rounded by `fl`. -/
def comp (fl : ℝ → ℝ) : STree → ℝ | leaf v => fl v | node l r => fl (l.comp fl + r.comp fl)
/-- Most roundings on the way from a square to the result: at most the number of entries for a loop, about its logarithm for a balanced tree. -/
def depth : STree → ℕ | leaf _ => 1 | node l r => max l.depth r.depth + 1
/-- Leaves are not negative, and each rounding that really happens loses at most the fraction `u`. This is where "no overflow and no
underflow" enters: it is asked only for the numbers that occur. -/
def Ok (fl : ℝ → ℝ) (u : ℝ) : STree → Prop
  | leaf v => 0 ≤ v ∧ (1 - u) * v ≤ fl v
  | node l r => l.Ok fl u ∧ r.Ok fl u ∧ (1 - u) * (l.comp fl + r.comp fl) ≤ fl (l.comp fl + r.comp fl)

theorem comp_ge {fl : ℝ → ℝ} {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) : ∀ s : STree, s.Ok fl u → 0 ≤ s.sum ∧ (1 - u) ^ s.depth * s.sum ≤ s.comp fl
  | leaf v, h => ⟨h.1, by simpa [depth, sum, comp] using h.2⟩
  | node l r, h => by
    obtain ⟨l0, l1⟩ := comp_ge u0 u1 l h.1
    obtain ⟨r0, r1⟩ := comp_ge u0 u1 r h.2.1
    have p0 : 0 ≤ 1 - u := by linarith
    have p1 : 1 - u ≤ 1 := by linarith
    refine ⟨add_nonneg l0 r0, le_trans ?_ h.2.2⟩
    have a1 : (1 - u) ^ max l.depth r.depth * l.sum ≤ l.comp fl :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p0 p1 (le_max_left _ _)) l0).trans l1
    have a2 : (1 - u) ^ max l.depth r.depth * r.sum ≤ r.comp fl :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p0 p1 (le_max_right _ _)) r0).trans r1
    show (1 - u) ^ (max l.depth r.depth + 1) * (l.sum + r.sum) ≤ _
    calc (1 - u) ^ (max l.depth r.depth + 1) * (l.sum + r.sum)
        = (1 - u) * ((1 - u) ^ max l.depth r.depth * l.sum + (1 - u) ^ max l.depth r.depth * r.sum) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add a1 a2) p0
end STree

/-- **The norms may be computed in fp32.** `sx`, `sw`: how the two sums of squares are added up, in any order, with at most `d` roundings
in a row. `hH`: two square roots, their product, the constant 1.02 and the last product, five more roundings. With `(2d + 5) * u <= 1/100`
(fp32, `u = 2^-24`: `d` up to 83,883) the computed `H` is safe as long as `128 * T * (4(n+1) + 2) <= 2^w`. -/
theorem never_wrong_euclid_computed {w c ew J n E K : ℕ} (z : Sizes w c ew J n E K) (b : ℤ) (l : List (Fin n → Num ℕ))
    (hl : l.length * n ≤ 2 ^ K) (ht : ∀ t ∈ l, ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E)
    (hm : ∀ t ∈ l, ∀ i, (t i).m = 0 ∨ 2 ^ w ≤ 4 * (t i).m) (hT : 128 * (l.length * (4 * (n + 1) + 2)) ≤ 2 ^ w)
    {L : List (Fin n → ℝ × ℝ)} (hL : List.Forall₂ (fun t f => ∀ i, val b (t i) = (f i).1 * (f i).2) l L)
    {fl : ℝ → ℝ} {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) {sx sw : STree} (ox : sx.Ok fl u) (ow : sw.Ok fl u)
    (hx : sx.sum = (L.map fun f => ∑ i, (f i).1 ^ 2).sum) (hw : sw.sum = (L.map fun f => ∑ i, (f i).2 ^ 2).sum)
    {d : ℕ} (dx : sx.depth ≤ d) (dw : sw.depth ≤ d) (hd : (2 * d + 5 : ℕ) * u ≤ 1 / 100) {H : ℝ}
    (hH : 1.02 * (1 - u) ^ 5 * (√(sx.comp fl) * √(sw.comp fl)) ≤ H) {R : ℝ → ℝ} (hR : Monotone R) {y : ℝ} :
    let r := runUnit w c ew J l Acc.zero
    let err : ℝ := if r.flag = 0 then 0 else l.length * stepErr w n H
    certify R (val b r.num) err err = some y → y = R (l.map fun t => ∑ i, val b (t i)).sum := by
  have p0 : 0 ≤ 1 - u := by linarith
  have p1 : 1 - u ≤ 1 := by linarith
  have root : ∀ s : STree, s.Ok fl u → s.depth ≤ d → (1 - u) ^ d * √s.sum ≤ √(s.comp fl) := by
    intro s o ds
    obtain ⟨s0, s1⟩ := STree.comp_ge u0 u1 s o
    have q0 : 0 ≤ (1 - u) ^ d := pow_nonneg p0 _
    have q1 : (1 - u) ^ d ≤ 1 := pow_le_one₀ p0 p1
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt s0]
    calc ((1 - u) ^ d) ^ 2 * s.sum ≤ (1 - u) ^ d * s.sum := mul_le_mul_of_nonneg_right (by nlinarith) s0
      _ ≤ (1 - u) ^ s.depth * s.sum := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p0 p1 ds) s0
      _ ≤ _ := s1
  set A := √sx.sum * √sw.sum with hA
  have A0 : 0 ≤ A := by positivity
  have prodge : ((1 - u) ^ d * (1 - u) ^ d) * A ≤ √(sx.comp fl) * √(sw.comp fl) := by
    calc ((1 - u) ^ d * (1 - u) ^ d) * A = ((1 - u) ^ d * √sx.sum) * ((1 - u) ^ d * √sw.sum) := by rw [hA]; ring
      _ ≤ _ := mul_le_mul (root sx ox dx) (root sw ow dw) (by positivity) (Real.sqrt_nonneg _)
  have bern : (99 / 100 : ℝ) ≤ (1 - u) ^ (2 * d + 5) := by
    have := one_add_mul_le_pow (show (-2:ℝ) ≤ -u by linarith) (2 * d + 5)
    rw [show (1:ℝ) + -u = 1 - u by ring] at this
    linarith
  have big : 1.0098 * A ≤ H := by
    refine le_trans ?_ hH
    calc 1.0098 * A = 1.02 * (99 / 100) * A := by ring
      _ ≤ 1.02 * (1 - u) ^ (2 * d + 5) * A := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bern (by norm_num)) A0
      _ = 1.02 * (1 - u) ^ 5 * (((1 - u) ^ d * (1 - u) ^ d) * A) := by rw [show 2 * d + 5 = 5 + d + d by ring, pow_add, pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left prodge (by positivity)
  have H0 : 0 ≤ H := le_trans (by positivity) big
  refine never_wrong_of_total z b l hl ht hm (A := A) ?_ ?_ (by linarith) hR
  · rw [hA, hx, hw]; exact total_le_euclid b hL
  · have wp : (0:ℝ) < 2 ^ w := by positivity
    have hT' : 128 * ((l.length : ℝ) * (4 * (n + 1) + 2)) ≤ 2 ^ w := by exact_mod_cast hT
    have : (l.length : ℝ) * stepErr w n H ≤ H / 128 := by
      unfold stepErr
      rw [← mul_div_assoc, div_le_iff₀ wp]; nlinarith
    linarith

/-- Most steps of 8 products for which these conditions hold, windows 36 and 38: exact norms 35,458,966 and 141,835,865; norms computed in fp32
14,128,181 and 56,512,727. `bf16_sizes36` and `bf16_sizes38` stop at 131,072 steps. -/
theorem euclid_steps (T : ℕ) :
    (51 * (T * (4 * (8 + 1) + 2)) ≤ 2 ^ 36 ↔ T ≤ 35458966) ∧ (51 * (T * (4 * (8 + 1) + 2)) ≤ 2 ^ 38 ↔ T ≤ 141835865) ∧
    (128 * (T * (4 * (8 + 1) + 2)) ≤ 2 ^ 36 ↔ T ≤ 14128181) ∧ (128 * (T * (4 * (8 + 1) + 2)) ≤ 2 ^ 38 ↔ T ≤ 56512727) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

end KC.Hw

#print axioms KC.Hw.never_wrong_of_total
#print axioms KC.Hw.never_wrong_from_inputs
#print axioms KC.Hw.never_wrong_from_norms
#print axioms KC.Hw.total_le_euclid
#print axioms KC.Hw.never_wrong_euclid
#print axioms KC.Hw.never_wrong_euclid_computed
#print axioms KC.Hw.euclid_steps
