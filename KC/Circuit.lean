import KC.Sound

/-!
# A circuit, bit by bit

`block` below is a circuit: it only uses the operations in `Ops`, each with a stated bit width.
Read with `natOps` it is a function on bit vectors (numbers below `2^width`), which the theorems are
about. Read with `vOps` (file `Emit.lean`) the same definition prints Verilog.

It multiplies pairs of small floating-point numbers, aligns the products to the largest exponent,
keeps `w` bits, cuts toward zero and adds. It reports two flags: something was cut from a positive
product, something was cut from a negative one.
-/

namespace KC.Hw

/-- The gates. The first number is the width of the result in bits. -/
structure Ops (β : Type) where
  lit : ℕ → ℕ → β
  add : ℕ → β → β → β
  sub : ℕ → β → β → β
  mul : ℕ → β → β → β
  shl : ℕ → β → β → β
  shr : ℕ → β → β → β
  max : ℕ → β → β → β
  mux : ℕ → β → β → β → β
  eq : β → β → β
  lt : β → β → β

/-- What the gates do, on numbers. All results are reduced modulo `2^width`, as in Verilog. -/
def natOps : Ops ℕ where
  lit w n := n % 2 ^ w
  add w a b := (a + b) % 2 ^ w
  sub w a b := (a + (2 ^ w - b % 2 ^ w)) % 2 ^ w
  mul w a b := (a * b) % 2 ^ w
  shl w a b := (a * 2 ^ b) % 2 ^ w
  shr w a b := (a / 2 ^ b) % 2 ^ w
  max w a b := (Nat.max a b) % 2 ^ w
  mux w c a b := (if c = 0 then b else a) % 2 ^ w
  eq a b := if a = b then 1 else 0
  lt a b := if a < b then 1 else 0

/-- Sign, significand, exponent of the last place. -/
structure Num (β : Type) where
  s : β
  m : β
  e : β

/-- Widths: `mw` significand and `ew` exponent bits of a product, `w` window, `c` carry bits. -/
structure Cfg where
  mw : ℕ
  ew : ℕ
  w : ℕ
  c : ℕ

structure Out (β : Type) where
  neg : β
  mag : β
  exp : β
  lostPos : β
  lostNeg : β

variable {β : Type}

/-- Exact product of two numbers with `p`-bit significands and `x`-bit exponents. -/
def prod (o : Ops β) (p x : ℕ) (a b : Num β) : Num β where
  s := o.eq (o.eq a.s b.s) (o.lit 1 0)
  m := o.mul (2 * p) a.m b.m
  e := o.add (x + 1) a.e b.e

def fold (n : ℕ) (f : Fin n → β) (op : β → β → β) (z : β) : β := (List.finRange n).foldr (fun i r => op (f i) r) z

def orAll (o : Ops β) {n : ℕ} (f : Fin n → β) : β := fold n f (fun a r => o.mux 1 a (o.lit 1 1) r) (o.lit 1 0)

section
variable (o : Ops β) (g : Cfg) {n : ℕ} (t : Fin n → Num β)
/-- A zero term does not take part in choosing the scale. -/
def ex (i : Fin n) : β := o.mux g.ew (o.eq (t i).m (o.lit g.mw 0)) (o.lit g.ew 0) (t i).e
def top : β := fold n (ex o g t) (o.max g.ew) (o.lit g.ew 0)
def dist (i : Fin n) : β := o.sub g.ew (top o g t) (ex o g t i)
/-- The term at the top of the window, before it is moved to its place. -/
def wide (i : Fin n) : β := o.shl g.w (t i).m (o.lit 32 (g.w - g.mw))
def kept (i : Fin n) : β := o.shr g.w (wide o g t i) (dist o g t i)
/-- Something is cut from term `i`: some bit `k` is 1 and lies below the shift distance. No second shifter is needed. -/
def lost (i : Fin n) : β :=
  orAll o fun k : Fin g.w => o.mux 1 (o.shr 1 (wide o g t i) (o.lit 32 k)) (o.lt (o.lit 32 k) (dist o g t i)) (o.lit 1 0)
def pos : β := fold n (fun i => o.mux g.w (t i).s (o.lit g.w 0) (kept o g t i)) (o.add (g.w + g.c)) (o.lit (g.w + g.c) 0)
def neg : β := fold n (fun i => o.mux g.w (t i).s (kept o g t i) (o.lit g.w 0)) (o.add (g.w + g.c)) (o.lit (g.w + g.c) 0)
/-- The circuit. -/
def block : Out β where
  neg := o.lt (pos o g t) (neg o g t)
  mag := o.mux (g.w + g.c) (o.lt (pos o g t) (neg o g t)) (o.sub (g.w + g.c) (neg o g t) (pos o g t)) (o.sub (g.w + g.c) (pos o g t) (neg o g t))
  exp := top o g t
  lostPos := orAll o fun i => o.mux 1 (t i).s (o.lit 1 0) (lost o g t i)
  lostNeg := orAll o fun i => o.mux 1 (t i).s (lost o g t i) (o.lit 1 0)
end

/-! ## What the circuit computes -/

theorem fold_max {n w : ℕ} (f : Fin n → ℕ) (hf : ∀ i, f i < 2 ^ w) :
    fold n f (natOps.max w) 0 < 2 ^ w ∧ ∀ i, f i ≤ fold n f (natOps.max w) 0 := by
  have key : ∀ l : List (Fin n), l.foldr (fun i r => natOps.max w (f i) r) 0 < 2 ^ w ∧
      ∀ i ∈ l, f i ≤ l.foldr (fun i r => natOps.max w (f i) r) 0 := by
    intro l
    induction l with
    | nil => exact ⟨by simp, by simp⟩
    | cons a l ih =>
      have e : (a :: l).foldr (fun i r => natOps.max w (f i) r) 0
          = Nat.max (f a) (l.foldr (fun i r => natOps.max w (f i) r) 0) := by
        simp only [List.foldr_cons]
        exact Nat.mod_eq_of_lt (Nat.max_lt.mpr ⟨hf a, ih.1⟩)
      rw [e]
      refine ⟨Nat.max_lt.mpr ⟨hf a, ih.1⟩, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with h | h
      · rw [h]; exact Nat.le_max_left _ _
      · exact (ih.2 i h).trans (Nat.le_max_right _ _)
  exact ⟨(key _).1, fun i => (key _).2 i (List.mem_finRange i)⟩

theorem fold_add {n w c : ℕ} (hn : n ≤ 2 ^ c) (f : Fin n → ℕ) (hf : ∀ i, f i < 2 ^ w) :
    fold n f (natOps.add (w + c)) 0 = ∑ i, f i ∧ (∑ i, f i) < 2 ^ (w + c) ∨ n = 0 := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · exact Or.inr h0
  left
  have key : ∀ l : List (Fin n), l.length ≤ n → l.foldr (fun i r => natOps.add (w + c) (f i) r) 0 = (l.map f).sum ∧
      (l.map f).sum ≤ l.length * (2 ^ w - 1) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hl
      have hl' : l.length + 1 ≤ n := by simpa using hl
      obtain ⟨h1, h2⟩ := ih (by omega)
      have ha := hf a
      have b : f a + (l.map f).sum ≤ (l.length + 1) * (2 ^ w - 1) := by
        have : (l.length + 1) * (2 ^ w - 1) = l.length * (2 ^ w - 1) + (2 ^ w - 1) := by ring
        omega
      have lt : f a + (l.map f).sum < 2 ^ (w + c) := by
        have h3 : (l.length + 1) * (2 ^ w - 1) ≤ 2 ^ c * (2 ^ w - 1) := Nat.mul_le_mul_right _ (hl'.trans hn)
        have h4 : 2 ^ c * (2 ^ w - 1) < 2 ^ c * 2 ^ w := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        have h5 : 2 ^ (w + c) = 2 ^ c * 2 ^ w := by rw [pow_add, mul_comm]
        omega
      constructor
      · simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        rw [h1]; exact Nat.mod_eq_of_lt lt
      · simpa using b
  have k := key (List.finRange n) (by simp)
  have e : ((List.finRange n).map f).sum = ∑ i, f i := (Fin.sum_univ_def f).symm
  rw [e] at k
  refine ⟨k.1, ?_⟩
  have h3 : n * (2 ^ w - 1) ≤ 2 ^ c * (2 ^ w - 1) := Nat.mul_le_mul_right _ hn
  have h4 : 2 ^ c * (2 ^ w - 1) < 2 ^ c * 2 ^ w := Nat.mul_lt_mul_of_pos_left (by have := hf ⟨0, h0⟩; omega) (by positivity)
  have h5 : 2 ^ (w + c) = 2 ^ c * 2 ^ w := by rw [pow_add, mul_comm]
  have := k.2
  simp only [List.length_finRange] at this
  omega

theorem orAll_ne {n : ℕ} (f : Fin n → ℕ) : orAll natOps f ≠ 0 ↔ ∃ i, f i ≠ 0 := by
  have key : ∀ l : List (Fin n), l.foldr (fun i r => natOps.mux 1 (f i) (natOps.lit 1 1) r) 0 < 2 ∧
      (l.foldr (fun i r => natOps.mux 1 (f i) (natOps.lit 1 1) r) 0 ≠ 0 ↔ ∃ i ∈ l, f i ≠ 0) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldr_cons, List.mem_cons, exists_eq_or_imp]
      by_cases h : f a = 0
      · have e : natOps.mux 1 (f a) (natOps.lit 1 1) (l.foldr (fun i r => natOps.mux 1 (f i) (natOps.lit 1 1) r) 0)
            = l.foldr (fun i r => natOps.mux 1 (f i) (natOps.lit 1 1) r) 0 := by
          simp only [natOps, h, if_true]; exact Nat.mod_eq_of_lt (by simpa [natOps] using ih.1)
        rw [e]; exact ⟨ih.1, by rw [ih.2]; simp [h]⟩
      · have e : natOps.mux 1 (f a) (natOps.lit 1 1) (l.foldr (fun i r => natOps.mux 1 (f i) (natOps.lit 1 1) r) 0) = 1 := by
          simp [natOps, h]
        rw [e]; exact ⟨by norm_num, by simp [h]⟩
  have k := (key (List.finRange n)).2
  have z : natOps.lit 1 0 = 0 := by simp [natOps]
  unfold orAll fold
  rw [z, k]; simp

/-- Inputs fit their widths. -/
structure Fits (g : Cfg) {n : ℕ} (t : Fin n → Num ℕ) : Prop where
  m : ∀ i, (t i).m < 2 ^ g.mw
  e : ∀ i, (t i).e < 2 ^ g.ew
  w : g.mw ≤ g.w
  small : g.w < 2 ^ 32
  n : n ≤ 2 ^ g.c

section
variable {g : Cfg} {n : ℕ} {t : Fin n → Num ℕ}

theorem ex_eq (h : Fits g t) (i : Fin n) : ex natOps g t i = if (t i).m = 0 then 0 else (t i).e := by
  have := h.e i
  by_cases z : (t i).m = 0
  · simp [ex, natOps, z]
  · simp [ex, natOps, z, Nat.mod_eq_of_lt this]

theorem ex_lt (h : Fits g t) (i : Fin n) : ex natOps g t i < 2 ^ g.ew := by
  rw [ex_eq h]; split_ifs
  · positivity
  · exact h.e i

theorem top_spec (h : Fits g t) : top natOps g t < 2 ^ g.ew ∧ ∀ i, ex natOps g t i ≤ top natOps g t := by
  have z : natOps.lit g.ew 0 = 0 := by simp [natOps]
  unfold top; rw [z]; exact fold_max _ (ex_lt h)

theorem dist_eq (h : Fits g t) (i : Fin n) : dist natOps g t i = top natOps g t - ex natOps g t i := by
  obtain ⟨h1, h2⟩ := top_spec h
  have h2 := h2 i
  have h3 := ex_lt h i
  unfold dist
  simp only [natOps] at *
  rw [Nat.mod_eq_of_lt h3]
  have e : ∀ a b k : ℕ, b ≤ a → a < k → (a + (k - b)) % k = a - b := fun a b k hb ha => by
    rw [show a + (k - b) = (a - b) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  exact e _ _ _ h2 h1

theorem wide_eq (h : Fits g t) (i : Fin n) :
    wide natOps g t i = (t i).m * 2 ^ (g.w - g.mw) ∧ (t i).m * 2 ^ (g.w - g.mw) < 2 ^ g.w := by
  have lt : (t i).m * 2 ^ (g.w - g.mw) < 2 ^ g.w := by
    have e : 2 ^ g.w = 2 ^ g.mw * 2 ^ (g.w - g.mw) := by rw [← pow_add]; congr 1; have := h.w; omega
    rw [e]; exact Nat.mul_lt_mul_of_pos_right (h.m i) (by positivity)
  refine ⟨?_, lt⟩
  have s : (g.w - g.mw) % 2 ^ 32 = g.w - g.mw := Nat.mod_eq_of_lt (by have := h.small; omega)
  simp only [wide, natOps, s]; exact Nat.mod_eq_of_lt lt

theorem kept_eq (h : Fits g t) (i : Fin n) :
    kept natOps g t i = (t i).m * 2 ^ (g.w - g.mw) / 2 ^ (top natOps g t - ex natOps g t i) := by
  obtain ⟨h1, h2⟩ := wide_eq h i
  have : kept natOps g t i = wide natOps g t i / 2 ^ dist natOps g t i % 2 ^ g.w := rfl
  rw [this, h1, dist_eq h]
  exact Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt h2)

theorem kept_lt (h : Fits g t) (i : Fin n) : kept natOps g t i < 2 ^ g.w := by
  rw [kept_eq h]; exact (Nat.div_le_self _ _).trans_lt (wide_eq h i).2

/-- A number has a nonzero remainder modulo `2^d` exactly when one of its lowest `d` bits is 1. -/
theorem mod_ne_iff (A d : ℕ) : A % 2 ^ d ≠ 0 ↔ ∃ k < d, A / 2 ^ k % 2 = 1 := by
  constructor
  · intro h; by_contra q; push Not at q
    apply h; clear h
    induction d with
    | zero => simp [Nat.mod_one]
    | succ d ih =>
      rw [Nat.mod_pow_succ, ih (fun k hk => q k (by omega))]
      have := q d (by omega)
      have z : A / 2 ^ d % 2 = 0 := by omega
      rw [z]; simp
  · rintro ⟨k, hk, hb⟩ h
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
    have e : A = 2 ^ k * (2 * (2 ^ (d - k - 1) * q)) := by
      rw [hq, ← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add]; congr 2; omega
    rw [e, Nat.mul_div_cancel_left _ (by positivity), Nat.mul_mod_right] at hb
    exact absurd hb (by norm_num)

theorem lost_lt (_h : Fits g t) (i : Fin n) : lost natOps g t i < 2 := by
  unfold lost orAll fold
  cases List.finRange g.w with
  | nil => show 0 % 2 ^ 1 < 2; norm_num
  | cons _ _ => exact Nat.mod_lt _ (by norm_num)

theorem lost_iff (h : Fits g t) (i : Fin n) : lost natOps g t i ≠ 0 ↔
    kept natOps g t i * 2 ^ (top natOps g t - ex natOps g t i) ≠ (t i).m * 2 ^ (g.w - g.mw) := by
  set A := (t i).m * 2 ^ (g.w - g.mw) with hA
  set d := top natOps g t - ex natOps g t i with hd
  have hw := (wide_eq h i).1
  have lA : A < 2 ^ g.w := (wide_eq h i).2
  have bit : ∀ k : Fin g.w, natOps.mux 1 (natOps.shr 1 (wide natOps g t i) (natOps.lit 32 k))
      (natOps.lt (natOps.lit 32 k) (dist natOps g t i)) (natOps.lit 1 0) ≠ 0 ↔ A / 2 ^ (k : ℕ) % 2 = 1 ∧ (k : ℕ) < d := by
    intro k
    have k32 : (k : ℕ) % 2 ^ 32 = k := Nat.mod_eq_of_lt (k.2.trans h.small)
    have e : natOps.mux 1 (natOps.shr 1 (wide natOps g t i) (natOps.lit 32 k)) (natOps.lt (natOps.lit 32 k) (dist natOps g t i))
        (natOps.lit 1 0) = (if A / 2 ^ (k : ℕ) % 2 = 0 then 0 else if (k : ℕ) < d then 1 else 0) % 2 := by
      show (if wide natOps g t i / 2 ^ ((k : ℕ) % 2 ^ 32) % 2 ^ 1 = 0 then 0 % 2 ^ 1 else
        if (k : ℕ) % 2 ^ 32 < dist natOps g t i then 1 else 0) % 2 ^ 1 = _
      rw [k32, hw, dist_eq h, pow_one]
    rw [e]
    have two : A / 2 ^ (k : ℕ) % 2 = 0 ∨ A / 2 ^ (k : ℕ) % 2 = 1 := by omega
    rcases two with q | q <;> by_cases c : (k : ℕ) < d <;> simp [q, c]
  have l : lost natOps g t i ≠ 0 ↔ ∃ k < d, A / 2 ^ k % 2 = 1 := by
    unfold lost
    rw [orAll_ne]
    constructor
    · rintro ⟨k, hk⟩; have := (bit k).mp hk; exact ⟨k, this.2, this.1⟩
    · rintro ⟨k, hk, hb⟩
      have kw : k < g.w := by
        by_contra q
        have : A / 2 ^ k = 0 := Nat.div_eq_of_lt (lA.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
        rw [this] at hb; exact absurd hb (by norm_num)
      exact ⟨⟨k, kw⟩, (bit ⟨k, kw⟩).mpr ⟨hb, hk⟩⟩
  rw [l, ← mod_ne_iff, kept_eq h, ← hA, ← hd]
  have := Nat.div_add_mod A (2 ^ d)
  rw [mul_comm] at this
  constructor <;> intro x y <;> apply x <;> omega

/-- Value of a term; `b` is the exponent bias of the format. -/
noncomputable def val (b : ℤ) (x : Num ℕ) : ℝ := (if x.s = 0 then 1 else -1) * (x.m * 2 ^ ((x.e : ℤ) + b))

/-- One step of the window. -/
noncomputable def ulp (b : ℤ) (g : Cfg) (e : ℕ) : ℝ := 2 ^ ((e : ℤ) + b + g.mw - g.w)

/-- **Each aligned term is the mathematical cut of the product.** -/
theorem kept_cut (h : Fits g t) (b : ℤ) (i : Fin n) :
    cutZero (ulp b g (top natOps g t)) (val b (t i)) =
      (if (t i).s = 0 then 1 else -1) * (kept natOps g t i * ulp b g (top natOps g t)) ∧
    (cutZero (ulp b g (top natOps g t)) (val b (t i)) ≠ val b (t i) ↔ lost natOps g t i ≠ 0) := by
  set q := ulp b g (top natOps g t) with hq
  have qp : 0 < q := by rw [hq]; unfold ulp; positivity
  set D := 2 ^ (top natOps g t - ex natOps g t i) with hD
  set A := (t i).m * 2 ^ (g.w - g.mw) with hA
  set k := kept natOps g t i with hk
  have Dp : 0 < D := by rw [hD]; positivity
  have kA : k = A / D := kept_eq h i
  -- magnitude of the term in window steps
  have mag : ((t i).m : ℝ) * 2 ^ (((t i).e : ℤ) + b) = (A : ℝ) / D * q := by
    by_cases z : (t i).m = 0
    · simp [hA, z]
    · have ee : ex natOps g t i = (t i).e := by rw [ex_eq h, if_neg z]
      have le := (top_spec h).2 i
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
  have ne : ((k : ℝ) * q ≠ (A : ℝ) / D * q) ↔ lost natOps g t i ≠ 0 := by
    rw [lost_iff h i, ← hk, ← hD, ← hA]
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

theorem mux_ne (w c x y : ℕ) (h : c ≠ 0) : natOps.mux w c x y = x % 2 ^ w := by
  show (if c = 0 then y else x) % 2 ^ w = _; rw [if_neg h]

theorem mux_eq (w c x y : ℕ) (h : c = 0) : natOps.mux w c x y = y % 2 ^ w := by
  show (if c = 0 then y else x) % 2 ^ w = _; rw [if_pos h]

/-- What software reads from the outputs. -/
noncomputable def out (b : ℤ) (g : Cfg) (r : Out ℕ) : ℝ := (if r.neg = 0 then 1 else -1) * (r.mag * ulp b g r.exp)

/-- **The output is the exact sum of the cut products.** -/
theorem out_eq (h : Fits g t) (b : ℤ) :
    out b g (block natOps g t) = ∑ i, cutZero (ulp b g (top natOps g t)) (val b (t i)) := by
  set q := ulp b g (top natOps g t) with hq
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp [out, block, pos, neg, fold, natOps]
  have z : natOps.lit (g.w + g.c) 0 = 0 := by simp [natOps]
  have zw : natOps.lit g.w 0 = 0 := by simp [natOps]
  have fp : ∀ i, natOps.mux g.w (t i).s (natOps.lit g.w 0) (kept natOps g t i) = if (t i).s = 0 then kept natOps g t i else 0 := fun i => by
    rw [zw]; have := kept_lt h i; by_cases s : (t i).s = 0
    · simp only [natOps, s, if_true]; exact Nat.mod_eq_of_lt this
    · simp [natOps, s]
  have fn : ∀ i, natOps.mux g.w (t i).s (kept natOps g t i) (natOps.lit g.w 0) = if (t i).s = 0 then 0 else kept natOps g t i := fun i => by
    rw [zw]; have := kept_lt h i; by_cases s : (t i).s = 0
    · simp [natOps, s]
    · simp only [natOps, s, if_false]; exact Nat.mod_eq_of_lt this
  have hp := (fold_add h.n (fun i => if (t i).s = 0 then kept natOps g t i else 0) (fun i => by
    show (if (t i).s = 0 then kept natOps g t i else 0) < _
    split_ifs
    · exact kept_lt h i
    · positivity)).resolve_right h0.ne'
  have hn := (fold_add h.n (fun i => if (t i).s = 0 then 0 else kept natOps g t i) (fun i => by
    show (if (t i).s = 0 then 0 else kept natOps g t i) < _
    split_ifs
    · positivity
    · exact kept_lt h i)).resolve_right h0.ne'
  have eP : pos natOps g t = ∑ i, if (t i).s = 0 then kept natOps g t i else 0 := by
    unfold pos; simp only [fp, z]; exact hp.1
  have eN : neg natOps g t = ∑ i, if (t i).s = 0 then 0 else kept natOps g t i := by
    unfold neg; simp only [fn, z]; exact hn.1
  have lP : pos natOps g t < 2 ^ (g.w + g.c) := by rw [eP]; exact hp.2
  have lN : neg natOps g t < 2 ^ (g.w + g.c) := by rw [eN]; exact hn.2
  have sb : ∀ a b k : ℕ, b ≤ a → a < k → (a + (k - b % k)) % k = a - b := fun a b k hb ha => by
    rw [Nat.mod_eq_of_lt (hb.trans_lt ha), show a + (k - b) = (a - b) + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have o1 : out b g (block natOps g t) = (((pos natOps g t : ℕ) : ℝ) - ((neg natOps g t : ℕ) : ℝ)) * q := by
    have ee : (block natOps g t).exp = top natOps g t := rfl
    unfold out; rw [ee, ← hq]
    by_cases c : pos natOps g t < neg natOps g t
    · have n1 : (block natOps g t).neg = 1 := by
        show (if pos natOps g t < neg natOps g t then 1 else 0) = 1; rw [if_pos c]
      have m1 : (block natOps g t).mag = neg natOps g t - pos natOps g t := by
        have l : natOps.lt (pos natOps g t) (neg natOps g t) ≠ 0 := by
          show (if pos natOps g t < neg natOps g t then 1 else 0) ≠ 0; rw [if_pos c]; norm_num
        refine (mux_ne _ _ _ _ l).trans ?_
        show ((neg natOps g t + (2 ^ (g.w + g.c) - pos natOps g t % 2 ^ (g.w + g.c))) % 2 ^ (g.w + g.c)) % _ = _
        rw [sb _ _ _ c.le lN]; exact Nat.mod_eq_of_lt (by omega)
      rw [n1, m1, if_neg one_ne_zero, Nat.cast_sub c.le]; ring
    · have c' := not_lt.mp c
      have n1 : (block natOps g t).neg = 0 := by
        show (if pos natOps g t < neg natOps g t then 1 else 0) = 0; rw [if_neg c]
      have m1 : (block natOps g t).mag = pos natOps g t - neg natOps g t := by
        have l : natOps.lt (pos natOps g t) (neg natOps g t) = 0 := by
          show (if pos natOps g t < neg natOps g t then 1 else 0) = 0; rw [if_neg c]
        refine (mux_eq _ _ _ _ l).trans ?_
        show ((pos natOps g t + (2 ^ (g.w + g.c) - neg natOps g t % 2 ^ (g.w + g.c))) % 2 ^ (g.w + g.c)) % _ = _
        rw [sb _ _ _ c' lP]; exact Nat.mod_eq_of_lt (by omega)
      rw [n1, m1, if_pos rfl, Nat.cast_sub c']; ring
  rw [o1, eP, eN]; push_cast
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(kept_cut h b i).1, ← hq]
  by_cases s : (t i).s = 0 <;> simp [s]

theorem val_sign (b : ℤ) (x : Num ℕ) : (0 < val b x → x.s = 0) ∧ (val b x < 0 → x.s ≠ 0) := by
  have m0 : (0:ℝ) ≤ x.m * 2 ^ ((x.e : ℤ) + b) := by positivity
  unfold val
  constructor
  · intro h; by_contra s; rw [if_neg s] at h; linarith
  · intro h s; rw [if_pos s] at h; linarith

/-- **The flags keep their promise**: this is the assumption of `flags_never_wrong`, now proved for the circuit. -/
theorem flags_ok (h : Fits g t) (b : ℤ) :
    ((∃ i, 0 < val b (t i) ∧ cutZero (ulp b g (top natOps g t)) (val b (t i)) ≠ val b (t i)) →
      (block natOps g t).lostPos ≠ 0) ∧
    ((∃ i, val b (t i) < 0 ∧ cutZero (ulp b g (top natOps g t)) (val b (t i)) ≠ val b (t i)) →
      (block natOps g t).lostNeg ≠ 0) := by
  have l1 : ∀ i, lost natOps g t i ≠ 0 → lost natOps g t i = 1 := fun i hi => by
    have := lost_lt h i; omega
  constructor
  · rintro ⟨i, hp, hc⟩
    have s := (val_sign b (t i)).1 hp
    have l := (kept_cut h b i).2.mp hc
    refine (orAll_ne _).mpr ⟨i, ?_⟩
    show (if (t i).s = 0 then lost natOps g t i else natOps.lit 1 0) % 2 ^ 1 ≠ 0
    rw [if_pos s, l1 i l]; norm_num
  · rintro ⟨i, hp, hc⟩
    have s := (val_sign b (t i)).2 hp
    have l := (kept_cut h b i).2.mp hc
    refine (orAll_ne _).mpr ⟨i, ?_⟩
    show (if (t i).s = 0 then natOps.lit 1 0 else lost natOps g t i) % 2 ^ 1 ≠ 0
    rw [if_neg s, l1 i l]; norm_num

/-- **The circuit is never wrong.** Software reads the circuit's outputs, forms the interval, and answers
only if it rounds to one number. Every answer is the correctly rounded exact sum of the products. -/
theorem block_never_wrong (h : Fits g t) (b : ℤ) {R : ℝ → ℝ} (hR : Monotone R) {y : ℝ}
    (hy : certify R (out b g (block natOps g t))
      (if (block natOps g t).lostNeg ≠ 0 then n * ulp b g (block natOps g t).exp else 0)
      (if (block natOps g t).lostPos ≠ 0 then n * ulp b g (block natOps g t).exp else 0) = some y) :
    y = R (∑ i, val b (t i)) := by
  have qp : 0 < ulp b g (top natOps g t) := by unfold ulp; positivity
  have ee : (block natOps g t).exp = top natOps g t := rfl
  rw [out_eq h b, ee] at hy
  refine flags_never_wrong hR qp (fun i => val b (t i)) _ _ (flags_ok h b).1 (flags_ok h b).2 (y := y) ?_
  simpa using hy

/-- **Full width: nothing is ever cut.** If the window covers all exponents (`e ≤ w - mw`), the output is
the exact sum. For products of `p`-bit numbers with exponents `0..x` this is `w ≥ 2p + 2x`, the width in `width_iff`. -/
theorem block_exact (h : Fits g t) (b : ℤ) (hw : ∀ i, (t i).e ≤ g.w - g.mw) :
    out b g (block natOps g t) = ∑ i, val b (t i) := by
  rw [out_eq h b]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_contra hc
  have l := (lost_iff h i).mp ((kept_cut h b i).2.mp hc)
  apply l
  rw [kept_eq h]
  refine Nat.div_mul_cancel (Dvd.dvd.mul_left (pow_dvd_pow 2 ?_) _)
  have : top natOps g t ≤ g.w - g.mw := by
    have key : ∀ l : List (Fin n), l.foldr (fun i r => natOps.max g.ew (ex natOps g t i) r) 0 ≤ g.w - g.mw := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.foldr_cons]
        refine (Nat.mod_le _ _).trans (Nat.max_le.mpr ⟨?_, ih⟩)
        rw [ex_eq h]; split_ifs
        · exact Nat.zero_le _
        · exact hw a
    have z : natOps.lit g.ew 0 = 0 := by simp [natOps]
    unfold top fold; rw [z]; exact key _
  omega

end

/-- The multiplier is exact. -/
theorem prod_val {p x : ℕ} {u v : Num ℕ} (hu : u.m < 2 ^ p) (hv : v.m < 2 ^ p) (eu : u.e < 2 ^ x) (ev : v.e < 2 ^ x)
    (su : u.s < 2) (sv : v.s < 2) (b : ℤ) :
    val (2 * b) (prod natOps p x u v) = val b u * val b v ∧
      (prod natOps p x u v).m < 2 ^ (2 * p) ∧ (prod natOps p x u v).e < 2 ^ (x + 1) := by
  have m1 : u.m * v.m < 2 ^ (2 * p) := by rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' hu hv
  have e1 : u.e + v.e < 2 ^ (x + 1) := by rw [pow_succ]; omega
  have m2 : (prod natOps p x u v).m = u.m * v.m := Nat.mod_eq_of_lt m1
  have e2 : (prod natOps p x u v).e = u.e + v.e := Nat.mod_eq_of_lt e1
  refine ⟨?_, by rw [m2]; exact m1, by rw [e2]; exact e1⟩
  have ex : (2:ℝ) ^ (((u.e + v.e : ℕ) : ℤ) + 2 * b) = 2 ^ ((u.e : ℤ) + b) * 2 ^ ((v.e : ℤ) + b) := by
    rw [← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  unfold val; rw [m2, e2, ex]; push_cast
  have su' : u.s = 0 ∨ u.s = 1 := by omega
  have sv' : v.s = 0 ∨ v.s = 1 := by omega
  rcases su' with a | a <;> rcases sv' with c | c <;> simp [prod, natOps, a, c] <;> ring

end KC.Hw

#print axioms KC.Hw.block_never_wrong
#print axioms KC.Hw.block_exact
#print axioms KC.Hw.prod_val
