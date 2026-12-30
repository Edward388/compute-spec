import KC.Unit

/-!
# Fixed grid for 8-bit formats: how many products fit in `W` bits

In 8-bit mode the grid never moves: it stays at the smallest product, `2^-18` for E4M3. The register
holds `W` bits in two's complement, sign included. Then nothing is ever cut, and the only question is
overflow. For E4M3 times E4M3 the answer is exact for every input if and only if
`n * 229376^2 < 2^(W-1)`, where 229376 is the largest finite value, 448, in units of `2^-9`.

Assumed: both operands are finite E4M3 numbers. Infinity and NaN are not modelled.
Exact accumulators for 8-bit formats are earlier work: Desrentes, Dupont de Dinechin and Le Maire,
DSD 2023, doi 10.1109/DSD60849.2023.00093.
-/

namespace KC.Hw

/-- Signed value of a term, in units of the grid. -/
def sval (x : Num ℕ) : ℤ := if x.s = 0 then (x.m * 2 ^ x.e : ℕ) else -((x.m * 2 ^ x.e : ℕ) : ℤ)

theorem modEq_of_eq {a b n : ℤ} (h : a = b) : a ≡ b [ZMOD n] := by subst h; exact Int.ModEq.refl _

/-- Reading `W` bits as a signed number. -/
def toS (W a : ℕ) : ℤ := if 2 * a < 2 ^ W then a else (a : ℤ) - 2 ^ W

theorem term_mod (W : ℕ) (x : Num ℕ) : ((term natOps W x : ℕ) : ℤ) ≡ sval x [ZMOD 2 ^ W] := by
  have sh : ((natOps.shl W x.m x.e : ℕ) : ℤ) ≡ (x.m * 2 ^ x.e : ℕ) [ZMOD 2 ^ W] := by
    show (((x.m * 2 ^ x.e) % 2 ^ W : ℕ) : ℤ) ≡ _ [ZMOD 2 ^ W]
    push_cast; exact Int.mod_modEq _ _
  unfold term sval
  by_cases s : x.s = 0
  · rw [mux_eq _ _ _ _ s, if_pos s]
    push_cast; exact (Int.mod_modEq _ _).trans (by simpa using sh)
  · rw [mux_ne _ _ _ _ s, if_neg s]
    set a := natOps.shl W x.m x.e with ha
    have le : a % 2 ^ W ≤ 2 ^ W := (Nat.mod_lt _ (by positivity)).le
    have e : natOps.sub W (natOps.lit W 0) a = (0 % 2 ^ W + (2 ^ W - a % 2 ^ W)) % 2 ^ W := rfl
    rw [e, Nat.zero_mod, zero_add]
    have c : (((2 ^ W - a % 2 ^ W) % 2 ^ W % 2 ^ W : ℕ) : ℤ) ≡ -(a : ℤ) [ZMOD 2 ^ W] := by
      rw [Nat.mod_mod]
      have h1 : (((2 ^ W - a % 2 ^ W) % 2 ^ W : ℕ) : ℤ) ≡ ((2 ^ W - a % 2 ^ W : ℕ) : ℤ) [ZMOD 2 ^ W] := by
        push_cast; exact Int.mod_modEq _ _
      refine h1.trans ?_
      rw [Nat.cast_sub le]
      have h2 : ((a % 2 ^ W : ℕ) : ℤ) ≡ a [ZMOD 2 ^ W] := by push_cast; exact Int.mod_modEq _ _
      have h3 : ((2 ^ W : ℕ) : ℤ) ≡ 0 [ZMOD 2 ^ W] := by
        push_cast; exact (Int.modEq_zero_iff_dvd).mpr dvd_rfl
      simpa using h3.sub h2
    exact c.trans sh.neg

theorem fixedStep_mod (W : ℕ) {n : ℕ} (acc : ℕ) (t : Fin n → Num ℕ) :
    ((fixedStep natOps W acc t : ℕ) : ℤ) ≡ acc + ∑ i, sval (t i) [ZMOD 2 ^ W] := by
  have key : ∀ l : List (Fin n), ((l.foldr (fun i r => natOps.add W (term natOps W (t i)) r) acc : ℕ) : ℤ)
      ≡ acc + (l.map fun i => sval (t i)).sum [ZMOD 2 ^ W] := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      set r := l.foldr (fun i r => natOps.add W (term natOps W (t i)) r) acc
      have h1 : ((natOps.add W (term natOps W (t a)) r : ℕ) : ℤ) ≡ ((term natOps W (t a) : ℕ) : ℤ) + r [ZMOD 2 ^ W] := by
        show (((term natOps W (t a) + r) % 2 ^ W : ℕ) : ℤ) ≡ _ [ZMOD 2 ^ W]
        push_cast; exact Int.mod_modEq _ _
      refine h1.trans (((term_mod W (t a)).add ih).trans (modEq_of_eq ?_))
      ring
  have := key (List.finRange n)
  rwa [← Fin.sum_univ_def] at this

theorem fixedStep_lt (W : ℕ) {n : ℕ} {acc : ℕ} (ha : acc < 2 ^ W) (t : Fin n → Num ℕ) :
    fixedStep natOps W acc t < 2 ^ W := by
  unfold fixedStep fold
  cases List.finRange n with
  | nil => simpa using ha
  | cons a l => exact Nat.mod_lt _ (by positivity)

/-- A register that agrees with `S` modulo `2^W` shows `S` exactly when `S` is in range. -/
theorem toS_eq {W a : ℕ} {S : ℤ} (hW : 1 ≤ W) (ha : a < 2 ^ W) (h : (a : ℤ) ≡ S [ZMOD 2 ^ W])
    (hS : |S| < 2 ^ (W - 1)) : toS W a = S := by
  obtain ⟨k, hk⟩ := h.dvd
  have e : (2:ℤ) ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  have en : (2:ℕ) ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  have ca : (a : ℤ) < 2 ^ W := by exact_mod_cast ha
  have cH : ((2 ^ (W - 1) : ℕ) : ℤ) = 2 ^ (W - 1) := by push_cast; rfl
  have Hp : (0:ℤ) < 2 ^ (W - 1) := by positivity
  rw [abs_lt] at hS
  unfold toS
  rw [e] at hk ca ⊢; rw [en]
  set H : ℤ := 2 ^ (W - 1) with hH
  have k1 : k < 1 := by by_contra c; have : 1 ≤ k := by omega
                        nlinarith
  have k2 : -2 < k := by by_contra c; have : k ≤ -2 := by omega
                         nlinarith
  have k3 : k = 0 ∨ k = -1 := by omega
  rcases k3 with r | r <;> rw [r] at hk <;> split_ifs with c <;> omega

theorem toS_lt {W a : ℕ} (hW : 1 ≤ W) (ha : a < 2 ^ W) : toS W a < 2 ^ (W - 1) := by
  have en : (2:ℕ) ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  have e : (2:ℤ) ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  have cH : ((2 ^ (W - 1) : ℕ) : ℤ) = 2 ^ (W - 1) := by push_cast; rfl
  unfold toS; rw [e, en] ; rw [en] at ha
  split_ifs with c <;> omega

/-! ## E4M3 -/

/-- Finite E4M3 numbers in units of `2^-9`: 4-bit significand, last place `2^0 .. 2^14`, at most 448 = 229376 units. -/
structure E4M3 (x : Num ℕ) : Prop where
  s : x.s < 2
  m : x.m < 2 ^ 4
  e : x.e ≤ 14
  top : x.m * 2 ^ x.e ≤ 229376

theorem mul8_val {a b : Num ℕ} (ha : E4M3 a) (hb : E4M3 b) :
    sval (mul8 natOps a b) = sval a * sval b ∧ |sval (mul8 natOps a b)| ≤ 229376 ^ 2 := by
  have m1 : (mul8 natOps a b).m = a.m * b.m :=
    Nat.mod_eq_of_lt ((Nat.mul_lt_mul'' ha.m hb.m).trans_eq (by norm_num))
  have e1 : (mul8 natOps a b).e = a.e + b.e :=
    Nat.mod_eq_of_lt (by have := ha.e; have := hb.e; show a.e + b.e < 2 ^ (4 + 1); omega)
  have v : (a.m * b.m) * 2 ^ (a.e + b.e) = (a.m * 2 ^ a.e) * (b.m * 2 ^ b.e) := by rw [pow_add]; ring
  have le : (a.m * 2 ^ a.e) * (b.m * 2 ^ b.e) ≤ 229376 ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul ha.top hb.top
  have lz : (((a.m * 2 ^ a.e) * (b.m * 2 ^ b.e) : ℕ) : ℤ) ≤ 229376 ^ 2 := by exact_mod_cast le
  have eq : sval (mul8 natOps a b) = sval a * sval b := by
    unfold sval; rw [m1, e1, v]
    have sa : a.s = 0 ∨ a.s = 1 := by have := ha.s; omega
    have sb : b.s = 0 ∨ b.s = 1 := by have := hb.s; omega
    rcases sa with p | p <;> rcases sb with q | q <;> simp [mul8, prod, natOps, p, q]
  refine ⟨eq, ?_⟩
  unfold sval; rw [m1, e1, v]
  split_ifs
  · rw [abs_of_nonneg (by positivity)]; exact lz
  · rw [abs_neg, abs_of_nonneg (by positivity)]; exact lz

/-- **Exact if and only if the count fits.** `W` bits including the sign, `n` products of finite E4M3 numbers,
grid fixed at the smallest product: the register shows the exact sum on every input exactly when
`n * 229376^2 < 2^(W-1)`. -/
theorem e4m3_fixed_iff {W n : ℕ} (hW : 1 ≤ W) :
    (∀ a b : Fin n → Num ℕ, (∀ i, E4M3 (a i)) → (∀ i, E4M3 (b i)) →
      toS W (fixedStep natOps W 0 fun i => mul8 natOps (a i) (b i)) = ∑ i, sval (a i) * sval (b i)) ↔
    n * 229376 ^ 2 < 2 ^ (W - 1) := by
  constructor
  · intro h
    let x : Num ℕ := ⟨0, 14, 14⟩
    have hx : E4M3 x := ⟨by norm_num [x], by norm_num [x], by norm_num [x], by norm_num [x]⟩
    have vx : sval x = 229376 := by norm_num [sval, x]
    have k := h (fun _ => x) (fun _ => x) (fun _ => hx) (fun _ => hx)
    have lt := toS_lt hW (fixedStep_lt W (n := n) (acc := 0) (by positivity) fun _ => mul8 natOps x x)
    rw [k, vx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at lt
    have : ((n * 229376 ^ 2 : ℕ) : ℤ) < ((2 ^ (W - 1) : ℕ) : ℤ) := by push_cast; push_cast at lt; linarith
    exact_mod_cast this
  · intro hn a b ha hb
    refine toS_eq hW (fixedStep_lt W (by positivity) _) ?_ ?_
    · have := fixedStep_mod W 0 fun i => mul8 natOps (a i) (b i)
      simp only [Nat.cast_zero, zero_add] at this
      refine this.trans (modEq_of_eq (Finset.sum_congr rfl fun i _ => (mul8_val (ha i) (hb i)).1))
    · have hz : ((n : ℤ) * 229376 ^ 2) < 2 ^ (W - 1) := by exact_mod_cast hn
      refine lt_of_le_of_lt ?_ hz
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => ?_ : _ ≤ ∑ _i : Fin n, (229376 ^ 2 : ℤ)).trans ?_
      · rw [← (mul8_val (ha i) (hb i)).1]; exact (mul8_val (ha i) (hb i)).2
      · simp

/-- Many blocks, one after another: the same count applies to the total number of products. -/
theorem e4m3_blocks {W n : ℕ} (hW : 1 ≤ W) (l : List ((Fin n → Num ℕ) × (Fin n → Num ℕ)))
    (hl : ∀ p ∈ l, (∀ i, E4M3 (p.1 i)) ∧ ∀ i, E4M3 (p.2 i)) (hn : l.length * n * 229376 ^ 2 < 2 ^ (W - 1)) :
    toS W (l.foldl (fun acc p => fixedStep natOps W acc fun i => mul8 natOps (p.1 i) (p.2 i)) 0)
      = (l.map fun p => ∑ i, sval (p.1 i) * sval (p.2 i)).sum := by
  have key : ∀ (l : List ((Fin n → Num ℕ) × (Fin n → Num ℕ))) (acc : ℕ), acc < 2 ^ W →
      (∀ p ∈ l, (∀ i, E4M3 (p.1 i)) ∧ ∀ i, E4M3 (p.2 i)) →
      (l.foldl (fun acc p => fixedStep natOps W acc fun i => mul8 natOps (p.1 i) (p.2 i)) acc) < 2 ^ W ∧
      ((l.foldl (fun acc p => fixedStep natOps W acc fun i => mul8 natOps (p.1 i) (p.2 i)) acc : ℕ) : ℤ)
        ≡ acc + (l.map fun p => ∑ i, sval (p.1 i) * sval (p.2 i)).sum [ZMOD 2 ^ W] ∧
      |(l.map fun p => ∑ i, sval (p.1 i) * sval (p.2 i)).sum| ≤ l.length * n * 229376 ^ 2 := by
    intro l
    induction l with
    | nil => intro acc ha _; exact ⟨by simpa using ha, by simp, by simp⟩
    | cons p l ih =>
      intro acc ha hp
      have hp1 := hp p (by simp)
      obtain ⟨i1, i2, i3⟩ := ih (fixedStep natOps W acc fun i => mul8 natOps (p.1 i) (p.2 i)) (fixedStep_lt W ha _)
        (fun q hq => hp q (by simp [hq]))
      have s : ∑ i, sval (mul8 natOps (p.1 i) (p.2 i)) = ∑ i, sval (p.1 i) * sval (p.2 i) :=
        Finset.sum_congr rfl fun i _ => (mul8_val (hp1.1 i) (hp1.2 i)).1
      have b : |∑ i, sval (p.1 i) * sval (p.2 i)| ≤ n * 229376 ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun i _ => ?_ : _ ≤ ∑ _i : Fin n, (229376 ^ 2 : ℤ)).trans (by simp)
        rw [← (mul8_val (hp1.1 i) (hp1.2 i)).1]; exact (mul8_val (hp1.1 i) (hp1.2 i)).2
      refine ⟨i1, ?_, ?_⟩
      · have st := fixedStep_mod W acc fun i => mul8 natOps (p.1 i) (p.2 i)
        rw [s] at st
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        exact i2.trans ((st.add_right _).trans (modEq_of_eq (by ring)))
      · simp only [List.map_cons, List.sum_cons, List.length_cons]
        refine (abs_add_le _ _).trans ?_
        push_cast; linarith
  obtain ⟨k1, k2, k3⟩ := key l 0 (by positivity) hl
  refine toS_eq hW k1 (by simpa using k2) (k3.trans_lt ?_)
  exact_mod_cast hn

/-- 49 bits: up to 5,349 products. 50 bits: 10,699. 51 bits: 21,399. One more can fail. -/
theorem e4m3_49 (n : ℕ) : n * 229376 ^ 2 < 2 ^ (49 - 1) ↔ n ≤ 5349 := by norm_num; omega
theorem e4m3_50 (n : ℕ) : n * 229376 ^ 2 < 2 ^ (50 - 1) ↔ n ≤ 10699 := by norm_num; omega
theorem e4m3_51 (n : ℕ) : n * 229376 ^ 2 < 2 ^ (51 - 1) ↔ n ≤ 21399 := by norm_num; omega

end KC.Hw

#print axioms KC.Hw.e4m3_fixed_iff
#print axioms KC.Hw.e4m3_blocks
#print axioms KC.Hw.e4m3_49
#print axioms KC.Hw.e4m3_50
#print axioms KC.Hw.e4m3_51
