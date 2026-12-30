import KC.Grid

/-!
# A cell for one matrix after another

* `up_idle`: a clock in which only zeros come in changes nothing in the accumulator. So the operands may pause at any time (`gaps16`).
* `heldStep`: a mark travels with the last operands of a matrix. When their sum comes out of the loop it goes to a second register, and the place in the loop starts again from the beginning.
* `held_result`: what the second register holds is the sum of that matrix alone, whatever came before it, also if the next matrix follows without a pause.
* `grid_reset`: after a reset of `d` clocks with nothing coming in, the first `d` rows and columns are as at the start, whatever was in them.
-/
namespace KC.Hw

/-! ## Zeros change nothing -/

/-- What holds for the register of the accumulator after every step. -/
structure Tidy (w ew : ℕ) (a : Acc ℕ) : Prop where
  m : a.m < 2 ^ w
  e : a.e < 2 ^ ew
  s : a.s < 2
  f : a.flag < 2
  zero : a.m = 0 → a.s = 0

theorem or1_lt (a b : ℕ) : or1 natOps a b < 2 := Nat.mod_lt _ (by norm_num)

theorem renorm_small {w c ew eb J n E L : ℕ} (z : SizesUp w c ew eb J n E L) {mag : ℕ} (hm : mag < 2 ^ w) :
    renorm natOps w c eb J mag (natOps.lit eb 0) = (mag, 0, 0) := by
  have big : mag < 2 ^ (w + c) := hm.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨h1, h2, h3, h4, h5, _, _⟩ := renorm_up z big
  have c32 : c % 2 ^ 32 = c := Nat.mod_eq_of_lt (by have := z.small; omega)
  have ce : natOps.add eb (natOps.lit eb 0) (natOps.lit eb c) = c := by
    show (0 % 2 ^ eb + c % 2 ^ eb) % 2 ^ eb = _
    rw [Nat.zero_mod, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt z.ceb]
  have start : Near (w + c) (2 * 2 ^ J) (mag, c) := Or.inr (Or.inl z.cJ)
  obtain ⟨a1, _, _, a4⟩ := stages_ok (W := w + c) (ew := eb) (by have := z.w1; omega) J z.jeb z.j32 (mag, c) big z.ceb start
  generalize hr : renorm natOps w c eb J mag (natOps.lit eb 0) = r at h1 h2 h3 h4 h5
  have f0 : r.2.1 = 0 := by
    by_contra q
    have k : 2 ^ (w - 1) ≤ r.1 := h3.resolve_left q
    have two : 2 ≤ 2 ^ r.2.1 := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ r.2.1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ w ≤ r.1 * 2 ^ r.2.1 := by
      calc 2 ^ w = 2 ^ (w - 1) * 2 := by rw [← pow_succ]; congr 1; have := z.w1; omega
        _ ≤ r.1 * 2 ^ r.2.1 := Nat.mul_le_mul k two
    omega
  have m0 : r.1 = mag := by rw [f0] at h4 h5; simp at h4 h5; omega
  have r2 : r.2.1 = (stages natOps (w + c) eb J (mag, c)).2 := by
    rw [← hr]; show (stages natOps (w + c) eb J (mag, natOps.add eb (natOps.lit eb 0) (natOps.lit eb c))).2 = _
    rw [ce]
  have v : (stages natOps (w + c) eb J (mag, c)).1 = mag * 2 ^ c := by
    rw [← r2, f0] at a4; simpa using a4
  have r3 : r.2.2 = if (if (r.1 * 2 ^ (c % 2 ^ 32)) % 2 ^ (w + c) = (stages natOps (w + c) eb J (mag, natOps.add eb (natOps.lit eb 0) (natOps.lit eb c))).1 then 1 else 0) = 0 then 1 else 0 := by
    rw [← hr]; rfl
  have r30 : r.2.2 = 0 := by
    rw [r3, ce, m0, c32, v, Nat.mod_eq_of_lt (by rw [← v]; exact a1)]; simp
  exact Prod.ext m0 (Prod.ext f0 r30)

/-- **A step with zeros only leaves the register as it is.** -/
theorem up_idle {w c ew eb J n E L : ℕ} (z : SizesUp w c ew eb J n E L) {a : Acc ℕ} (h : Tidy w ew a) (t : Fin n → Num ℕ)
    (t0 : ∀ i, (t i).m = 0) (te : ∀ i, (t i).e < 2 ^ ew) : upStep natOps w c ew eb J a t = a := by
  set g : Cfg := ⟨w, ew, w, c⟩ with hg
  set u : Fin (n + 1) → Num ℕ := Fin.cons a.num t with hu
  have w32 : w < 2 ^ 32 := by have := z.small; omega
  have ft : Fits g t := ⟨fun i => by rw [t0 i]; positivity, te, le_rfl, w32, by have := z.terms; show n ≤ 2 ^ c; omega⟩
  have fits : Fits g u := by
    refine ⟨?_, ?_, le_rfl, w32, z.terms⟩
    · intro i; refine Fin.cases h.m (fun i => ft.m i) i
    · intro i; refine Fin.cases h.e (fun i => te i) i
  have top0 : top natOps g t = 0 := by
    have z0 : natOps.lit g.ew 0 = 0 := by simp [natOps]
    have := fold_max_mem (w := g.ew) (ex natOps g t) (ex_lt ft)
    unfold top; rw [z0]
    rcases this with q | ⟨i, q⟩
    · exact q
    · rw [q, ex_eq ft, ite_eq_left (t0 i)]
  have T : natOps.max ew (top natOps g t) a.e = a.e := by
    rw [top0]; show Nat.max 0 a.e % 2 ^ ew = a.e
    rw [show Nat.max 0 a.e = a.e from Nat.zero_max _, Nat.mod_eq_of_lt h.e]
  have ab : Above g a.e u := by
    refine ⟨h.e, fun i => ?_⟩
    rw [ex_eq fits]
    refine Fin.cases ?_ (fun i => ?_) i
    · split_ifs
      · exact Nat.zero_le _
      · exact le_rfl
    · rw [ite_eq_left (show (u i.succ).m = 0 from t0 i)]; exact Nat.zero_le _
  have k0 : keptAt natOps g a.e u 0 = a.m := by
    rw [kept_eqAt fits ab, ex_eq fits]
    show a.m * 2 ^ (w - w) / 2 ^ (a.e - if a.m = 0 then 0 else a.e) = a.m
    by_cases q : a.m = 0
    · simp [q]
    · simp [q]
  have ks : ∀ i : Fin n, keptAt natOps g a.e u i.succ = 0 := fun i => by
    rw [kept_eqAt fits ab, show (u i.succ).m = 0 from t0 i]; simp
  have l0 : ∀ i, lostAt natOps g a.e u i = 0 := fun i => by
    by_contra q
    refine (lost_iffAt fits ab i).mp q ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [k0, ex_eq fits]
      show a.m * 2 ^ (a.e - if a.m = 0 then 0 else a.e) = a.m * 2 ^ (w - w)
      by_cases q : a.m = 0 <;> simp [q]
    · rw [ks, show (u i.succ).m = 0 from t0 i]; simp
  have lz : natOps.lit (w + c) 0 = 0 := by simp [natOps]
  have pos : posAt natOps g a.e u = if a.s = 0 then a.m else 0 := by
    have q := fold_add (w := w) z.terms (fun i => natOps.mux g.w (u i).s (natOps.lit g.w 0) (keptAt natOps g a.e u i)) (fun i => Nat.mod_lt _ (by positivity))
    have q := (q.resolve_right (by omega)).1
    show fold (n + 1) _ (natOps.add (w + c)) (natOps.lit (w + c) 0) = _
    rw [lz, q, Fin.sum_univ_succ]
    have : ∀ i : Fin n, natOps.mux g.w (u i.succ).s (natOps.lit g.w 0) (keptAt natOps g a.e u i.succ) = 0 := fun i => by rw [ks]; simp [natOps]
    simp only [this, Finset.sum_const_zero, add_zero, k0]
    show (if a.s = 0 then a.m else 0 % 2 ^ w) % 2 ^ w = _
    split_ifs
    · exact Nat.mod_eq_of_lt h.m
    · simp
  have neg : negAt natOps g a.e u = if a.s = 0 then 0 else a.m := by
    have q := fold_add (w := w) z.terms (fun i => natOps.mux g.w (u i).s (keptAt natOps g a.e u i) (natOps.lit g.w 0)) (fun i => Nat.mod_lt _ (by positivity))
    have q := (q.resolve_right (by omega)).1
    show fold (n + 1) _ (natOps.add (w + c)) (natOps.lit (w + c) 0) = _
    rw [lz, q, Fin.sum_univ_succ]
    have : ∀ i : Fin n, natOps.mux g.w (u i.succ).s (keptAt natOps g a.e u i.succ) (natOps.lit g.w 0) = 0 := fun i => by rw [ks]; simp [natOps]
    simp only [this, Finset.sum_const_zero, add_zero, k0]
    show (if a.s = 0 then 0 % 2 ^ w else a.m) % 2 ^ w = _
    split_ifs
    · simp
    · exact Nat.mod_eq_of_lt h.m
  have big : a.m < 2 ^ (w + c) := h.m.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have sg : (blockAt natOps g a.e u).neg = a.s := by
    show (if posAt natOps g a.e u < negAt natOps g a.e u then 1 else 0) = _
    rw [pos, neg]
    by_cases q : a.s = 0
    · simp [q]
    · have : a.m ≠ 0 := fun k => q (h.zero k)
      have := h.s
      rw [ite_eq_right q, ite_eq_right q, ite_eq_left (by omega)]; omega
  have mg : (blockAt natOps g a.e u).mag = a.m := by
    show (if (if posAt natOps g a.e u < negAt natOps g a.e u then 1 else 0) = 0 then
      (posAt natOps g a.e u + (2 ^ (w + c) - negAt natOps g a.e u % 2 ^ (w + c))) % 2 ^ (w + c) else
      (negAt natOps g a.e u + (2 ^ (w + c) - posAt natOps g a.e u % 2 ^ (w + c))) % 2 ^ (w + c)) % 2 ^ (w + c) = _
    rw [pos, neg]
    by_cases q : a.s = 0
    · simp [q, Nat.mod_eq_of_lt big]
    · have : 0 < a.m := Nat.pos_of_ne_zero fun k => q (h.zero k)
      simp [q, this, Nat.mod_eq_of_lt big]
  have lost0 : ∀ F : Fin (n + 1) → ℕ, (∀ i, F i = 0) → orAll natOps F = 0 := fun F hF => by
    by_contra q
    obtain ⟨i, hi⟩ := (orAll_ne F).mp q
    exact hi (hF i)
  have lp : (blockAt natOps g a.e u).lostPos = 0 := lost0 _ fun i => by rw [l0]; simp [natOps]
  have ln : (blockAt natOps g a.e u).lostNeg = 0 := lost0 _ fun i => by rw [l0]; simp [natOps]
  have rn := renorm_small z h.m
  unfold upStep
  simp only
  rw [T, mg, sg, lp, ln, rn]
  have e1 : natOps.add ew (blockAt natOps g a.e u).exp 0 = a.e := by
    show (a.e + 0) % 2 ^ ew = a.e
    rw [Nat.add_zero, Nat.mod_eq_of_lt h.e]
  have e2 : or1 natOps a.flag (or1 natOps (or1 natOps 0 0) 0) = a.flag := by
    have := h.f
    interval_cases hf : a.flag <;> simp [or1, natOps]
  rw [e1, e2]

theorem up_tidy {w c ew eb J n E L : ℕ} (z : SizesUp w c ew eb J n E L) (a : Acc ℕ) (t : Fin n → Num ℕ)
    (hm : (upStep natOps w c ew eb J a t).m < 2 ^ w) (he : (upStep natOps w c ew eb J a t).e < 2 ^ ew) : Tidy w ew (upStep natOps w c ew eb J a t) := by
  set g : Cfg := ⟨w, ew, w, c⟩ with hg
  set r := blockAt natOps g (natOps.max ew (top natOps g t) a.e) (Fin.cons a.num t : Fin (n + 1) → Num ℕ) with hr
  have sv : (upStep natOps w c ew eb J a t).s = r.neg := rfl
  have mv : (upStep natOps w c ew eb J a t).m = (renorm natOps w c eb J r.mag (natOps.lit eb 0)).1 := rfl
  refine ⟨hm, he, ?_, or1_lt _ _, fun q => ?_⟩
  · rw [sv]; show (if _ then 1 else 0) < 2; split_ifs <;> norm_num
  · have big : r.mag < 2 ^ (w + c) := Nat.mod_lt _ (by positivity)
    obtain ⟨_, _, h3, _, h5, _, _⟩ := renorm_up z big
    rw [mv] at q
    rw [q] at h3 h5
    have f0 := h3.resolve_right (by have : 0 < 2 ^ (w - 1) := by positivity
                                    omega)
    rw [f0] at h5
    have mag0 : r.mag = 0 := by simpa using h5
    rw [sv]
    set P := posAt natOps g (natOps.max ew (top natOps g t) a.e) (Fin.cons a.num t : Fin (n + 1) → Num ℕ) with hP
    set N := negAt natOps g (natOps.max ew (top natOps g t) a.e) (Fin.cons a.num t : Fin (n + 1) → Num ℕ) with hN
    show (if P < N then 1 else 0) = 0
    by_contra k
    have lt : P < N := by by_contra q; simp [q] at k
    have Nb : N < 2 ^ (w + c) := by
      rw [hN]; unfold negAt fold
      cases List.finRange (n + 1) with
      | nil => exact Nat.mod_lt _ (by positivity)
      | cons _ _ => exact Nat.mod_lt _ (by positivity)
    have e : r.mag = natOps.mux (w + c) (natOps.lt P N) (natOps.sub (w + c) N P) (natOps.sub (w + c) P N) := rfl
    have l1 : natOps.lt P N = 1 := by simp [natOps, lt]
    have s1 : natOps.sub (w + c) N P = (N + (2 ^ (w + c) - P % 2 ^ (w + c))) % 2 ^ (w + c) := rfl
    rw [l1, mux_ne _ _ _ _ one_ne_zero, s1] at e
    rw [Nat.mod_mod, Nat.mod_eq_of_lt (lt.trans Nb), show N + (2 ^ (w + c) - P) = (N - P) + 2 ^ (w + c) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at e
    omega

/-! ## bf16, window 38 -/

def idle8 : Fin 8 → Pair ℕ := fun _ => ((0, 0, 0), (0, 0, 0))

theorem term_sizes {u : Pair ℕ} (h : Stored16 u.1 ∧ Stored16 u.2) : (termOf natOps 8 8 38 u).m < 2 ^ 38 ∧ (termOf natOps 8 8 38 u).e ≤ 512 := by
  refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
  obtain ⟨⟨_, a, _⟩, ⟨_, b, _⟩⟩ := h
  have q : ∀ s ef fr : ℕ, ef < 256 → (operand natOps 8 8 s ef fr).e ≤ 255 := fun s ef fr h => by
    simp only [operand, natOps]; split_ifs <;> omega
  have q1 := q u.1.1 u.1.2.1 u.1.2.2 a
  have q2 := q u.2.1 u.2.2.1 u.2.2.2 b
  show ((operand natOps 8 8 u.1.1 u.1.2.1 u.1.2.2).e + (operand natOps 8 8 u.2.1 u.2.2.1 u.2.2.2).e) % 2 ^ 9 ≤ 512
  exact (Nat.mod_lt _ (by norm_num)).le

theorem sizes512 : SizesUp 38 4 10 3 2 8 512 20 := by constructor <;> norm_num

theorem sum16_tidy (l : List (Fin 8 → Pair ℕ)) (hl : l.length * 8 ≤ 2 ^ 20) (h : ∀ t ∈ l, ∀ i, Stored16 (t i).1 ∧ Stored16 (t i).2) :
    Tidy 38 10 (sum16unit 38 l).1 ∧ (sum16unit 38 l).2 < 2 := by
  have g0 : GoodUp 38 8 512 20 0 0 0 0 (⟨0, 0, 126, 0⟩ : Acc ℕ) := by
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩ <;> simp [Acc.num, val]
  have g1 := runUp_good sizes512 0 (l.map fun t i => termOf natOps 8 8 38 (t i)) g0 (by simpa using hl) (by
    intro t ht i
    obtain ⟨t', h', rfl⟩ := List.mem_map.mp ht
    exact term_sizes (h t' h' i))
  have e : (sum16unit 38 l).1 = runUp 38 4 10 3 2 (l.map fun t i => termOf natOps 8 8 38 (t i)) ⟨0, 0, 126, 0⟩ := runFull_fst 8 8 38 4 10 3 2 l _
  rw [← e] at g1
  have ge : (sum16unit 38 l).1.e < 2 ^ 10 := lt_of_le_of_lt g1.e (by norm_num)
  rcases List.eq_nil_or_concat l with rfl | ⟨l', t, rfl⟩
  · exact ⟨⟨by norm_num [sum16unit, runFull], by norm_num [sum16unit, runFull], by norm_num [sum16unit, runFull], by norm_num [sum16unit, runFull], fun _ => rfl⟩, by norm_num [sum16unit, runFull]⟩
  · have s : sum16unit 38 (l'.concat t) = fullStep natOps 8 8 38 4 10 3 2 (sum16unit 38 l') t := by simp [sum16unit, runFull]
    rw [s] at g1 ge ⊢
    exact ⟨up_tidy sizes512 _ _ g1.m ge, or1_lt _ _⟩

theorem term_idle : (termOf natOps 8 8 38 ((0, 0, 0), (0, 0, 0))).m = 0 ∧ (termOf natOps 8 8 38 ((0, 0, 0), (0, 0, 0))).e < 2 ^ 10 := by
  constructor <;> norm_num [termOf, place, prod, operand, natOps]

/-- **A pause changes nothing**: after any steps, one more step with zeros gives the same register. -/
theorem idle16 (l : List (Fin 8 → Pair ℕ)) (hl : l.length * 8 ≤ 2 ^ 20) (h : ∀ t ∈ l, ∀ i, Stored16 (t i).1 ∧ Stored16 (t i).2) :
    fullStep natOps 8 8 38 4 10 3 2 (sum16unit 38 l) idle8 = sum16unit 38 l := by
  obtain ⟨t, r⟩ := sum16_tidy l hl h
  refine Prod.ext ?_ ?_
  · exact up_idle sizes512 t _ (fun _ => term_idle.1) (fun _ => term_idle.2)
  · show or1 natOps (sum16unit 38 l).2 (orAll natOps fun i => or1 natOps (notFinite natOps 8 (idle8 i).1) (notFinite natOps 8 (idle8 i).2)) = _
    have z : (orAll natOps fun i => or1 natOps (notFinite natOps 8 (idle8 i).1) (notFinite natOps 8 (idle8 i).2)) = 0 := by rfl
    rw [z]
    interval_cases q : (sum16unit 38 l).2 <;> simp [or1, natOps]

/-- Steps with pauses (`none`) anywhere between them: the register is that of the steps alone. -/
theorem gaps16 (l : List (Option (Fin 8 → Pair ℕ))) : (l.filterMap id).length * 8 ≤ 2 ^ 20 → (∀ t ∈ l.filterMap id, ∀ i, Stored16 (t i).1 ∧ Stored16 (t i).2) →
    sum16unit 38 (l.map fun t => t.getD idle8) = sum16unit 38 (l.filterMap id) := by
  induction l using List.reverseRecOn with
  | nil => intro _ _; rfl
  | append_singleton l t ih =>
    have step : ∀ (l : List (Fin 8 → Pair ℕ)) t, sum16unit 38 (l ++ [t]) = fullStep natOps 8 8 38 4 10 3 2 (sum16unit 38 l) t := fun l t => by simp [sum16unit, runFull]
    intro hl h
    rcases t with _ | t
    · have e : (l ++ [none]).filterMap id = l.filterMap id := by simp
      rw [e] at hl h ⊢
      rw [List.map_append, List.map_singleton, step, ih hl h]
      exact idle16 _ hl h
    · have e : (l ++ [some t]).filterMap id = l.filterMap id ++ [t] := by simp
      rw [e] at hl h ⊢
      rw [List.map_append, List.map_singleton, step, step, ih (by rw [List.length_append] at hl; omega) (fun t' h' => h t' (List.mem_append_left _ h'))]
      rfl

/-! ## One matrix after another -/
section
variable {σ α β : Type}

/-- The loop, every value with its mark, and the second register. -/
structure Held (σ : Type) where
  q : ℕ → σ × Bool
  h : ℕ → σ

/-- One clock of a cell with `S` stages. `x.2`: these are the last operands of a matrix. -/
def heldStep (S : ℕ) (f : σ → α → β → σ) (init : σ) (c : Held σ) (x : α × Bool) (y : β) : Held σ :=
  let r := (f (c.q 0).1 x.1 y, x.2)
  let arr := if S = 1 then r else c.q 1
  { q := fun k => if k = 0 then (if arr.2 then init else arr.1, false) else if k + 1 = S then r else c.q (k + 1)
    h := if arr.2 then fun k => if k + 1 = S then arr.1 else c.h (k + 1) else c.h }

def heldStart (init : σ) : Held σ := ⟨fun _ => (init, false), fun _ => init⟩

variable (S : ℕ) (f : σ → α → β → σ) (init : σ) (x : ℕ → α × Bool) (y : ℕ → β)

/-- Sum number `s` before its step `m`: it starts again after a last step. -/
def slot (s : ℕ) : ℕ → σ
  | 0 => init
  | m + 1 => if (x (m * S + s)).2 then init else f (slot s m) (x (m * S + s)).1 (y (m * S + s))

/-- What is computed in clock `n`. -/
def res (n : ℕ) : σ := f (slot S f init x y (n % S) (n / S)) (x n).1 (y n)

theorem slot_next (hS : 0 < S) (n : ℕ) : slot S f init x y ((n + S) % S) ((n + S) / S) = if (x n).2 then init else res S f init x y n := by
  rw [Nat.add_mod_right, Nat.add_div_right n hS]
  show (if (x (n / S * S + n % S)).2 then init else f _ (x (n / S * S + n % S)).1 (y (n / S * S + n % S))) = _
  rw [Nat.div_add_mod']; rfl

theorem held_loop (hS : 0 < S) (n : ℕ) : ∀ k < S, (alone (heldStep S f init) (heldStart init) x y n).q k =
    if k = 0 then (slot S f init x y (n % S) (n / S), false) else if n + k < S then (init, false) else (res S f init x y (n + k - S), (x (n + k - S)).2) := by
  induction n with
  | zero =>
    intro k hk
    by_cases k0 : k = 0
    · rw [ite_eq_left k0]; simp [alone, heldStart, slot]
    · rw [ite_eq_right k0, ite_eq_left (by omega)]; rfl
  | succ n ih =>
    intro k hk
    have r0 : f ((alone (heldStep S f init) (heldStart init) x y n).q 0).1 (x n).1 (y n) = res S f init x y n := by rw [ih 0 hS, ite_eq_left rfl]; rfl
    show (if k = 0 then _ else if k + 1 = S then (f ((alone (heldStep S f init) (heldStart init) x y n).q 0).1 (x n).1 (y n), (x n).2) else
      (alone (heldStep S f init) (heldStart init) x y n).q (k + 1)) = _
    by_cases k0 : k = 0
    · rw [ite_eq_left k0, ite_eq_left k0, r0]
      by_cases s1 : S = 1
      · have := slot_next S f init x y hS n
        subst s1
        simp only [ite_true]
        rw [this]
      · simp only [ite_eq_right s1]
        rw [ih 1 (by omega), ite_eq_right (show ¬(1 : ℕ) = 0 by norm_num)]
        by_cases lt : n + 1 < S
        · rw [ite_eq_left lt, Nat.mod_eq_of_lt lt, Nat.div_eq_of_lt lt]; simp [slot]
        · rw [ite_eq_right lt]
          have := slot_next S f init x y hS (n + 1 - S)
          rw [show n + 1 - S + S = n + 1 by omega] at this
          rw [this]
    · rw [ite_eq_right k0, ite_eq_right k0, r0]
      by_cases kS : k + 1 = S
      · rw [ite_eq_left kS, ite_eq_right (by omega), show n + 1 + k - S = n by omega]
      · rw [ite_eq_right kS, ih (k + 1) (by omega), ite_eq_right (by omega), show n + (k + 1) = n + 1 + k by omega]

/-- The second register takes the result of clock `n + 1 - S` if that was a last one. -/
theorem held_hold (hS : 0 < S) (n : ℕ) : (alone (heldStep S f init) (heldStart init) x y (n + 1)).h =
    if S ≤ n + 1 ∧ (x (n + 1 - S)).2 = true then fun k => if k + 1 = S then res S f init x y (n + 1 - S) else (alone (heldStep S f init) (heldStart init) x y n).h (k + 1)
    else (alone (heldStep S f init) (heldStart init) x y n).h := by
  have r0 : f ((alone (heldStep S f init) (heldStart init) x y n).q 0).1 (x n).1 (y n) = res S f init x y n := by rw [held_loop S f init x y hS n 0 hS, ite_eq_left rfl]; rfl
  have arr : (if S = 1 then (f ((alone (heldStep S f init) (heldStart init) x y n).q 0).1 (x n).1 (y n), (x n).2) else (alone (heldStep S f init) (heldStart init) x y n).q 1) =
      if S ≤ n + 1 then (res S f init x y (n + 1 - S), (x (n + 1 - S)).2) else (init, false) := by
    by_cases s1 : S = 1
    · rw [ite_eq_left s1, r0, ite_eq_left (by omega), show n + 1 - S = n by omega]
    · rw [ite_eq_right s1, held_loop S f init x y hS n 1 (by omega), ite_eq_right (show ¬(1 : ℕ) = 0 by norm_num)]
      by_cases q : S ≤ n + 1
      · rw [ite_eq_left q, ite_eq_right (by omega)]
      · rw [ite_eq_right q, ite_eq_left (by omega)]
  show (if (if S = 1 then _ else _ : σ × Bool).2 = true then fun k => if k + 1 = S then (if S = 1 then _ else _ : σ × Bool).1 else _ else _) = _
  rw [arr]
  by_cases q : S ≤ n + 1
  · simp [q]
  · simp [q]

/-- **One matrix after another.** A matrix has steps `M, ..., M + K - 1`; its last step, and no other of its steps, is marked, in all `S` places. Before it: the start, or the last step of another matrix.
Then from clock `(M + K) S + S - 1` until the next marked result comes out, place `s` of the second register is the machine run alone on this matrix. Nothing of what came before is left. -/
theorem held_result (hS : 0 < S) (M K : ℕ) (hK : 0 < K) (before : M = 0 ∨ ∀ s < S, (x ((M - 1) * S + s)).2 = true)
    (inside : ∀ m < K, ∀ s < S, (x ((M + m) * S + s)).2 = decide (m + 1 = K)) (d : ℕ) (after : ∀ e < d, (x ((M + K) * S + e)).2 = false) (s : ℕ) (hs : s < S) :
    (alone (heldStep S f init) (heldStart init) x y ((M + K) * S + S - 1 + d)).h s =
      alone f init (fun m => (x ((M + m) * S + s)).1) (fun m => y ((M + m) * S + s)) K := by
  have sl : ∀ s < S, ∀ m < K, slot S f init x y s (M + m) = alone f init (fun m => (x ((M + m) * S + s)).1) (fun m => y ((M + m) * S + s)) m := by
    intro s hs m
    induction m with
    | zero =>
      intro _
      show slot S f init x y s M = init
      rcases before with q | q
      · rw [q]; rfl
      · rcases M with _ | M
        · rfl
        · show (if (x (M * S + s)).2 = true then init else _) = init
          have := q s hs
          rw [Nat.add_sub_cancel] at this
          rw [ite_eq_left this]
    | succ m ih =>
      intro hm
      show (if (x ((M + m) * S + s)).2 = true then init else f (slot S f init x y s (M + m)) _ _) = f _ _ _
      rw [inside m (by omega) s hs, ih (by omega)]
      simp [show ¬(m + 1 = K) by omega]
  -- the result of the last step
  have rl : ∀ s < S, res S f init x y ((M + K - 1) * S + s) = alone f init (fun m => (x ((M + m) * S + s)).1) (fun m => y ((M + m) * S + s)) K := by
    intro s hs
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    have e1 : ((M + (k + 1) - 1) * S + s) % S = s := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
    have e2 : ((M + (k + 1) - 1) * S + s) / S = M + k := by rw [Nat.mul_comm, Nat.mul_add_div hS, Nat.div_eq_of_lt hs]; omega
    unfold res
    rw [e1, e2, sl s hs k (by omega), show M + (k + 1) - 1 = M + k by omega]
    rfl
  have ml : (M + K) * S = (M + K - 1) * S + S := by
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    rw [show M + (k + 1) - 1 = M + k by omega]; ring
  -- the S results move in one by one
  have fill : ∀ j ≤ S, ∀ k < S, S ≤ k + j → (alone (heldStep S f init) (heldStart init) x y ((M + K) * S - 1 + j)).h k = res S f init x y ((M + K - 1) * S + (k + j - S)) := by
    intro j
    induction j with
    | zero => intro _ k hk h; omega
    | succ j ih =>
      intro hj k hk h
      have mk : (x ((M + K - 1) * S + j)).2 = true := by
        have := inside (K - 1) (by omega) j (by omega)
        rw [show M + (K - 1) = M + K - 1 by omega, show K - 1 + 1 = K by omega] at this
        simpa using this
      have e : (M + K) * S - 1 + j + 1 - S = (M + K - 1) * S + j := by omega
      rw [show (M + K) * S - 1 + (j + 1) = (M + K) * S - 1 + j + 1 by omega, held_hold S f init x y hS, e, ite_eq_left ⟨by omega, mk⟩]
      show (if k + 1 = S then _ else _) = _
      by_cases q : k + 1 = S
      · rw [ite_eq_left q]; congr 1; omega
      · rw [ite_eq_right q, ih (by omega) (k + 1) (by omega) (by omega)]; congr 1; omega
  induction d with
  | zero =>
    have := fill S le_rfl s hs (by omega)
    rw [show (M + K) * S - 1 + S = (M + K) * S + S - 1 + 0 by omega, Nat.add_sub_cancel] at this
    rw [this, rl s hs]
  | succ d ih =>
    rw [show (M + K) * S + S - 1 + (d + 1) = (M + K) * S + S - 1 + d + 1 by omega, held_hold S f init x y hS]
    have e : (M + K) * S + S - 1 + d + 1 - S = (M + K) * S + d := by omega
    rw [e, after d (by omega), ite_eq_right (by simp)]
    exact ih fun e he => after e (by omega)

theorem heldStart_idle (hS : 0 < S) (za : α) (zb : β) (hz : f init za zb = init) : heldStep S f init (heldStart init) (za, false) zb = heldStart init := by
  unfold heldStep heldStart
  simp only [hz, ite_self]

/-- **In the grid:** the second register of cell `(i, j)`, `i + j + 1` clocks later than a cell alone. The marks travel with the row operands. -/
theorem grid_result (hS : 0 < S) (za : α) (zb : β) (hz : f init za zb = init) (a : ℕ → ℕ → α) (b : ℕ → ℕ → β) (mark : ℕ → Bool) (M K : ℕ) (hK : 0 < K)
    (before : M = 0 ∨ ∀ s < S, mark ((M - 1) * S + s) = true) (inside : ∀ m < K, ∀ s < S, mark ((M + m) * S + s) = decide (m + 1 = K))
    (d : ℕ) (after : ∀ e < d, mark ((M + K) * S + e) = false) (i j s : ℕ) (hs : s < S) :
    ((gridRun (heldStep S f init) (heldStart init) (za, false) zb (fun i t => (a i t, mark t)) b (i + j + 1 + ((M + K) * S + S - 1 + d))).c i j).h s =
      alone f init (fun m => a i ((M + m) * S + s)) (fun m => b j ((M + m) * S + s)) K := by
  rw [cell_alone _ _ _ _ _ _ (heldStart_idle S f init hS za zb hz)]
  exact held_result S f init (fun t => (a i t, mark t)) (b j) hS M K hK before inside d after s hs

/-! ## Reset -/

/-- A clock with reset: the cells go to their first state, the operand registers go on. -/
def gridReset (init : σ) (ia : ℕ → α) (ib : ℕ → β) (g : Grid σ α β) : Grid σ α β := { gridStep (fun s _ _ => s) ia ib g with c := fun _ _ => init }

/-- **After a reset nothing is left.** Hold it for `d > 0` clocks with zeros coming in: then the first `d` rows and columns are as at the start, whatever was in the grid. -/
theorem grid_reset (init : σ) (za : α) (zb : β) (g : Grid σ α β) (d : ℕ) (hd : 0 < d) :
    let r := (gridReset init (fun _ => za) (fun _ => zb))^[d] g
    (∀ i j, r.c i j = init) ∧ (∀ i j, j < d → r.a i j = za) ∧ ∀ i j, i < d → r.b i j = zb := by
  obtain ⟨d, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  clear hd
  induction d with
  | zero =>
    refine ⟨fun _ _ => rfl, fun i j h => ?_, fun i j h => ?_⟩
    · have j0 : j = 0 := by omega
      subst j0; rfl
    · have i0 : i = 0 := by omega
      subst i0; rfl
  | succ d ih =>
    simp only [Function.iterate_succ_apply'] at ih ⊢
    obtain ⟨_, i1, i2⟩ := ih
    refine ⟨fun _ _ => rfl, fun i j h => ?_, fun i j h => ?_⟩
    · rcases j with _ | j
      · rfl
      · exact i1 i j (by omega)
    · rcases i with _ | i
      · rfl
      · exact i2 i j (by omega)
end

/-! ## The matrix product with pauses, one after another -/

/-- **Every entry of every matrix that is not marked "not sure" is the exact sum of its products, rounded once to bf16.** Rows `a`, columns `b`, any bf16 numbers; the matrix has `K` steps, of which `none` are pauses
(zeros on both sides); up to `2^20` products that count; before it other matrices, after it others, with or without a pause. `r` is what the second register of cell `(i, j)` holds in place `s`;
the output circuit is told the number of steps that are not pauses. -/
theorem matrix_stream_right {S : ℕ} (hS : 0 < S) (a b : ℕ → ℕ → Eight) (mark : ℕ → Bool) (M K : ℕ) (hK : 0 < K)
    (before : M = 0 ∨ ∀ s < S, mark ((M - 1) * S + s) = true) (inside : ∀ m < K, ∀ s < S, mark ((M + m) * S + s) = decide (m + 1 = K))
    (d : ℕ) (after : ∀ e < d, mark ((M + K) * S + e) = false) (i j s : ℕ) (hs : s < S)
    (l : List (Option (Fin 8 → Pair ℕ))) (hl : l.map (fun t => t.getD idle8) = steps16 (fun m => a i ((M + m) * S + s)) (fun m => b j ((M + m) * S + s)) K)
    (few : (l.filterMap id).length * 8 ≤ 2 ^ 20) (st : ∀ t ∈ l.filterMap id, ∀ n, Stored16 (t n).1 ∧ Stored16 (t n).2) {g ex fr : ℕ} :
    let r := ((gridRun (heldStep S cell16 start16) (heldStart start16) (zeros8, false) zeros8 (fun i t => (a i t, mark t)) b (i + j + 1 + ((M + K) * S + S - 1 + d))).c i j).h s
    outputFull natOps 38 10 21 8 8 6 5 3971 (fun n => if n = "rp" then r.2 else regIn r.1 (fun _ => (l.filterMap id).length * 10) n) = [g, ex, fr, 0] →
      CorrectS 8 8 127 ((l.filterMap id).map fun t => ∑ n, bf16 (t n).1 * bf16 (t n).2).sum g ex fr := by
  intro r sure
  have e : r = sum16unit 38 (l.filterMap id) := by
    refine (grid_result S cell16 start16 hS zeros8 zeros8 cell16_idle a b mark M K hK before inside d after i j s hs).trans ?_
    rw [alone16, ← hl, gaps16 l few st]
  rw [e] at sure
  exact (sure_is_right (w := 38) (by norm_num) (by norm_num) _ few st sure).1

end KC.Hw

#print axioms KC.Hw.up_idle
#print axioms KC.Hw.gaps16
#print axioms KC.Hw.held_result
#print axioms KC.Hw.grid_result
#print axioms KC.Hw.grid_reset
#print axioms KC.Hw.matrix_stream_right
