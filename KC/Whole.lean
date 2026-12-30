import KC.Restart

/-!
# The tile with one output circuit

`tile_right` reads a sum in clock `i + j + 1 + t` and its number of steps in clock `t`. A circuit cannot do that. Here everything that is printed is read from registers **in the same clock**:
* the numbers of steps go through a line of registers (`hc`), so that at tap `i + j` they arrive together with the sums of cell `(i, j)`;
* one counter (`cnt`) starts with the mark of a last step and leads one output circuit through all `R C S` results, one per clock, by way of one register (`out`);
* `room` (`cnt = 0`) tells the outside that a next last step may come. If one comes earlier, or in the wrong place, `bad` is set and stays: from then on, until a reset, every answer is "not sure".
  The register also says of which matrix (`q`) and which result (`n`) an answer is: from the first one marked by `bad` on they have to be computed again, all before it stand.
  So an answer that was not read yet cannot be replaced by that of the next matrix unnoticed.
`unit_right`: no condition on the wires is left.
-/
namespace KC.Hw

structure Ctl where
  ph : ℕ
  cnt : ℕ
  bad : Bool
  q : ℕ

def ctlStart : Ctl := ⟨0, 0, false, 0⟩

/-- `ph`: whose turn it is. `cnt`: clocks since the first mark of a last step, 0 when all results of it have been read. `q`: how many matrices have ended so far, modulo 256. -/
def ctlStep (S N : ℕ) (m : Bool) (c : Ctl) : Ctl where
  ph := if c.ph + 1 = S then 0 else c.ph + 1
  cnt := if c.cnt = 0 then (if m then 1 else 0) else if c.cnt + 1 = 2 * S + N then 0 else c.cnt + 1
  bad := c.bad || (if c.cnt = 0 then m && decide (c.ph ≠ 0) else if c.cnt < S then !m else m)
  q := if c.cnt = 0 ∧ m = true then (c.q + 1) % 256 else c.q

def ctlRun (S N : ℕ) (m : ℕ → Bool) : ℕ → Ctl
  | 0 => ctlStart
  | t + 1 => ctlStep S N (m t) (ctlRun S N m t)

/-- What the counter knows as long as `bad` is off. -/
structure Knows (S N : ℕ) (m : ℕ → Bool) (t : ℕ) (c : Ctl) : Prop where
  ph : c.ph = t % S
  whole : ∀ q < t, m q = m (q / S * S)
  idle : c.cnt = 0 → ∀ q < t, m q = true → q / S * S + (2 * S + N) ≤ t
  busy : c.cnt ≠ 0 → c.cnt < 2 * S + N ∧ ∃ p, t = p * S + c.cnt ∧ m (p * S) = true ∧ ∀ q < t, p * S + S ≤ q → m q = false
  no : c.q = ((List.range t).filter fun q => m q && decide (q % S = 0)).length % 256

theorem step_of {S q p : ℕ} (_ : 0 < S) (h1 : p * S ≤ q) (h2 : q < p * S + S) : q / S = p := by
  apply Nat.div_eq_of_lt_le
  · exact h1
  · rw [Nat.succ_mul]; exact h2

theorem ctl_knows {S N : ℕ} (hS : 0 < S) (m : ℕ → Bool) (t : ℕ) : (ctlRun S N m t).bad = false → Knows S N m t (ctlRun S N m t) := by
  induction t with
  | zero => intro _; exact ⟨by simp [ctlRun, ctlStart], fun q hq => absurd hq (by omega), fun _ q hq => absurd hq (by omega), fun h => absurd rfl h, rfl⟩
  | succ t ih =>
    intro hb
    set c := ctlRun S N m t with hc
    have hb' : (c.bad || (if c.cnt = 0 then m t && decide (c.ph ≠ 0) else if c.cnt < S then !m t else m t)) = false := hb
    obtain ⟨b0, b1⟩ := Bool.or_eq_false_iff.mp hb'
    obtain ⟨kph, kw, ki, kb, kn⟩ := ih b0
    have dm : t / S * S + t % S = t := Nat.div_add_mod' t S
    have ml : t % S < S := Nat.mod_lt _ hS
    -- the mark of clock t agrees with that of its step
    have wt : m t = m (t / S * S) := by
      by_cases z : t % S = 0
      · rw [z, Nat.add_zero] at dm; rw [dm]
      by_cases c0 : c.cnt = 0
      · rw [ite_eq_left c0, kph] at b1
        have e1 : m t = false := by simpa [z] using b1
        rw [e1]
        by_contra q
        have q' : m (t / S * S) = true := by simpa using (Ne.symm q)
        have := ki c0 _ (by omega) q'
        rw [Nat.mul_div_cancel _ hS] at this
        omega
      · obtain ⟨_, p, tp, mp, rest⟩ := kb c0
        rw [ite_eq_right c0] at b1
        by_cases cs : c.cnt < S
        · rw [ite_eq_left cs] at b1
          have : t / S = p := step_of hS (by omega) (by omega)
          rw [this, mp]; simpa using b1
        · rw [ite_eq_right cs] at b1
          have : p * S + S ≤ t / S * S := by
            have : p + 1 ≤ t / S := (Nat.le_div_iff_mul_le hS).mpr (by rw [Nat.succ_mul]; omega)
            calc p * S + S = (p + 1) * S := (Nat.succ_mul _ _).symm
              _ ≤ _ := Nat.mul_le_mul_right _ this
          rw [b1, rest _ (by omega) this]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show (if c.ph + 1 = S then 0 else c.ph + 1) = (t + 1) % S
      rw [kph]
      split_ifs with h
      · have e : t + 1 = t / S * S + (t % S + 1) := by omega
        rw [h, ← Nat.succ_mul] at e
        rw [e, Nat.mul_mod_left]
      · have e : t + 1 = t % S + 1 + t / S * S := by omega
        have e' := Nat.add_mul_mod_self_right (t % S + 1) (t / S) S
        rw [← e, Nat.mod_eq_of_lt (show t % S + 1 < S by omega)] at e'
        exact e'.symm
    · intro q hq
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with h | rfl
      · exact kw q h
      · exact wt
    · show (if c.cnt = 0 then (if m t then 1 else 0) else if c.cnt + 1 = 2 * S + N then 0 else c.cnt + 1) = 0 → _
      intro z q hq mq
      by_cases c0 : c.cnt = 0
      · rw [ite_eq_left c0] at z
        have mt : m t = false := by by_contra h; rw [Bool.not_eq_false] at h; simp [h] at z
        have : q < t := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hq with h | rfl
          · exact h
          · rw [mt] at mq; exact absurd mq (by simp)
        have := ki c0 q this mq
        omega
      · rw [ite_eq_right c0] at z
        have fin : c.cnt + 1 = 2 * S + N := by by_contra h; rw [ite_eq_right h] at z; omega
        obtain ⟨_, p, tp, mp, rest⟩ := kb c0
        rw [ite_eq_right c0, ite_eq_right (by omega)] at b1
        have lt : q < p * S + S := by
          by_contra h
          rcases Nat.lt_succ_iff_lt_or_eq.mp hq with h' | rfl
          · rw [rest q h' (by omega)] at mq; exact absurd mq (by simp)
          · rw [b1] at mq; exact absurd mq (by simp)
        have : q / S ≤ p := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hS).mpr (by rw [Nat.succ_mul]; exact lt))
        have := Nat.mul_le_mul_right S this
        omega
    · show (if c.cnt = 0 then (if m t then 1 else 0) else if c.cnt + 1 = 2 * S + N then 0 else c.cnt + 1) ≠ 0 →
        (if c.cnt = 0 then (if m t then 1 else 0) else if c.cnt + 1 = 2 * S + N then 0 else c.cnt + 1) < 2 * S + N ∧
        ∃ p, t + 1 = p * S + (if c.cnt = 0 then (if m t then 1 else 0) else if c.cnt + 1 = 2 * S + N then 0 else c.cnt + 1) ∧ _
      intro z
      by_cases c0 : c.cnt = 0
      · rw [ite_eq_left c0] at z b1 ⊢
        have mt : m t = true := by by_contra h; simp [h] at z
        have p0 : t % S = 0 := by rw [mt, kph] at b1; simpa using b1
        have e : t / S * S = t := by omega
        rw [mt]
        refine ⟨by simp; omega, t / S, by simp [e], by rw [e, mt], fun q h1 h2 => by omega⟩
      · obtain ⟨lt, p, tp, mp, rest⟩ := kb c0
        rw [ite_eq_right c0] at z b1 ⊢
        have nf : c.cnt + 1 ≠ 2 * S + N := by intro h; rw [ite_eq_left h] at z; exact z rfl
        rw [ite_eq_right nf]
        refine ⟨by omega, p, by omega, mp, fun q h1 h2 => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h' | rfl
        · exact rest q h' h2
        · rw [ite_eq_right (by omega)] at b1; exact b1
    · show (if c.cnt = 0 ∧ m t = true then (c.q + 1) % 256 else c.q) = _
      rw [List.range_succ, List.filter_append, List.length_append, kn]
      by_cases c0 : c.cnt = 0
      · rw [ite_eq_left c0, kph] at b1
        cases mt : m t
        · simp [mt]
        · have z : t % S = 0 := by rw [mt] at b1; simpa using b1
          simp [mt, z, c0]
      · have none : (m t && decide (t % S = 0)) = false := by
          obtain ⟨_, p, tp, mp, rest⟩ := kb c0
          rw [ite_eq_right c0] at b1
          by_cases cs : c.cnt < S
          · have : t % S = c.cnt := by rw [tp, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt cs]
            simp [this, c0]
          · rw [ite_eq_right cs] at b1; simp [b1]
        simp [none, c0]

/-- **Whoever waits for `room` never sets `bad`**: whole steps are marked, and a last step begins only while `cnt = 0`. -/
theorem room_enough {S N : ℕ} (hS : 0 < S) (m : ℕ → Bool) (whole : ∀ q, m q = m (q / S * S)) (room : ∀ p, m (p * S) = true → (ctlRun S N m (p * S)).cnt = 0) (t : ℕ) :
    (ctlRun S N m t).bad = false := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨kph, _, ki, kb, _⟩ := ctl_knows hS m t ih
    set c := ctlRun S N m t with hc
    show (c.bad || (if c.cnt = 0 then m t && decide (c.ph ≠ 0) else if c.cnt < S then !m t else m t)) = false
    have dm : t / S * S + t % S = t := Nat.div_add_mod' t S
    have ml : t % S < S := Nat.mod_lt _ hS
    rw [ih, Bool.false_or]
    by_cases c0 : c.cnt = 0
    · rw [ite_eq_left c0, kph]
      by_cases z : t % S = 0
      · simp [z]
      · have : m t = false := by
          rw [whole t]; by_contra q
          have := ki c0 (t / S * S) (by omega) (by simpa using q)
          rw [Nat.mul_div_cancel _ hS] at this; omega
        simp [this]
    · obtain ⟨_, p, tp, mp, rest⟩ := kb c0
      rw [ite_eq_right c0]
      by_cases cs : c.cnt < S
      · rw [ite_eq_left cs, whole t, step_of hS (by omega) (by omega : t < p * S + S), mp]; rfl
      · rw [ite_eq_right cs]
        by_contra q
        have mt : m (t / S * S) = true := by rw [← whole t]; simpa using q
        have le : p * S + S ≤ t / S * S := by
          have : p + 1 ≤ t / S := (Nat.le_div_iff_mul_le hS).mpr (by rw [Nat.succ_mul]; omega)
          calc p * S + S = (p + 1) * S := (Nat.succ_mul _ _).symm
            _ ≤ _ := Nat.mul_le_mul_right _ this
        by_cases z : t % S = 0
        · have := room _ mt
          rw [show t / S * S = t by omega] at this
          exact c0 this
        · rw [rest _ (by omega) le] at mt; exact absurd mt (by simp)

/-- Clocks without a mark add nothing to the number of matrices. -/
theorem count_upto {S A t : ℕ} (m : ℕ → Bool) (h : A ≤ t) (none : ∀ q, A ≤ q → q < t → m q = false) :
    ((List.range t).filter fun q => m q && decide (q % S = 0)).length = ((List.range A).filter fun q => m q && decide (q % S = 0)).length := by
  obtain ⟨d, rfl⟩ : ∃ d, t = A + d := ⟨t - A, by omega⟩
  have e : ((List.range d).map (A + ·)).filter (fun q => m q && decide (q % S = 0)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro q hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    rw [List.mem_range] at he
    simp [none (A + e) (by omega) (by omega)]
  rw [List.range_add, List.filter_append, List.length_append, e]; rfl

/-- What stands in the output register: a sum, its number of steps, `bad`, which result it is, of which matrix, and whether there is one. -/
structure Taken where
  r : Acc ℕ × ℕ
  T : ℕ
  bad : Bool
  n : ℕ
  q : ℕ
  v : Bool

structure Machine where
  tile : Tile
  hc : ℕ → ℕ → ℕ
  ctl : Ctl
  out : Taken

/-- One clock of the unit: every register gets its next value from the registers as they are now. -/
def unitStep (R C S F : ℕ) (rst v m : Bool) (wa wb : ℕ → Eight) (u : Machine) : Machine :=
  let on := ready rst u.tile
  let n := u.ctl.cnt - 2 * S
  { tile := tileStep S F rst v m wa wb u.tile
    hc := if on then lineStep u.tile.ct.h u.hc else fun _ _ => 0
    ctl := if on then ctlStep S (R * (C * S)) m u.ctl else ctlStart
    out := ⟨(u.tile.g.c (n / (C * S)) (n / S % C)).h (n % S), u.hc (n / (C * S) + n / S % C) (n % S), u.ctl.bad, n, u.ctl.q, on && decide (2 * S ≤ u.ctl.cnt)⟩ }

def unitRun (R C S F : ℕ) (v m : ℕ → Bool) (a b : ℕ → ℕ → Eight) (u : Machine) : ℕ → Machine
  | 0 => u
  | t + 1 => unitStep R C S F false (v t) (m t) (fun i => a i t) (fun j => b j t) (unitRun R C S F v m a b u t)

/-- What is printed, from the output register alone. -/
def printOut (o : Taken) : List ℕ :=
  outputFull natOps 38 10 21 8 8 6 5 3971 fun n => if n = "rp" then or1 natOps (or1 natOps o.r.2 (natOps.lt limit16 o.T)) (if o.bad then 1 else 0) else regIn o.r.1 (fun _ => o.T * 10) n

theorem printOut_sure {o : Taken} {g ex fr : ℕ} (h : printOut o = [g, ex, fr, 0]) : o.bad = false ∧ print16 o.r o.T = [g, ex, fr, 0] := by
  have h' := h
  unfold printOut outputFull at h
  have big := finishS_big h
  simp only [ite_true] at big
  obtain ⟨r0, l0⟩ := (or1_eq_zero (by split_ifs <;> norm_num)).mp big
  refine ⟨by cases e : o.bad <;> simp_all, ?_⟩
  rw [← h']
  unfold printOut print16
  congr 1
  funext n
  by_cases e : n = "rp"
  · simp only [e, ite_true]; rw [big, r0]
  · simp only [e, ite_false]

theorem empty_prints : printOut ⟨start16, 0, false, 0, 0, false⟩ = [0, 0, 0, 0] := by decide +kernel

/-- A matrix without any valid step: no products, zero steps, and the printed answer is 0, without "not sure". -/
theorem empty_is_zero (n q : ℕ) (v : Bool) : printOut ⟨start16, 0, false, n, q, v⟩ = [0, 0, 0, 0] := empty_prints

theorem unit_tile (R C S F : ℕ) (v m : ℕ → Bool) (a b : ℕ → ℕ → Eight) (u : Machine) (t : ℕ) : (unitRun R C S F v m a b u t).tile = tileRun S F v m a b u.tile t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [unitRun, unitStep, tileRun, ih]

/-- **The whole unit, from power-on, with anything at all on its wires.** `x`: anything in the registers. One clock with `rst`, `F ≥ R + C + S` clocks with anything on the wires, then any words, any valid bits, any marks.
In whatever clock the output register says that it holds a result, and the number printed from it is not marked "not sure": there is a matrix, steps `M .. M + K - 1`, that begins at the start or right after a last step
and whose only last step is its own; its last clock was `S + n + 1` clocks before the result was taken; and the number is the exact sum of the products of its valid steps for result `n`, rounded once to bf16.
`q` counts the marks of last steps up to the end of this very matrix, this one included, modulo 256; no later mark can shift it. Result `n` is row `n / (C S)`, column `n / S % C`, place `n % S`. -/
theorem unit_right (R C S F : ℕ) (hF : R + C + S ≤ F) (hS : 0 < S) (x : Machine) (v0 m0 : Bool) (a0 b0 : ℕ → Eight) (v' m' : ℕ → Bool) (a' b' : ℕ → ℕ → Eight)
    (v mark : ℕ → Bool) (a b : ℕ → ℕ → Eight) (sa : ∀ i t n, Stored16 (a i t n)) (sb : ∀ j t n, Stored16 (b j t n)) (t : ℕ) {g ex fr : ℕ} :
    let o := (unitRun R C S F v mark a b (unitRun R C S F v' m' a' b' (unitStep R C S F true v0 m0 a0 b0 x) F) (t + 1)).out
    o.v = true → printOut o = [g, ex, fr, 0] →
    ∃ M K, 0 < K ∧ (M = 0 ∨ ∀ s < S, mark ((M - 1) * S + s) = true) ∧ (∀ m < K, ∀ s < S, mark ((M + m) * S + s) = decide (m + 1 = K)) ∧
      t = (M + K) * S + S + o.n ∧ o.n < R * (C * S) ∧ o.q = ((List.range ((M + K) * S)).filter fun c => mark c && decide (c % S = 0)).length % 256 ∧
      CorrectS 8 8 127 (((List.range K).filter fun m => v ((M + m) * S + o.n % S)).map fun m =>
        ∑ n, bf16 (a (o.n / (C * S)) ((M + m) * S + o.n % S) n) * bf16 (b (o.n / S % C) ((M + m) * S + o.n % S) n)).sum g ex fr := by
  set u0 := unitRun R C S F v' m' a' b' (unitStep R C S F true v0 m0 a0 b0 x) F with hu0
  have t0 : u0.tile = tileRun S F v' m' a' b' (tileStep S F true v0 m0 a0 b0 x.tile) F := unit_tile ..
  have re := fun t => tile_restart R C S F hF x.tile v0 m0 a0 b0 v' m' a' b' v mark a b t
  -- the clocks after the reset leave the new registers at their start
  have start : u0.ctl = ctlStart ∧ u0.hc = fun _ _ => 0 := by
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have cl := clean_run S (F' + 1) v' m' a' b' _ (clean_first S (F' + 1) v0 m0 a0 b0 x.tile) F' (by omega)
    have on : ready false (unitRun R C S (F' + 1) v' m' a' b' (unitStep R C S (F' + 1) true v0 m0 a0 b0 x) F').tile = false := by
      rw [unit_tile]; unfold ready; rw [show (unitStep R C S (F' + 1) true v0 m0 a0 b0 x).tile = tileStep S (F' + 1) true v0 m0 a0 b0 x.tile from rfl, cl.fl]; simp
    rw [hu0]
    constructor
    · show (if ready false (unitRun R C S (F' + 1) v' m' a' b' (unitStep R C S (F' + 1) true v0 m0 a0 b0 x) F').tile = true then _ else ctlStart) = ctlStart
      rw [ite_eq_right (by rw [on]; exact Bool.false_ne_true)]
    · show (if ready false (unitRun R C S (F' + 1) v' m' a' b' (unitStep R C S (F' + 1) true v0 m0 a0 b0 x) F').tile = true then _ else fun _ _ => 0) = fun _ _ => 0
      rw [ite_eq_right (by rw [on]; exact Bool.false_ne_true)]
  have tl : ∀ t, (unitRun R C S F v mark a b u0 t).tile = tileRun S F v mark a b (tileRun S F v' m' a' b' (tileStep S F true v0 m0 a0 b0 x.tile) F) t := fun t => by rw [unit_tile, t0]
  have on : ∀ t, ready false (unitRun R C S F v mark a b u0 t).tile = true := fun t => by rw [tl]; exact (re t).2.2.1
  have hctl : ∀ t, (unitRun R C S F v mark a b u0 t).ctl = ctlRun S (R * (C * S)) mark t := by
    intro t
    induction t with
    | zero => exact start.1
    | succ t ih =>
      show (if ready false (unitRun R C S F v mark a b u0 t).tile = true then ctlStep S (R * (C * S)) (mark t) (unitRun R C S F v mark a b u0 t).ctl else ctlStart) = _
      rw [ite_eq_left (on t), ih]; rfl
  have hhc : ∀ t, (unitRun R C S F v mark a b u0 t).hc = lineRun (fun _ => 0) (fun t => (counters S limit16 v mark t).h) t := by
    intro t
    induction t with
    | zero => exact start.2
    | succ t ih =>
      show (if ready false (unitRun R C S F v mark a b u0 t).tile = true then lineStep (unitRun R C S F v mark a b u0 t).tile.ct.h (unitRun R C S F v mark a b u0 t).hc else fun _ _ => 0) = _
      rw [ite_eq_left (on t), ih, tl, (re t).2.1]; rfl
  intro o ov op
  obtain ⟨obad, op⟩ := printOut_sure op
  have obad' : (ctlRun S (R * (C * S)) mark t).bad = false := by rw [← hctl]; exact obad
  have ov' : 2 * S ≤ (ctlRun S (R * (C * S)) mark t).cnt := by
    have : (ready false (unitRun R C S F v mark a b u0 t).tile && decide (2 * S ≤ (unitRun R C S F v mark a b u0 t).ctl.cnt)) = true := ov
    rw [on, Bool.true_and, hctl] at this; exact of_decide_eq_true this
  have on' : o.n = (ctlRun S (R * (C * S)) mark t).cnt - 2 * S := by rw [← hctl]; rfl
  have kn := ctl_knows hS mark t obad'
  obtain ⟨lt, p, tp, mp, rest⟩ := kn.busy (by omega)
  have nl : o.n < R * (C * S) := by omega
  have ct : t = p * S + 2 * S + o.n := by omega
  have CS : 0 < C * S := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at nl; omega
  have C0 : 0 < C := Nat.pos_of_ne_zero fun h => by rw [h, Nat.zero_mul] at CS; omega
  -- where the matrix begins: after the greatest marked step before p
  obtain ⟨M, Mp, Mb, Mi⟩ : ∃ M ≤ p, (M = 0 ∨ mark ((M - 1) * S) = true) ∧ ∀ q, M ≤ q → q < p → mark (q * S) = false := by
    clear_value o
    clear kn lt tp mp rest ct
    induction p with
    | zero => exact ⟨0, le_rfl, Or.inl rfl, fun q _ h => absurd h (by omega)⟩
    | succ p ih =>
      cases h : mark (p * S)
      · obtain ⟨M, h1, h2, h3⟩ := ih
        refine ⟨M, by omega, h2, fun q h4 h5 => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h5 with h6 | rfl
        · exact h3 q h4 h6
        · exact h
      · exact ⟨p + 1, le_rfl, Or.inr h, fun q h1 h2 => absurd h1 (by omega)⟩
  have all : ∀ q ≤ p, ∀ s < S, mark (q * S + s) = mark (q * S) := fun q hq s hs => by
    have := Nat.mul_le_mul_right S hq
    rw [kn.whole _ (by omega), step_of hS (Nat.le_add_right _ _) (by omega)]
  have before : M = 0 ∨ ∀ s < S, mark ((M - 1) * S + s) = true := Mb.imp id fun h s hs => by rw [all _ (by omega) s hs, h]
  have inside : ∀ m < p + 1 - M, ∀ s < S, mark ((M + m) * S + s) = decide (m + 1 = p + 1 - M) := fun m hm s hs => by
    rw [all _ (by omega) s hs]
    by_cases e : m + 1 = p + 1 - M
    · rw [show M + m = p by omega, mp, decide_eq_true e]
    · rw [Mi _ (by omega) (by omega), decide_eq_false e]
  have MK : M + (p + 1 - M) = p + 1 := by omega
  have MKS : (M + (p + 1 - M)) * S = p * S + S := by rw [MK, Nat.succ_mul]
  set i := o.n / (C * S) with hi
  set j := o.n / S % C with hj
  have iR : i < R := (Nat.div_lt_iff_lt_mul CS).mpr nl
  have jC : j < C := Nat.mod_lt _ C0
  have sS : o.n % S < S := Nat.mod_lt _ hS
  have ij : i + j ≤ o.n := by
    have e1 : i = o.n / S / C := by rw [hi, Nat.mul_comm, Nat.div_div_eq_div_mul]
    have e2 := Nat.div_add_mod' (o.n / S) C
    have e3 : i ≤ i * C := Nat.le_mul_of_pos_right _ C0
    have e4 := Nat.div_le_self o.n S
    rw [← e1] at e2
    omega
  refine ⟨M, p + 1 - M, by omega, before, inside, by rw [MKS]; omega, nl, by rw [MKS, ← count_upto mark (show p * S + S ≤ t by omega) (fun q h1 h2 => rest q h2 h1), ← kn.no, ← hctl]; rfl, ?_⟩
  refine tile_right hS v mark a b sa sb M (p + 1 - M) (by omega) before inside (o.n - (i + j)) (fun e he => ?_) i j (o.n % S) sS (g := g) (ex := ex) (fr := fr) ?_
  · have he' : e < o.n := lt_of_lt_of_le he (Nat.sub_le _ _)
    have l1 : p * S + S + e < t := by rw [ct]; clear_value o; omega
    rw [MKS]; exact rest _ l1 (Nat.le_add_right _ _)
  · have T1 : i + j + 1 + ((M + (p + 1 - M)) * S + S - 1 + (o.n - (i + j))) = t := by rw [MKS]; omega
    have r1 : o.r = ((tile16 S v mark a b t).c i j).h (o.n % S) := by
      rw [← (re t).1 i iR j jC, ← tl]; rfl
    have r2 : o.T = (counters S limit16 v mark ((M + (p + 1 - M)) * S + S - 1 + (o.n - (i + j)))).h (o.n % S) := by
      have : o.T = (unitRun R C S F v mark a b u0 t).hc (i + j) (o.n % S) := rfl
      rw [this, hhc, lineRun_late, late, ite_eq_right (by omega)]
      congr 2; omega
    rw [T1, ← r1, ← r2]
    exact op

/-- The control part after power-on, one reset and `F` clocks: the counter from its start, and the unit is ready. -/
theorem unit_ctl (R C S F : ℕ) (hF : R + C + S ≤ F) (x : Machine) (v0 m0 : Bool) (a0 b0 : ℕ → Eight) (v' m' : ℕ → Bool) (a' b' : ℕ → ℕ → Eight)
    (v mark : ℕ → Bool) (a b : ℕ → ℕ → Eight) (t : ℕ) :
    let u := unitRun R C S F v mark a b (unitRun R C S F v' m' a' b' (unitStep R C S F true v0 m0 a0 b0 x) F) t
    u.ctl = ctlRun S (R * (C * S)) mark t ∧ ready false u.tile = true := by
  set u0 := unitRun R C S F v' m' a' b' (unitStep R C S F true v0 m0 a0 b0 x) F with hu0
  have t0 : u0.tile = tileRun S F v' m' a' b' (tileStep S F true v0 m0 a0 b0 x.tile) F := unit_tile ..
  have re := fun t => tile_restart R C S F hF x.tile v0 m0 a0 b0 v' m' a' b' v mark a b t
  have start : u0.ctl = ctlStart := by
    by_cases F0 : F = 0
    · subst F0; rw [hu0]; show (if ready true x.tile = true then ctlStep S (R * (C * S)) m0 x.ctl else ctlStart) = ctlStart; rw [ite_eq_right (by simp [ready])]
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have cl := clean_run S (F' + 1) v' m' a' b' _ (clean_first S (F' + 1) v0 m0 a0 b0 x.tile) F' (by omega)
    have on : ready false (unitRun R C S (F' + 1) v' m' a' b' (unitStep R C S (F' + 1) true v0 m0 a0 b0 x) F').tile = false := by
      rw [unit_tile]; unfold ready; rw [show (unitStep R C S (F' + 1) true v0 m0 a0 b0 x).tile = tileStep S (F' + 1) true v0 m0 a0 b0 x.tile from rfl, cl.fl]; simp
    rw [hu0]
    show (if ready false (unitRun R C S (F' + 1) v' m' a' b' (unitStep R C S (F' + 1) true v0 m0 a0 b0 x) F').tile = true then _ else ctlStart) = ctlStart
    rw [ite_eq_right (by rw [on]; exact Bool.false_ne_true)]
  have on : ∀ t, ready false (unitRun R C S F v mark a b u0 t).tile = true := fun t => by rw [unit_tile, t0]; exact (re t).2.2.1
  intro u
  refine ⟨?_, on t⟩
  show (unitRun R C S F v mark a b u0 t).ctl = _
  induction t with
  | zero => exact start
  | succ t ih =>
    show (if ready false (unitRun R C S F v mark a b u0 t).tile = true then ctlStep S (R * (C * S)) (mark t) (unitRun R C S F v mark a b u0 t).ctl else ctlStart) = _
    rw [ite_eq_left (on t), ih]; rfl

/-- **Every result comes, once, in its place.** From power-on as in `unit_right`; whole steps are marked, and a last step begins only when `room` is on (`cnt = 0`).
Then for every matrix (last step `p`) and every `n < R C S` the output register holds, `2 S + n` clocks after the last step began, a result, without the warning, with the numbers `n` and `q` of just this matrix;
and whenever it holds a result, that is result `n` of the matrix with last step `p` for exactly one pair `(p, n)`. A result that is "not sure" has its place too. -/
theorem every_answer_once (R C S F : ℕ) (hF : R + C + S ≤ F) (hS : 0 < S) (x : Machine) (v0 m0 : Bool) (a0 b0 : ℕ → Eight) (v' m' : ℕ → Bool) (a' b' : ℕ → ℕ → Eight)
    (v mark : ℕ → Bool) (a b : ℕ → ℕ → Eight) :
    let u := unitRun R C S F v mark a b (unitRun R C S F v' m' a' b' (unitStep R C S F true v0 m0 a0 b0 x) F)
    (∀ c, mark c = mark (c / S * S)) → (∀ p, mark (p * S) = true → (u (p * S)).ctl.cnt = 0) →
    (∀ p n, mark (p * S) = true → n < R * (C * S) → (u (p * S + 2 * S + n + 1)).out.v = true ∧ (u (p * S + 2 * S + n + 1)).out.bad = false ∧ (u (p * S + 2 * S + n + 1)).out.n = n ∧
      (u (p * S + 2 * S + n + 1)).out.q = ((List.range ((p + 1) * S)).filter fun c => mark c && decide (c % S = 0)).length % 256) ∧
    ∀ t, (u (t + 1)).out.v = true → ∃! pn : ℕ × ℕ, mark (pn.1 * S) = true ∧ pn.2 < R * (C * S) ∧ t = pn.1 * S + 2 * S + pn.2 := by
  intro u whole room
  have hc : ∀ t, (u t).ctl = ctlRun S (R * (C * S)) mark t ∧ ready false (u t).tile = true := fun t => unit_ctl R C S F hF x v0 m0 a0 b0 v' m' a' b' v mark a b t
  have room' : ∀ p, mark (p * S) = true → (ctlRun S (R * (C * S)) mark (p * S)).cnt = 0 := fun p h => by rw [← (hc _).1]; exact room p h
  have ok := room_enough hS mark whole room'
  have walk : ∀ p, mark (p * S) = true → ∀ k, k + 1 < 2 * S + R * (C * S) → (ctlRun S (R * (C * S)) mark (p * S + (k + 1))).cnt = k + 1 := by
    intro p h k
    induction k with
    | zero =>
      intro _
      show (ctlStep S (R * (C * S)) (mark (p * S)) (ctlRun S (R * (C * S)) mark (p * S))).cnt = 1
      simp [ctlStep, room' p h, h]
    | succ k ih =>
      intro l
      show (ctlStep S (R * (C * S)) (mark (p * S + (k + 1))) (ctlRun S (R * (C * S)) mark (p * S + (k + 1)))).cnt = k + 2
      simp only [ctlStep, ih (by omega)]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have walk' : ∀ p n, mark (p * S) = true → n < R * (C * S) → (ctlRun S (R * (C * S)) mark (p * S + 2 * S + n)).cnt = 2 * S + n := fun p n h l => by
    have := walk p h (2 * S + n - 1) (by omega)
    rwa [show p * S + (2 * S + n - 1 + 1) = p * S + 2 * S + n by omega, show 2 * S + n - 1 + 1 = 2 * S + n by omega] at this
  constructor
  · intro p n h l
    have cn := walk' p n h l
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (ready false (u (p * S + 2 * S + n)).tile && decide (2 * S ≤ (u (p * S + 2 * S + n)).ctl.cnt)) = true
      rw [(hc _).2, (hc _).1, cn]; simp
    · show (u (p * S + 2 * S + n)).ctl.bad = false
      rw [(hc _).1]; exact ok _
    · show (u (p * S + 2 * S + n)).ctl.cnt - 2 * S = n
      rw [(hc _).1, cn]; omega
    · show (u (p * S + 2 * S + n)).ctl.q = _
      have kn := ctl_knows hS mark _ (ok (p * S + 2 * S + n))
      obtain ⟨_, p', tp, _, rest⟩ := kn.busy (by omega)
      rw [cn] at tp
      rw [(hc _).1, kn.no, show (p + 1) * S = p * S + S from Nat.succ_mul _ _, count_upto mark (show p * S + S ≤ p * S + 2 * S + n by omega) (fun q h1 h2 => rest q h2 (by omega))]
  · intro t ov
    have : (ready false (u t).tile && decide (2 * S ≤ (u t).ctl.cnt)) = true := ov
    rw [(hc _).2, Bool.true_and, (hc _).1] at this
    have big := of_decide_eq_true this
    obtain ⟨lt, p, tp, mp, _⟩ := (ctl_knows hS mark t (ok t)).busy (by omega)
    refine ⟨(p, (ctlRun S (R * (C * S)) mark t).cnt - 2 * S), ⟨mp, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
    rintro ⟨p2, n2⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have cn := walk' p2 n2 h1 h2
    rw [← h3] at cn
    have e : p2 * S = p * S := by omega
    rw [Nat.eq_of_mul_eq_mul_right hS e, cn]
    simp

end KC.Hw

#print axioms KC.Hw.ctl_knows
#print axioms KC.Hw.room_enough
#print axioms KC.Hw.empty_is_zero
#print axioms KC.Hw.unit_right
#print axioms KC.Hw.every_answer_once
