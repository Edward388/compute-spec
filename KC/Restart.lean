import KC.Tile

/-!
# Reset of the tile

When the power comes on every register may hold anything. **One clock with `rst` is enough**: a small counter `fl` is set to `F` and keeps the tile in reset for `F` more clocks while zeros go through the
delay lines and the operand registers. While `rst` is on or `fl` is not 0 the tile is not `ready`: it takes nothing in and `done` is off.
* `tile_restart`: whatever was in the registers, after one clock with `rst` and `F` further clocks with anything on the wires, an `R x C` tile goes on exactly as `tile16` does from the start.
* `done_off`: without `ready` no result is announced.
* `done_says`: after a restart, `done` at cell `(i, j)` means that `S + i + j + 1` clocks earlier a last step came in, and nothing else.
Before the first `rst` no circuit can promise anything about its registers, `fl` included. So `rst` must be on when the power comes on; while it is on, `done` is off by a gate, not by a register.
-/
namespace KC.Hw

/-- All registers of the tile: delay lines of rows and columns, grid, step counters, line of marks, reset counter. -/
structure Tile where
  la : ℕ → ℕ → Eight × Bool
  lb : ℕ → ℕ → Eight
  g : Grid (Held (Acc ℕ × ℕ)) (Eight × Bool) Eight
  ct : Held ℕ
  dn : ℕ → Bool
  fl : ℕ

def tileStart : Tile := ⟨fun _ _ => (zeros8, false), fun _ _ => zeros8, ⟨fun _ _ => (zeros8, false), fun _ _ => zeros8, fun _ _ => heldStart start16⟩, heldStart 0, fun _ => false, 0⟩

/-- `rst` is off and the reset counter has run out. -/
def ready (rst : Bool) (x : Tile) : Bool := !rst && decide (x.fl = 0)

/-- One clock of the whole tile. -/
def tileStep (S F : ℕ) (rst v m : Bool) (wa wb : ℕ → Eight) (x : Tile) : Tile :=
  let on := ready rst x
  let ua := fun i => (gate (v && on) (wa i), m && on)
  let ub := fun j => gate (v && on) (wb j)
  let ia := fun i => if i = 0 then ua i else x.la i (i - 1)
  let ib := fun j => if j = 0 then ub j else x.lb j (j - 1)
  { la := fun i => lineStep (ua i) (x.la i)
    lb := fun j => lineStep (ub j) (x.lb j)
    g := if on then gridStep (heldStep S cell16 start16) ia ib x.g else gridReset (heldStart start16) ia ib x.g
    ct := if on then heldStep S (fun n (x : Bool) (_ : Unit) => countTo limit16 n x) 0 x.ct (v, m) () else heldStart 0
    dn := lineStep (m && on) x.dn
    fl := if rst then F else x.fl - 1 }

/-- "A new result stands in cell `(i, j)`." -/
def done (S : ℕ) (rst : Bool) (x : Tile) (i j : ℕ) : Bool := x.dn (S + i + j) && ready rst x

theorem done_off (S : ℕ) (rst : Bool) (x : Tile) (i j : ℕ) (h : ready rst x = false) : done S rst x i j = false := by
  unfold done; rw [h, Bool.and_false]

/-- Clocks without `rst`, from any state. -/
def tileRun (S F : ℕ) (v m : ℕ → Bool) (a b : ℕ → ℕ → Eight) (x : Tile) : ℕ → Tile
  | 0 => x
  | t + 1 => tileStep S F false (v t) (m t) (fun i => a i t) (fun j => b j t) (tileRun S F v m a b x t)

/-- Equal in everything an `R x C` tile has. -/
structure Same (R C D : ℕ) (x y : Tile) : Prop where
  la : ∀ i < R, ∀ k < i, x.la i k = y.la i k
  lb : ∀ j < C, ∀ k < j, x.lb j k = y.lb j k
  a : ∀ i < R, ∀ j < C, x.g.a i j = y.g.a i j
  b : ∀ i < R, ∀ j < C, x.g.b i j = y.g.b i j
  c : ∀ i < R, ∀ j < C, x.g.c i j = y.g.c i j
  ct : x.ct = y.ct
  dn : ∀ k < D, x.dn k = y.dn k
  fl : x.fl = y.fl

theorem same_step {R C D : ℕ} (S F : ℕ) (rst v m : Bool) (wa wb : ℕ → Eight) {x y : Tile} (h : Same R C D x y) :
    Same R C D (tileStep S F rst v m wa wb x) (tileStep S F rst v m wa wb y) := by
  have on : ready rst x = ready rst y := by unfold ready; rw [h.fl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi k hk
    simp only [tileStep, lineStep, on]
    split_ifs with k0
    · rfl
    · exact h.la i hi _ (by omega)
  · intro j hj k hk
    simp only [tileStep, lineStep, on]
    split_ifs with k0
    · rfl
    · exact h.lb j hj _ (by omega)
  · intro i hi j hj
    simp only [tileStep, on]
    cases ready rst y <;> simp only [gridReset, gridStep, Bool.false_eq_true, ite_false, ite_true] <;> split_ifs <;>
      first | rfl | exact h.la i hi _ (by omega) | exact h.a i hi _ (by omega)
  · intro i hi j hj
    simp only [tileStep, on]
    cases ready rst y <;> simp only [gridReset, gridStep, Bool.false_eq_true, ite_false, ite_true] <;> split_ifs <;>
      first | rfl | exact h.lb j hj _ (by omega) | exact h.b _ (by omega) j hj
  · intro i hi j hj
    simp only [tileStep, on]
    cases ready rst y
    · rfl
    · simp only [gridStep, ite_true]
      rw [h.a i hi j hj, h.b i hi j hj, h.c i hi j hj]
  · simp only [tileStep, on, h.ct]
  · intro k hk
    simp only [tileStep, lineStep, on]
    split_ifs with k0
    · rfl
    · exact h.dn _ (by omega)
  · simp only [tileStep, h.fl]

theorem same_run {R C D : ℕ} (S F : ℕ) (v m : ℕ → Bool) (a b : ℕ → ℕ → Eight) {x y : Tile} (h : Same R C D x y) (t : ℕ) :
    Same R C D (tileRun S F v m a b x t) (tileRun S F v m a b y t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact same_step S F _ _ _ _ _ ih

/-- What is clean `k` clocks after the clock with `rst`. -/
structure Clean (F k : ℕ) (x : Tile) : Prop where
  la : ∀ i, ∀ q ≤ k, x.la i q = (zeros8, false)
  lb : ∀ j, ∀ q ≤ k, x.lb j q = zeros8
  a : ∀ i j, 0 < i + j → i + j ≤ k → x.g.a i j = (zeros8, false)
  b : ∀ i j, 0 < i + j → i + j ≤ k → x.g.b i j = zeros8
  a0 : x.g.a 0 0 = (zeros8, false)
  b0 : x.g.b 0 0 = zeros8
  c : ∀ i j, x.g.c i j = heldStart start16
  ct : x.ct = heldStart 0
  dn : ∀ q ≤ k, x.dn q = false
  fl : x.fl = F - k

theorem clean_first (S F : ℕ) (v m : Bool) (wa wb : ℕ → Eight) (x : Tile) : Clean F 0 (tileStep S F true v m wa wb x) := by
  have on : ready true x = false := rfl
  constructor
  · intro i q hq; obtain rfl : q = 0 := by omega
    simp [tileStep, lineStep, on, gate]
  · intro i q hq; obtain rfl : q = 0 := by omega
    simp [tileStep, lineStep, on, gate]
  · intro i j h1 h2; omega
  · intro i j h1 h2; omega
  · simp [tileStep, on, gate, gridReset, gridStep]
  · simp [tileStep, on, gate, gridReset, gridStep]
  · intro i j; simp [tileStep, on, gridReset]
  · simp [tileStep, on]
  · intro q hq; obtain rfl : q = 0 := by omega
    simp [tileStep, lineStep, on]
  · simp [tileStep]

theorem clean_next (S F k : ℕ) (hk : k < F) (v m : Bool) (wa wb : ℕ → Eight) (x : Tile) (h : Clean F k x) : Clean F (k + 1) (tileStep S F false v m wa wb x) := by
  have on : ready false x = false := by
    unfold ready; rw [h.fl]; simp; omega
  constructor
  · intro i q hq
    simp only [tileStep, lineStep, on, Bool.and_false, gate, Bool.false_eq_true, ite_false]
    split_ifs
    · rfl
    · exact h.la i _ (by omega)
  · intro i q hq
    simp only [tileStep, lineStep, on, Bool.and_false, gate, Bool.false_eq_true, ite_false]
    split_ifs
    · rfl
    · exact h.lb i _ (by omega)
  · intro i j h1 h2
    simp only [tileStep, on, Bool.and_false, gate, Bool.false_eq_true, ite_false, gridReset, gridStep]
    split_ifs
    · rfl
    · exact h.la i _ (by omega)
    · by_cases z : i + (j - 1) = 0
      · obtain ⟨rfl, z'⟩ : i = 0 ∧ j - 1 = 0 := by omega
        rw [z']; exact h.a0
      · exact h.a i _ (by omega) (by omega)
  · intro i j h1 h2
    simp only [tileStep, on, Bool.and_false, gate, Bool.false_eq_true, ite_false, gridReset, gridStep]
    split_ifs
    · rfl
    · exact h.lb j _ (by omega)
    · by_cases z : (i - 1) + j = 0
      · obtain ⟨z', rfl⟩ : i - 1 = 0 ∧ j = 0 := by omega
        rw [z']; exact h.b0
      · exact h.b _ j (by omega) (by omega)
  · simp [tileStep, on, gate, gridReset, gridStep]
  · simp [tileStep, on, gate, gridReset, gridStep]
  · intro i j; simp [tileStep, on, gridReset]
  · simp [tileStep, on]
  · intro q hq
    simp only [tileStep, lineStep, on, Bool.and_false]
    split_ifs
    · rfl
    · exact h.dn _ (by omega)
  · simp only [tileStep, Bool.false_eq_true, ite_false, h.fl]; omega

theorem clean_run (S F : ℕ) (v m : ℕ → Bool) (a b : ℕ → ℕ → Eight) (x : Tile) (h : Clean F 0 x) : ∀ k ≤ F, Clean F k (tileRun S F v m a b x k) := by
  intro k
  induction k with
  | zero => intro _; exact h
  | succ k ih => intro hk; exact clean_next S F k (by omega) _ _ _ _ _ (ih (by omega))

/-- From the start the tile with registers is `tile16`. -/
theorem start_run (S F : ℕ) (v m : ℕ → Bool) (a b : ℕ → ℕ → Eight) (t : ℕ) :
    let x := tileRun S F v m a b tileStart t
    (∀ i, x.la i = lineRun (zeros8, false) (fun t => (gate (v t) (a i t), m t)) t) ∧ (∀ j, x.lb j = lineRun zeros8 (fun t => gate (v t) (b j t)) t) ∧
      x.g = tile16 S v m a b t ∧ x.ct = counters S limit16 v m t ∧ x.dn = lineRun false m t ∧ x.fl = 0 := by
  induction t with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    have on : ready false (tileRun S F v m a b tileStart t) = true := by unfold ready; rw [h6]; rfl
    refine ⟨fun i => ?_, fun j => ?_, ?_, ?_, ?_, ?_⟩
    · simp only [tileRun, tileStep, on, Bool.and_true, h1]; rfl
    · simp only [tileRun, tileStep, on, Bool.and_true, h2]; rfl
    · simp only [tileRun, tileStep, on, Bool.and_true, h1, h2, h3, ite_true]
      show _ = gridStep _ (fun i => late _ i _ t) (fun j => late _ j _ t) _
      simp only [← line_late]
      rfl
    · simp only [tileRun, tileStep, on, h4, ite_true]; rfl
    · simp only [tileRun, tileStep, on, Bool.and_true, h5]; rfl
    · simp only [tileRun, tileStep, h6, Bool.false_eq_true, ite_false]

/-- **One clock with `rst` is enough.** `x`: anything in the registers. In the clock with `rst` and in the `F` clocks after it anything may stand on the wires (`v'`, `m'`, `a'`, `b'`).
From then on every cell and the counters of an `R x C` tile are those of `tile16` from its start, for which `tile_right` holds. -/
theorem tile_restart (R C S F : ℕ) (hF : R + C + S ≤ F) (x : Tile) (v0 m0 : Bool) (a0 b0 : ℕ → Eight) (v' m' : ℕ → Bool) (a' b' : ℕ → ℕ → Eight) (v m : ℕ → Bool) (a b : ℕ → ℕ → Eight) (t : ℕ) :
    let y := tileRun S F v m a b (tileRun S F v' m' a' b' (tileStep S F true v0 m0 a0 b0 x) F) t
    (∀ i < R, ∀ j < C, y.g.c i j = (tile16 S v m a b t).c i j) ∧ y.ct = counters S limit16 v m t ∧ ready false y = true ∧
      ∀ i < R, ∀ j < C, done S false y i j = late false (S + i + j + 1) m t := by
  have cl := clean_run S F v' m' a' b' _ (clean_first S F v0 m0 a0 b0 x) F le_rfl
  have s0 : Same R C (R + C + S) (tileRun S F v' m' a' b' (tileStep S F true v0 m0 a0 b0 x) F) tileStart := by
    refine ⟨fun i hi k hk => cl.la i k (by omega), fun j hj k hk => cl.lb j k (by omega), fun i hi j hj => ?_, fun i hi j hj => ?_, fun i _ j _ => cl.c i j, cl.ct, fun k hk => cl.dn k (by omega), ?_⟩
    · by_cases z : i + j = 0
      · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
        exact cl.a0
      · exact cl.a i j (by omega) (by omega)
    · by_cases z : i + j = 0
      · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
        exact cl.b0
      · exact cl.b i j (by omega) (by omega)
    · rw [cl.fl, Nat.sub_self]; rfl
  have s := same_run S F v m a b s0 t
  obtain ⟨_, _, h3, h4, h5, h6⟩ := start_run S F v m a b t
  have on : ready false (tileRun S F v m a b (tileRun S F v' m' a' b' (tileStep S F true v0 m0 a0 b0 x) F) t) = true := by unfold ready; rw [s.fl, h6]; rfl
  refine ⟨fun i hi j hj => by rw [s.c i hi j hj, h3], by rw [s.ct, h4], on, fun i hi j hj => ?_⟩
  unfold done
  rw [on, Bool.and_true, s.dn _ (by omega), h5, lineRun_late]

/-- **Everything together, from power-on.** `x`: anything in the registers. One clock with `rst`, then `F ≥ R + C + S` clocks with anything on the wires, then any bf16 numbers, any pauses, any matrices one after another.
For the matrix whose steps are `M .. M + K - 1`: if the number printed from cell `(i, j)`, place `s`, with the number of steps read from the counters `i + j + 1` clocks before, is not marked "not sure",
it is the exact sum of the products of the valid steps, rounded once to bf16. -/
theorem tile_right_after_reset (R C S F : ℕ) (hF : R + C + S ≤ F) (hS : 0 < S) (x : Tile) (v0 m0 : Bool) (a0 b0 : ℕ → Eight) (v' m' : ℕ → Bool) (a' b' : ℕ → ℕ → Eight)
    (v mark : ℕ → Bool) (a b : ℕ → ℕ → Eight) (sa : ∀ i t n, Stored16 (a i t n)) (sb : ∀ j t n, Stored16 (b j t n)) (M K : ℕ) (hK : 0 < K)
    (before : M = 0 ∨ ∀ s < S, mark ((M - 1) * S + s) = true) (inside : ∀ m < K, ∀ s < S, mark ((M + m) * S + s) = decide (m + 1 = K))
    (d : ℕ) (after : ∀ e < d, mark ((M + K) * S + e) = false) (i j s : ℕ) (hi : i < R) (hj : j < C) (hs : s < S) {g ex fr : ℕ} :
    let y := tileRun S F v mark a b (tileRun S F v' m' a' b' (tileStep S F true v0 m0 a0 b0 x) F)
    let t := (M + K) * S + S - 1 + d
    print16 (((y (i + j + 1 + t)).g.c i j).h s) ((y t).ct.h s) = [g, ex, fr, 0] →
    CorrectS 8 8 127 (((List.range K).filter fun m => v ((M + m) * S + s)).map fun m => ∑ n, bf16 (a i ((M + m) * S + s) n) * bf16 (b j ((M + m) * S + s) n)).sum g ex fr := by
  intro y t sure
  have h1 := (tile_restart R C S F hF x v0 m0 a0 b0 v' m' a' b' v mark a b (i + j + 1 + t)).1 i hi j hj
  have h2 := (tile_restart R C S F hF x v0 m0 a0 b0 v' m' a' b' v mark a b t).2.1
  refine tile_right hS v mark a b sa sb M K hK before inside d after i j s hs (g := g) (ex := ex) (fr := fr) ?_
  rw [← h1, ← h2]
  exact sure

end KC.Hw

#print axioms KC.Hw.done_off
#print axioms KC.Hw.tile_restart
#print axioms KC.Hw.tile_right_after_reset
