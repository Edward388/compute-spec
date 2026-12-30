import KC.Full

/-!
# A grid of accumulators

Operands move, sums stay. Cell `(i, j)` has a register for the operands of its row, one for those of its column, and its own accumulator. In every clock
the row operands go one cell to the right and the column operands one cell down; the accumulator takes what the two registers held. Row `i` is fed `i` clocks late,
column `j` is fed `j` clocks late.

* `cell_alone`: whatever machine sits in the cells, the state of cell `(i, j)` is the state of the same machine run alone on the operands of row `i` and column `j`, `i + j + 1` clocks later.
* `ring_turns`: an accumulator with `S` pipeline stages in its loop works on `S` sums in turn, and each sum is as if it were alone.
* `matrix_cell`: both together: every entry of the matrix product is what one accumulator computes alone from its row and its column.
* `matrix_sure_is_right`: so what is proved for the accumulator holds for every entry: sure means the exact sum, rounded once.

The clocked grid here has the register of the loop as one value. How a printed unit spreads that value over its pipeline registers is compared by tools, not proved here.
-/
namespace KC.Hw

section
variable {σ α β : Type}

/-- The registers of the grid: operands on their way, and the state of the machine in each cell. -/
structure Grid (σ α β : Type) where
  a : ℕ → ℕ → α
  b : ℕ → ℕ → β
  c : ℕ → ℕ → σ

/-- One clock. `ia i`: what enters row `i` on the left, `ib j`: what enters column `j` at the top. -/
def gridStep (cell : σ → α → β → σ) (ia : ℕ → α) (ib : ℕ → β) (g : Grid σ α β) : Grid σ α β where
  a := fun i j => if j = 0 then ia i else g.a i (j - 1)
  b := fun i j => if i = 0 then ib j else g.b (i - 1) j
  c := fun i j => cell (g.c i j) (g.a i j) (g.b i j)

/-- A stream entered `d` clocks late, with `z` before it. -/
def late (z : α) (d : ℕ) (u : ℕ → α) (t : ℕ) : α := if t < d then z else u (t - d)

/-- The grid after `t` clocks; row `i` gets the stream `u i`, column `j` the stream `v j`. -/
def gridRun (cell : σ → α → β → σ) (init : σ) (za : α) (zb : β) (u : ℕ → ℕ → α) (v : ℕ → ℕ → β) : ℕ → Grid σ α β
  | 0 => ⟨fun _ _ => za, fun _ _ => zb, fun _ _ => init⟩
  | t + 1 => gridStep cell (fun i => late za i (u i) t) (fun j => late zb j (v j) t) (gridRun cell init za zb u v t)

/-- One machine by itself after `n` clocks. -/
def alone (cell : σ → α → β → σ) (init : σ) (u : ℕ → α) (v : ℕ → β) : ℕ → σ
  | 0 => init
  | n + 1 => cell (alone cell init u v n) (u n) (v n)

variable (cell : σ → α → β → σ) (init : σ) (za : α) (zb : β) (u : ℕ → ℕ → α) (v : ℕ → ℕ → β)

theorem grid_a (t : ℕ) : ∀ i j, (gridRun cell init za zb u v t).a i j = late za (i + j + 1) (u i) t := by
  induction t with
  | zero => intro i j; simp [gridRun, late]
  | succ t ih =>
    intro i j
    show (if j = 0 then late za i (u i) t else (gridRun cell init za zb u v t).a i (j - 1)) = _
    rcases j with _ | j
    · simp only [ite_true, late]
      by_cases h : t < i
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]; congr 1; omega
    · rw [ite_eq_right (by omega), ih]
      simp only [late, Nat.add_sub_cancel]
      by_cases h : t < i + j + 1
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]; congr 1; omega

theorem grid_b (t : ℕ) : ∀ i j, (gridRun cell init za zb u v t).b i j = late zb (i + j + 1) (v j) t := by
  induction t with
  | zero => intro i j; simp [gridRun, late]
  | succ t ih =>
    intro i j
    show (if i = 0 then late zb j (v j) t else (gridRun cell init za zb u v t).b (i - 1) j) = _
    rcases i with _ | i
    · simp only [ite_true, late]
      by_cases h : t < j
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]; congr 1; omega
    · rw [ite_eq_right (by omega), ih]
      simp only [late, Nat.add_sub_cancel]
      by_cases h : t < i + j + 1
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]; congr 1; omega

/-- Before its first operands arrive, a cell stays in its first state. -/
theorem cell_waits (hz : cell init za zb = init) (i j : ℕ) : ∀ t ≤ i + j + 1, (gridRun cell init za zb u v t).c i j = init := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    show cell ((gridRun cell init za zb u v t).c i j) ((gridRun cell init za zb u v t).a i j) ((gridRun cell init za zb u v t).b i j) = init
    rw [ih (by omega), grid_a, grid_b, late, late, ite_eq_left (by omega), ite_eq_left (by omega), hz]

/-- **Every cell is the same machine run alone** on the operands of its row and its column, `i + j + 1` clocks later. No other row or column has any influence. -/
theorem cell_alone (hz : cell init za zb = init) (i j n : ℕ) :
    (gridRun cell init za zb u v (i + j + 1 + n)).c i j = alone cell init (u i) (v j) n := by
  induction n with
  | zero => exact cell_waits cell init za zb u v hz i j _ (by omega)
  | succ n ih =>
    show cell ((gridRun cell init za zb u v (i + j + 1 + n)).c i j) ((gridRun cell init za zb u v (i + j + 1 + n)).a i j)
      ((gridRun cell init za zb u v (i + j + 1 + n)).b i j) = cell _ _ _
    rw [ih, grid_a, grid_b, late, late, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- A loop of `S` stages: place 0 is worked on, the result comes back at the end of the queue. -/
def ringStep (S : ℕ) (f : σ → α → β → σ) (g : ℕ → σ) (x : α) (y : β) : ℕ → σ := fun k => if k + 1 = S then f (g 0) x y else g (k + 1)

/-- **The sums that share one accumulator do not mix.** After `n` clocks place `k` holds sum number `(n + k) % S`, with `(n + k) / S` steps done, each on its own operands. -/
theorem ring_turns {S : ℕ} (hS : 0 < S) (f : σ → α → β → σ) (x : ℕ → α) (y : ℕ → β) (n : ℕ) : ∀ k < S,
    alone (ringStep S f) (fun _ => init) x y n k =
      alone f init (fun m => x (m * S + (n + k) % S)) (fun m => y (m * S + (n + k) % S)) ((n + k) / S) := by
  induction n with
  | zero => intro k hk; simp [Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk, alone]
  | succ n ih =>
    intro k hk
    show (if k + 1 = S then f (alone (ringStep S f) (fun _ => init) x y n 0) (x n) (y n) else alone (ringStep S f) (fun _ => init) x y n (k + 1)) = _
    by_cases h : k + 1 = S
    · have e : n + 1 + k = n + S := by omega
      rw [ite_eq_left h, ih 0 hS, e, Nat.add_mod_right, Nat.add_div_right n hS, Nat.add_zero]
      show _ = f _ (x (n / S * S + n % S)) (y (n / S * S + n % S))
      rw [Nat.div_add_mod']
    · rw [ite_eq_right h, ih (k + 1) (by omega)]
      have e : n + (k + 1) = n + 1 + k := by omega
      rw [e]

/-- **The matrix product.** `a i k`: the operands of row `i` in step `k`; `b j k`: those of column `j`. Row operands stay for `S` clocks, the columns `j S, ..., j S + S - 1` take turns.
After `S K` clocks and the way through the grid, place `s` of cell `(i, j)` is the accumulator run alone on row `i` and column `j S + s`. -/
theorem matrix_cell {S : ℕ} (hS : 0 < S) (f : σ → α → β → σ) (hz : f init za zb = init) (a : ℕ → ℕ → α) (b : ℕ → ℕ → β) (i j s K : ℕ) (hs : s < S) :
    (gridRun (ringStep S f) (fun _ => init) za zb (fun i t => a i (t / S)) (fun j t => b (j * S + t % S) (t / S)) (i + j + 1 + S * K)).c i j s =
      alone f init (a i) (b (j * S + s)) K := by
  have hz' : ringStep S f (fun _ => init) za zb = fun _ => init := by funext k; unfold ringStep; split_ifs <;> simp [hz]
  rw [cell_alone _ _ _ _ _ _ hz', ring_turns init hS f _ _ _ s hs]
  have e1 : (S * K + s) % S = s := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  have e2 : (S * K + s) / S = K := by rw [Nat.mul_add_div hS, Nat.div_eq_of_lt hs, Nat.add_zero]
  have e3 : ∀ m, (m * S + s) / S = m := fun m => by rw [Nat.mul_comm, Nat.mul_add_div hS, Nat.div_eq_of_lt hs, Nat.add_zero]
  have e4 : ∀ m, (m * S + s) % S = s := fun m => by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  simp only [e1, e2, e3, e4]
end

/-- Eight stored bf16 numbers, what one row or one column hands over per step. -/
abbrev Eight := Fin 8 → ℕ × ℕ × ℕ
def zeros8 : Eight := fun _ => (0, 0, 0)

/-- The accumulator for any bf16 input, window 38, as the machine of a cell. -/
def cell16 (r : Acc ℕ × ℕ) (x y : Eight) : Acc ℕ × ℕ := fullStep natOps 8 8 38 4 10 3 2 r fun i => (x i, y i)
def start16 : Acc ℕ × ℕ := (⟨0, 0, 126, 0⟩, 0)

theorem cell16_idle : cell16 start16 zeros8 zeros8 = start16 := by rfl

/-- The steps of one entry of the matrix. -/
def steps16 (x y : ℕ → Eight) (K : ℕ) : List (Fin 8 → Pair ℕ) := (List.range K).map fun k i => (x k i, y k i)

theorem alone16 (x y : ℕ → Eight) (K : ℕ) : alone cell16 start16 x y K = sum16unit 38 (steps16 x y K) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    show cell16 _ _ _ = _
    rw [ih]
    simp only [sum16unit, runFull, steps16, List.range_succ, List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rfl

/-- What the output circuit prints for place `s` of cell `(i, j)` after `K` steps in a grid whose accumulators have `S` stages. -/
def entry16 (S : ℕ) (a b : ℕ → ℕ → Eight) (K i j s : ℕ) : List ℕ :=
  let r := (gridRun (ringStep S cell16) (fun _ => start16) zeros8 zeros8 (fun i t => a i (t / S)) (fun j t => b (j * S + t % S) (t / S)) (i + j + 1 + S * K)).c i j s
  outputFull natOps 38 10 21 8 8 6 5 3971 fun n => if n = "rp" then r.2 else regIn r.1 (fun _ => K * 10) n

/-- **Every entry of the matrix product that is not marked "not sure" is the exact sum of its products, rounded once to bf16.** Any bf16 inputs, up to `2^20` products per entry,
any size of the grid, any number of pipeline stages. -/
theorem matrix_sure_is_right {S : ℕ} (hS : 0 < S) (a b : ℕ → ℕ → Eight) (K : ℕ) (hK : K * 8 ≤ 2 ^ 20) (ha : ∀ i k n, Stored16 (a i k n)) (hb : ∀ j k n, Stored16 (b j k n))
    (i j s : ℕ) (hs : s < S) {g ex f : ℕ} (sure : entry16 S a b K i j s = [g, ex, f, 0]) :
    CorrectS 8 8 127 ((List.range K).map fun k => ∑ n, bf16 (a i k n) * bf16 (b (j * S + s) k n)).sum g ex f := by
  have e : entry16 S a b K i j s = answer16 38 (steps16 (a i) (b (j * S + s)) K) := by
    unfold entry16 answer16
    rw [matrix_cell start16 zeros8 zeros8 hS cell16 cell16_idle a b i j s K hs, alone16]
    simp [steps16]
  rw [e] at sure
  have h := (sure_is_right (w := 38) (by norm_num) (by norm_num) (steps16 (a i) (b (j * S + s)) K) (by simpa [steps16] using hK) (by
    intro t ht n
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht
    exact ⟨ha i k n, hb _ k n⟩) sure).1
  simpa [steps16, List.map_map, Function.comp_def] using h

end KC.Hw

#print axioms KC.Hw.cell_alone
#print axioms KC.Hw.ring_turns
#print axioms KC.Hw.matrix_cell
#print axioms KC.Hw.matrix_sure_is_right
