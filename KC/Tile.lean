import KC.Cell

/-!
# The front of the grid: valid bit, delays, step counter

All operands of a clock come together, with one bit "valid" and one bit "last step".
* A word whose clock is not valid is replaced by zeros **in the circuit** (`gate`); what stands on the wires does not matter.
* `line_late`: row `i` and column `j` then go through `i` and `j` registers.
* The counter is a cell of the same kind (`heldStep`): `S` numbers in turn, one for each of the columns that share an accumulator, handed over with the same mark. It stops at `limit + 1`.
  `count_exact`: what it hands over is the number of valid steps of that column and that matrix, or `limit + 1` if there were more than `limit`.
* `tile_right`: with "more than `limit`" joined to "not sure", no condition is left at all: any bf16 inputs, any length, any pauses, any matrices before.
A column that is not used is one whose clocks are never valid.
-/
namespace KC.Hw

section
variable {α : Type}

/-- A line of registers. -/
def lineStep (x : α) (r : ℕ → α) : ℕ → α := fun k => if k = 0 then x else r (k - 1)
def lineRun (z : α) (u : ℕ → α) : ℕ → ℕ → α
  | 0 => fun _ => z
  | t + 1 => lineStep (u t) (lineRun z u t)
/-- What comes out after `d` registers while `u t` goes in. -/
def lineOut (z : α) (u : ℕ → α) (d t : ℕ) : α := if d = 0 then u t else lineRun z u t (d - 1)

theorem lineRun_late (z : α) (u : ℕ → α) (t : ℕ) : ∀ k, lineRun z u t k = late z (k + 1) u t := by
  induction t with
  | zero => intro k; simp [lineRun, late]
  | succ t ih =>
    intro k
    show (if k = 0 then u t else lineRun z u t (k - 1)) = _
    rcases k with _ | k
    · simp [late]
    · rw [ite_eq_right (by omega), ih]
      simp only [late, Nat.add_sub_cancel]
      by_cases h : t < k + 1
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]; congr 1; omega

theorem line_late (z : α) (u : ℕ → α) (d t : ℕ) : lineOut z u d t = late z d u t := by
  unfold lineOut
  rcases d with _ | d
  · simp [late]
  · rw [ite_eq_right (by omega), lineRun_late, Nat.add_sub_cancel]
end

/-- Zeros unless the clock is valid. -/
def gate (v : Bool) (x : Eight) : Eight := if v then x else zeros8

/-- Count up to `limit + 1` and stay there. -/
def countTo (limit n : ℕ) (v : Bool) : ℕ := if v = true ∧ n ≤ limit then n + 1 else n

theorem countTo_run (limit : ℕ) (v : ℕ → Bool) (K : ℕ) :
    alone (fun n (x : Bool) (_ : Unit) => countTo limit n x) 0 v (fun _ => ()) K = min (((List.range K).filter fun m => v m).length) (limit + 1) := by
  induction K with
  | zero => simp [alone]
  | succ K ih =>
    show countTo limit (alone _ 0 v _ K) (v K) = _
    rw [ih, List.range_succ, List.filter_append, List.length_append]
    unfold countTo
    cases h : v K
    · simp [h]
    · simp only [h, true_and, List.filter_cons, ite_true, List.filter_nil, List.length_singleton]
      split_ifs <;> omega

/-- The counters: `S` numbers in turn, and those handed over. -/
def counters (S limit : ℕ) (v mark : ℕ → Bool) (t : ℕ) : Held ℕ :=
  alone (heldStep S (fun n (x : Bool) (_ : Unit) => countTo limit n x) 0) (heldStart 0) (fun t => (v t, mark t)) (fun _ => ()) t

/-- **The number handed over is the number of valid steps of this column in this matrix**, or `limit + 1` if there were more than `limit`; so it is never too small without saying so. -/
theorem count_exact {S : ℕ} (hS : 0 < S) (limit : ℕ) (v mark : ℕ → Bool) (M K : ℕ) (hK : 0 < K) (before : M = 0 ∨ ∀ s < S, mark ((M - 1) * S + s) = true)
    (inside : ∀ m < K, ∀ s < S, mark ((M + m) * S + s) = decide (m + 1 = K)) (d : ℕ) (after : ∀ e < d, mark ((M + K) * S + e) = false) (s : ℕ) (hs : s < S) :
    (counters S limit v mark ((M + K) * S + S - 1 + d)).h s = min (((List.range K).filter fun m => v ((M + m) * S + s)).length) (limit + 1) := by
  unfold counters
  rw [held_result S _ 0 (fun t => (v t, mark t)) (fun _ => ()) hS M K hK before inside d after s hs]
  exact countTo_run limit (fun m => v ((M + m) * S + s)) K

/-- `2^20` products are 131,072 steps. -/
def limit16 : ℕ := 131072

/-- The whole tile: gate, delays, grid. `a i t`, `b j t`: the words on the wires in clock `t`. -/
def tile16 (S : ℕ) (v mark : ℕ → Bool) (a b : ℕ → ℕ → Eight) (t : ℕ) : Grid (Held (Acc ℕ × ℕ)) (Eight × Bool) Eight :=
  gridRun (heldStep S cell16 start16) (heldStart start16) (zeros8, false) zeros8 (fun i t => (gate (v t) (a i t), mark t)) (fun j t => gate (v t) (b j t)) t

/-- What the output circuit prints for a register `r` and a number of steps `T`. More than `limit16` steps count as "not sure". `T * 10 = 8 T + 2 T` is wiring and one adder. -/
def print16 (r : Acc ℕ × ℕ) (T : ℕ) : List ℕ :=
  outputFull natOps 38 10 21 8 8 6 5 3971 fun n => if n = "rp" then or1 natOps r.2 (natOps.lt limit16 T) else regIn r.1 (fun _ => T * 10) n

theorem pairs_gate (v : Bool) (x y : Eight) : (fun n => (gate v x n, gate v y n)) = (if v then some (fun n => (x n, y n)) else none : Option (Fin 8 → Pair ℕ)).getD idle8 := by
  cases v <;> rfl

theorem filter_some (v : ℕ → Bool) (g : ℕ → Fin 8 → Pair ℕ) (l : List ℕ) :
    (l.map fun m => if v m then some (g m) else none).filterMap id = (l.filter fun m => v m).map g := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    simp only [List.filterMap_map, Function.comp_def, id] at ih ⊢
    cases h : v m <;> simp [h, ih]

/-- **Every number that the tile prints without "not sure" is the exact sum of the products of its valid steps, rounded once to bf16.**
Any bf16 numbers on the wires, any length, pauses anywhere, other matrices before and after with or without a pause; every cell `(i, j)`, every column `s` of those that share it. -/
theorem tile_right {S : ℕ} (hS : 0 < S) (v mark : ℕ → Bool) (a b : ℕ → ℕ → Eight) (sa : ∀ i t n, Stored16 (a i t n)) (sb : ∀ j t n, Stored16 (b j t n)) (M K : ℕ) (hK : 0 < K)
    (before : M = 0 ∨ ∀ s < S, mark ((M - 1) * S + s) = true) (inside : ∀ m < K, ∀ s < S, mark ((M + m) * S + s) = decide (m + 1 = K))
    (d : ℕ) (after : ∀ e < d, mark ((M + K) * S + e) = false) (i j s : ℕ) (hs : s < S) {g ex fr : ℕ}
    (sure : print16 (((tile16 S v mark a b (i + j + 1 + ((M + K) * S + S - 1 + d))).c i j).h s) ((counters S limit16 v mark ((M + K) * S + S - 1 + d)).h s) = [g, ex, fr, 0]) :
    CorrectS 8 8 127 (((List.range K).filter fun m => v ((M + m) * S + s)).map fun m => ∑ n, bf16 (a i ((M + m) * S + s) n) * bf16 (b j ((M + m) * S + s) n)).sum g ex fr := by
  set T := (counters S limit16 v mark ((M + K) * S + S - 1 + d)).h s with hT
  have Te := count_exact hS limit16 v mark M K hK before inside d after s hs
  rw [← hT] at Te
  set r := ((tile16 S v mark a b (i + j + 1 + ((M + K) * S + S - 1 + d))).c i j).h s with hr
  unfold print16 outputFull at sure
  have big := finishS_big sure
  simp only [ite_true] at big
  have lt2 : natOps.lt limit16 T < 2 := by show (if _ then 1 else 0) < 2; split_ifs <;> norm_num
  obtain ⟨r0, l0⟩ := (or1_eq_zero lt2).mp big
  have Tl : T ≤ limit16 := by
    by_contra q
    have : natOps.lt limit16 T = 1 := by show (if limit16 < T then 1 else 0) = 1; rw [ite_eq_left (by omega)]
    omega
  have Tn : T = ((List.range K).filter fun m => v ((M + m) * S + s)).length := by omega
  set l : List (Option (Fin 8 → Pair ℕ)) := (List.range K).map fun m =>
    if v ((M + m) * S + s) then some (fun n => (a i ((M + m) * S + s) n, b j ((M + m) * S + s) n)) else none with hl
  have fl : l.filterMap id = ((List.range K).filter fun m => v ((M + m) * S + s)).map fun m n => (a i ((M + m) * S + s) n, b j ((M + m) * S + s) n) :=
    filter_some (fun m => v ((M + m) * S + s)) (fun m n => (a i ((M + m) * S + s) n, b j ((M + m) * S + s) n)) _
  have len : (l.filterMap id).length = T := by rw [fl, List.length_map, Tn]
  have key := matrix_stream_right hS (fun i t => gate (v t) (a i t)) (fun j t => gate (v t) (b j t)) mark M K hK before inside d after i j s hs l
    (by rw [hl, List.map_map]; refine List.map_congr_left fun m _ => ?_; exact (pairs_gate _ _ _).symm)
    (by rw [len]; unfold limit16 at Tl; omega)
    (by intro t ht n; rw [fl] at ht; obtain ⟨m, _, rfl⟩ := List.mem_map.mp ht; exact ⟨sa _ _ n, sb _ _ n⟩) (g := g) (ex := ex) (fr := fr)
  rw [len, fl, List.map_map] at key
  refine key ?_
  rw [← sure]
  unfold outputFull
  show finishS natOps _ _ _ _ _ _ _ _ _ _ _ r.2 = finishS natOps _ _ _ _ _ _ _ _ _ _ _ (or1 natOps r.2 (natOps.lt limit16 T))
  rw [r0, l0]
  rfl

end KC.Hw

#print axioms KC.Hw.line_late
#print axioms KC.Hw.count_exact
#print axioms KC.Hw.tile_right
