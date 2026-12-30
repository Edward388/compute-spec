import KC.Full

/-!
# The input check

The scale-only-up unit for normal numbers and zero. A subnormal number, an infinity or a NaN among the inputs is not computed with:
it switches on one register bit that never goes out again, and the output circuit then says "not sure".
So "sure" still means right for any bf16 input. `KC/Full.lean` is the unit that also computes with subnormal numbers.
-/
namespace KC.Hw

section
variable {β : Type} (o : Ops β)
/-- The stored fields as an operand, right for normal numbers and zero: the hidden bit is on if the exponent field is not 0. -/
def operandN (p x : ℕ) (s ef fr : β) : Num β :=
  ⟨s, o.mux p (o.eq ef (o.lit x 0)) fr (o.add p fr (o.lit p (2 ^ (p - 1)))), ef⟩

/-- 1 for infinity, NaN and subnormal numbers, 0 for normal numbers and zero. -/
def refused (p x : ℕ) (u : β × β × β) : β :=
  or1 o (notFinite o x u) (o.mux 1 (o.eq u.2.1 (o.lit x 0)) (o.eq (o.eq u.2.2 (o.lit (p - 1) 0)) (o.lit 1 0)) (o.lit 1 0))

def termOfN (p x w : ℕ) (u : Pair β) : Num β :=
  place o w (2 * p) (prod o p x (operandN o p x u.1.1 u.1.2.1 u.1.2.2) (operandN o p x u.2.1 u.2.2.1 u.2.2.2))

/-- One step of the unit with the input check. -/
def checkStep (p x w c ew eb J : ℕ) {n : ℕ} (a : Acc β × β) (t : Fin n → Pair β) : Acc β × β :=
  (upStep o w c ew eb J a.1 fun i => termOfN o p x w (t i),
   or1 o a.2 (orAll o fun i => or1 o (refused o p x (t i).1) (refused o p x (t i).2)))
end

/-- Neither subnormal nor infinite nor NaN: a normal number or zero. -/
def Plain (x : ℕ) (u : ℕ × ℕ × ℕ) : Prop := u.2.1 ≠ 2 ^ x - 1 ∧ (u.2.1 = 0 → u.2.2 = 0)

theorem refused_lt (p x : ℕ) (u : ℕ × ℕ × ℕ) : refused natOps p x u < 2 := by
  unfold refused or1; exact Nat.mod_lt _ (by norm_num)

theorem refused_eq_zero (p x : ℕ) (u : ℕ × ℕ × ℕ) : refused natOps p x u = 0 ↔ Plain x u := by
  have xx : (2 ^ x - 1) % 2 ^ x = 2 ^ x - 1 := Nat.mod_eq_of_lt (Nat.sub_lt (by positivity) one_pos)
  have nf : notFinite natOps x u = 0 ↔ u.2.1 ≠ 2 ^ x - 1 := by
    show (if u.2.1 = (2 ^ x - 1) % 2 ^ x then 1 else 0) = 0 ↔ _
    rw [xx]; split_ifs with h <;> simp [h]
  unfold refused Plain
  rw [or1_eq_zero (show natOps.mux 1 _ _ _ < 2 from Nat.mod_lt _ (by norm_num)), nf]
  refine and_congr_right fun _ => ?_
  by_cases a : u.2.1 = 0 <;> by_cases b : u.2.2 = 0 <;> simp [natOps, a, b]

def runCheck (p x w c ew eb J : ℕ) {n : ℕ} (l : List (Fin n → Pair ℕ)) (a : Acc ℕ × ℕ) : Acc ℕ × ℕ := l.foldl (checkStep natOps p x w c ew eb J) a

theorem runCheck_fst (p x w c ew eb J : ℕ) {n : ℕ} (l : List (Fin n → Pair ℕ)) : ∀ a : Acc ℕ × ℕ,
    (runCheck p x w c ew eb J l a).1 = runUp w c ew eb J (l.map fun t i => termOfN natOps p x w (t i)) a.1 := by
  induction l with
  | nil => intro a; rfl
  | cons t l ih => intro a; exact ih (checkStep natOps p x w c ew eb J a t)

/-- **The bit stays 0 exactly if every input was a normal number or zero.** -/
theorem runCheck_snd (p x w c ew eb J : ℕ) {n : ℕ} (l : List (Fin n → Pair ℕ)) : ∀ a : Acc ℕ × ℕ,
    (runCheck p x w c ew eb J l a).2 = 0 ↔ a.2 = 0 ∧ ∀ t ∈ l, ∀ i, Plain x (t i).1 ∧ Plain x (t i).2 := by
  induction l with
  | nil => intro a; simp [runCheck]
  | cons t l ih =>
    intro a
    have e : (runCheck p x w c ew eb J (t :: l) a).2 = (runCheck p x w c ew eb J l (checkStep natOps p x w c ew eb J a t)).2 := rfl
    have s : (checkStep natOps p x w c ew eb J a t).2 = 0 ↔ a.2 = 0 ∧ ∀ i, Plain x (t i).1 ∧ Plain x (t i).2 := by
      show or1 natOps a.2 (orAll natOps fun i => or1 natOps (refused natOps p x (t i).1) (refused natOps p x (t i).2)) = 0 ↔ _
      rw [or1_eq_zero (orAll_lt _)]
      refine and_congr_right fun _ => ?_
      have := (orAll_ne fun i => or1 natOps (refused natOps p x (t i).1) (refused natOps p x (t i).2)).not
      simp only [not_not, not_exists] at this
      rw [this]
      exact forall_congr' fun i => by rw [or1_eq_zero (refused_lt _ _ _), refused_eq_zero, refused_eq_zero]
    rw [e, ih, s]
    simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

/-- For normal numbers and zero this operand has the value of the stored number. -/
theorem operandN_val {u : ℕ × ℕ × ℕ} (h : Stored16 u) (g : Plain 8 u) :
    val (-134) (operandN natOps 8 8 u.1 u.2.1 u.2.2) = bf16 u ∧ (operandN natOps 8 8 u.1 u.2.1 u.2.2).m < 2 ^ 8 ∧ (operandN natOps 8 8 u.1 u.2.1 u.2.2).e = u.2.1 := by
  obtain ⟨a1, a2, a3⟩ := h
  obtain ⟨v, m, -⟩ := operand_val (p := 8) (x := 8) (s := u.1) (by norm_num) (by norm_num) (by omega : u.2.2 < 2 ^ (8 - 1)) (by omega : u.2.1 < 2 ^ 8) (-134)
  refine ⟨?_, ?_, rfl⟩
  · unfold bf16; rw [← v]
    by_cases z : u.2.1 = 0
    · have f0 := g.2 z
      simp [operandN, operand, val, natOps, z, f0]
    · have : operandN natOps 8 8 u.1 u.2.1 u.2.2 = operand natOps 8 8 u.1 u.2.1 u.2.2 := by
        have k : u.2.1 % 256 = u.2.1 := Nat.mod_eq_of_lt a2
        simp [operandN, operand, natOps, z, k]
      rw [this]
  · exact Nat.mod_lt _ (by norm_num)

theorem termN_val {w : ℕ} (h1 : 16 ≤ w) (h2 : w < 2 ^ 32) {u : Pair ℕ} (h : Stored16 u.1 ∧ Stored16 u.2) (g : Plain 8 u.1 ∧ Plain 8 u.2) :
    val (-268 - ((w : ℤ) - 16)) (termOfN natOps 8 8 w u) = bf16 u.1 * bf16 u.2 ∧ (termOfN natOps 8 8 w u).m < 2 ^ w ∧ (termOfN natOps 8 8 w u).e ≤ 508 := by
  obtain ⟨v1, m1, e1⟩ := operandN_val h.1 g.1
  obtain ⟨v2, m2, e2⟩ := operandN_val h.2 g.2
  have a : u.1.2.1 ≤ 254 := by have := h.1.2.1; have := g.1.1; norm_num at this; omega
  have b : u.2.2.1 ≤ 254 := by have := h.2.2.1; have := g.2.1; norm_num at this; omega
  obtain ⟨p1, p2, p3⟩ := prod_val (p := 8) (x := 8) (u := operandN natOps 8 8 u.1.1 u.1.2.1 u.1.2.2) (v := operandN natOps 8 8 u.2.1 u.2.2.1 u.2.2.2) m1 m2
    (by rw [e1]; omega) (by rw [e2]; omega) h.1.1 h.2.1 (-134)
  have pl := place_val (w := w) (mw := 16) h1 h2 (x := prod natOps 8 8 (operandN natOps 8 8 u.1.1 u.1.2.1 u.1.2.2) (operandN natOps 8 8 u.2.1 u.2.2.1 u.2.2.2)) p2 (-268)
  have ee : (termOfN natOps 8 8 w u).e = (u.1.2.1 + u.2.2.1) % 2 ^ 9 := rfl
  refine ⟨?_, pl.2, by rw [ee]; exact (Nat.mod_le _ _).trans (by omega)⟩
  have q : val (-268 - ((w : ℤ) - 16)) (termOfN natOps 8 8 w u) = val (-268) (prod natOps 8 8 (operandN natOps 8 8 u.1.1 u.1.2.1 u.1.2.2) (operandN natOps 8 8 u.2.1 u.2.2.1 u.2.2.2)) := by
    have := pl.1; push_cast at this; exact this
  rw [q, show (-268 : ℤ) = 2 * (-134) by norm_num, p1, v1, v2]

/-- The unit of the tables with the input check: bf16, 8 products per step, window `w`, 10 exponent bits. It starts with exponent 126. -/
def sum16check (w : ℕ) (l : List (Fin 8 → Pair ℕ)) : Acc ℕ × ℕ := runCheck 8 8 w 4 10 3 2 l (⟨0, 0, 126, 0⟩, 0)
/-- Its printed answer: sign, exponent field, fraction, "not sure". -/
def answerCheck16 (w : ℕ) (l : List (Fin 8 → Pair ℕ)) : List ℕ :=
  let r := sum16check w l
  outputFull natOps w 10 21 8 8 6 5 3971 fun n => if n = "rp" then r.2 else regIn r.1 (fun _ => l.length * 10) n

/-- **For any bf16 inputs whatever, up to `2^20` products: if the unit with the input check does not say "not sure", its answer is the exact sum of the products, rounded once to bf16**
(half to even, subnormal results included, infinity exactly if the rounded sum is too large). Then, in particular, every input was a normal number or zero. Windows 30 to 40. -/
theorem sure_is_right_check {w : ℕ} (h1 : 30 ≤ w) (h2 : w ≤ 40) (l : List (Fin 8 → Pair ℕ)) (hl : l.length * 8 ≤ 2 ^ 20)
    (h : ∀ t ∈ l, ∀ i, Stored16 (t i).1 ∧ Stored16 (t i).2) {s ex f : ℕ} (sure : answerCheck16 w l = [s, ex, f, 0]) :
    CorrectS 8 8 127 (l.map fun t => ∑ i, bf16 (t i).1 * bf16 (t i).2).sum s ex f ∧ ∀ t ∈ l, ∀ i, Plain 8 (t i).1 ∧ Plain 8 (t i).2 := by
  unfold answerCheck16 outputFull at sure
  have rp0 : (sum16check w l).2 = 0 := by simpa using finishS_big sure
  have fin : ∀ t ∈ l, ∀ i, Plain 8 (t i).1 ∧ Plain 8 (t i).2 := ((runCheck_snd 8 8 w 4 10 3 2 l (⟨0, 0, 126, 0⟩, 0)).mp rp0).2
  refine ⟨?_, fin⟩
  have w32 : w < 2 ^ 32 := by omega
  have big : l.length * 10 < 2 ^ w := lt_of_lt_of_le (by omega : l.length * 10 < 2 ^ 30) (Nat.pow_le_pow_right (by norm_num) h1)
  have r : outputS natOps w 10 21 8 8 6 5 3971 (regIn (runUp w 4 10 3 2 (l.map fun t i => termOfN natOps 8 8 w (t i)) ⟨0, 0, 126, 0⟩) fun _ => l.length * 10) = [s, ex, f, 0] := by
    have e : (sum16check w l).1 = runUp w 4 10 3 2 (l.map fun t i => termOfN natOps 8 8 w (t i)) ⟨0, 0, 126, 0⟩ := runCheck_fst 8 8 w 4 10 3 2 l _
    rw [← sure]
    simp only [rp0]
    rw [← e]
    unfold outputS errUp
    simp [regIn, natOps]
  have := outputS_up (R0 := 126) (bf16_sizesUp (by omega) h2) (bf16_out h1 h2 |>.mono (by norm_num)) (-268 - ((w : ℤ) - 16)) (by norm_num) (l.map fun t i => termOfN natOps 8 8 w (t i)) (by simpa using hl) (by
    intro t ht i
    obtain ⟨t', q, rfl⟩ := List.mem_map.1 ht
    exact (termN_val (by omega) w32 (h t' q i) (fin t' q i)).2) (by simpa using big) (s := s) (ex := ex) (f := f) (kb := 21) (by simpa using r)
  have sm : ((l.map fun t i => termOfN natOps 8 8 w (t i)).map fun t => ∑ i, val (-268 - ((w : ℤ) - 16)) (t i)).sum = (l.map fun t => ∑ i, bf16 (t i).1 * bf16 (t i).2).sum := by
    rw [List.map_map]; congr 1
    exact List.map_congr_left fun t ht => Finset.sum_congr rfl fun i _ => (termN_val (by omega) w32 (h t ht i) (fin t ht i)).1
  rw [sm] at this
  convert this using 1; ring

end KC.Hw

#print axioms KC.Hw.runCheck_snd
#print axioms KC.Hw.sure_is_right_check
