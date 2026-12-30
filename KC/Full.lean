import KC.Subnormal

/-!
# Any bf16 inputs at all

The scale-only-up unit reads the stored fields of its operands. One more register bit remembers that an infinity or a NaN (largest exponent field) came in;
it never goes out again, and it makes the output circuit say "not sure". So no condition on the inputs is left, only the number of products.
-/
namespace KC.Hw

section
variable {β : Type} (o : Ops β)
/-- A pair of operands as stored: sign, exponent field, fraction, twice. -/
abbrev Pair (β : Type) := (β × β × β) × (β × β × β)

/-- The largest exponent field: infinity or NaN. -/
def notFinite (x : ℕ) (u : β × β × β) : β := o.eq u.2.1 (o.lit x (2 ^ x - 1))

/-- What the unit adds for one pair. -/
def termOf (p x w : ℕ) (u : Pair β) : Num β :=
  place o w (2 * p) (prod o p x (operand o p x u.1.1 u.1.2.1 u.1.2.2) (operand o p x u.2.1 u.2.2.1 u.2.2.2))

/-- One step of the whole unit: the accumulator, and the bit for infinity and NaN. -/
def fullStep (p x w c ew eb J : ℕ) {n : ℕ} (a : Acc β × β) (t : Fin n → Pair β) : Acc β × β :=
  (upStep o w c ew eb J a.1 fun i => termOf o p x w (t i),
   or1 o a.2 (orAll o fun i => or1 o (notFinite o x (t i).1) (notFinite o x (t i).2)))

/-- The output circuit with subnormal results; `rp` is the bit for infinity and NaN. -/
def outputFull (w ew kb q x cb J off : ℕ) (i : String → β) : List β :=
  finishS o (w + 1) cb J q x ew off (i "rs") (o.shr (w + 1) (i "rm") (o.lit 32 0)) (i "re") (errUp o (w + 1) kb (i "K") (i "rf")).1 (i "rp")
end

/-- Decided only if nothing said that the error is unknown. -/
theorem finishS_big {W cb J q x ew off s m e err big s' ex f : ℕ} (h : finishS natOps W cb J q x ew off s m e err big = [s', ex, f, 0]) : big = 0 := by
  unfold finishS at h
  simp only [List.cons.injEq, and_true] at h
  have h4 := h.2.2.2
  by_contra c
  have b0 : ∀ u : ℕ, natOps.mux 1 u (natOps.eq big (natOps.lit 1 0)) (natOps.lit 1 0) = 0 := fun u => by
    by_cases d : u = 0 <;> simp [natOps, c, d]
  have k4 : ∀ u v : ℕ, u ≠ 0 → or1 natOps u v = 1 := fun u v g => by simp [or1, natOps, g]
  rw [b0, k4 big _ c, k4 1 _ (by norm_num), k4 1 _ (by norm_num)] at h4
  simp [natOps] at h4

def runFull (p x w c ew eb J : ℕ) {n : ℕ} (l : List (Fin n → Pair ℕ)) (a : Acc ℕ × ℕ) : Acc ℕ × ℕ := l.foldl (fullStep natOps p x w c ew eb J) a

theorem runFull_fst (p x w c ew eb J : ℕ) {n : ℕ} (l : List (Fin n → Pair ℕ)) : ∀ a : Acc ℕ × ℕ,
    (runFull p x w c ew eb J l a).1 = runUp w c ew eb J (l.map fun t i => termOf natOps p x w (t i)) a.1 := by
  induction l with
  | nil => intro a; rfl
  | cons t l ih => intro a; exact ih (fullStep natOps p x w c ew eb J a t)

theorem or1_eq_zero {a b : ℕ} (hb : b < 2) : or1 natOps a b = 0 ↔ a = 0 ∧ b = 0 := by
  by_cases h : a = 0
  · simp [or1, natOps, h]; omega
  · simp [or1, natOps, h]

theorem orAll_lt {n : ℕ} (f : Fin n → ℕ) : orAll natOps f < 2 := by
  unfold orAll fold
  cases List.finRange n with
  | nil => simp [natOps]
  | cons _ _ => exact Nat.mod_lt _ (by norm_num)

/-- **The bit stays 0 exactly if no infinity and no NaN came in.** -/
theorem runFull_snd (p x w c ew eb J : ℕ) {n : ℕ} (l : List (Fin n → Pair ℕ)) : ∀ a : Acc ℕ × ℕ,
    (runFull p x w c ew eb J l a).2 = 0 ↔ a.2 = 0 ∧ ∀ t ∈ l, ∀ i, (t i).1.2.1 ≠ 2 ^ x - 1 ∧ (t i).2.2.1 ≠ 2 ^ x - 1 := by
  have xx : (2 ^ x - 1) % 2 ^ x = 2 ^ x - 1 := Nat.mod_eq_of_lt (Nat.sub_lt (by positivity) one_pos)
  have nf : ∀ u : ℕ × ℕ × ℕ, notFinite natOps x u = if u.2.1 = 2 ^ x - 1 then 1 else 0 := fun u => by
    show (if u.2.1 = (2 ^ x - 1) % 2 ^ x then 1 else 0) = _
    rw [xx]
  have nl : ∀ u : ℕ × ℕ × ℕ, notFinite natOps x u < 2 := fun u => by rw [nf]; split_ifs <;> omega
  have nz : ∀ u : ℕ × ℕ × ℕ, notFinite natOps x u = 0 ↔ u.2.1 ≠ 2 ^ x - 1 := fun u => by rw [nf]; split_ifs with h <;> simp [h]
  induction l with
  | nil => intro a; simp [runFull]
  | cons t l ih =>
    intro a
    have e : (runFull p x w c ew eb J (t :: l) a).2 = (runFull p x w c ew eb J l (fullStep natOps p x w c ew eb J a t)).2 := rfl
    have s : (fullStep natOps p x w c ew eb J a t).2 = 0 ↔ a.2 = 0 ∧ ∀ i, (t i).1.2.1 ≠ 2 ^ x - 1 ∧ (t i).2.2.1 ≠ 2 ^ x - 1 := by
      show or1 natOps a.2 (orAll natOps fun i => or1 natOps (notFinite natOps x (t i).1) (notFinite natOps x (t i).2)) = 0 ↔ _
      rw [or1_eq_zero (orAll_lt _)]
      refine and_congr_right fun _ => ?_
      have := (orAll_ne fun i => or1 natOps (notFinite natOps x (t i).1) (notFinite natOps x (t i).2)).not
      simp only [not_not, not_exists] at this
      rw [this]
      exact forall_congr' fun i => by rw [or1_eq_zero (nl _), nz, nz]
    rw [e, ih, s]
    simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

/-- Fields of any bf16 number whatever: 1 bit, 8 bits, 7 bits. -/
def Stored16 (u : ℕ × ℕ × ℕ) : Prop := u.1 < 2 ∧ u.2.1 < 256 ∧ u.2.2 < 128

/-- The unit of the tables: bf16, 8 products per step, window `w`, 10 exponent bits. It starts with exponent 126. -/
def sum16unit (w : ℕ) (l : List (Fin 8 → Pair ℕ)) : Acc ℕ × ℕ := runFull 8 8 w 4 10 3 2 l (⟨0, 0, 126, 0⟩, 0)
/-- Its printed answer: sign, exponent field, fraction, "not sure". -/
def answer16 (w : ℕ) (l : List (Fin 8 → Pair ℕ)) : List ℕ :=
  let r := sum16unit w l
  outputFull natOps w 10 21 8 8 6 5 3971 fun n => if n = "rp" then r.2 else regIn r.1 (fun _ => l.length * 10) n

/-- **For any bf16 inputs whatever, up to `2^20` products: if the unit does not say "not sure", its answer is the exact sum of the products, rounded once to bf16**
(half to even, subnormal results included, infinity exactly if the rounded sum is too large). Then, in particular, no input was infinite or NaN. Windows 30 to 40. -/
theorem sure_is_right {w : ℕ} (h1 : 30 ≤ w) (h2 : w ≤ 40) (l : List (Fin 8 → Pair ℕ)) (hl : l.length * 8 ≤ 2 ^ 20)
    (h : ∀ t ∈ l, ∀ i, Stored16 (t i).1 ∧ Stored16 (t i).2) {s ex f : ℕ} (sure : answer16 w l = [s, ex, f, 0]) :
    CorrectS 8 8 127 (l.map fun t => ∑ i, bf16 (t i).1 * bf16 (t i).2).sum s ex f ∧ ∀ t ∈ l, ∀ i, (t i).1.2.1 ≠ 255 ∧ (t i).2.2.1 ≠ 255 := by
  unfold answer16 outputFull at sure
  have rp0 : (sum16unit w l).2 = 0 := by simpa using finishS_big sure
  have fin : ∀ t ∈ l, ∀ i, (t i).1.2.1 ≠ 255 ∧ (t i).2.2.1 ≠ 255 := by
    have := (runFull_snd 8 8 w 4 10 3 2 l (⟨0, 0, 126, 0⟩, 0)).mp rp0
    simpa using this.2
  refine ⟨?_, fin⟩
  refine bf16_answerS (R0 := 126) h1 h2 (by norm_num) l hl (fun t ht i => ?_) (s := s) (ex := ex) (f := f) ?_
  · obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := h t ht i
    obtain ⟨c1, c2⟩ := fin t ht i
    exact ⟨⟨a1, by omega, a3⟩, ⟨b1, by omega, b3⟩⟩
  · have e : (sum16unit w l).1 = runUp w 4 10 3 2 (l.map fun t i => term16 w (t i)) ⟨0, 0, 126, 0⟩ := runFull_fst 8 8 w 4 10 3 2 l _
    rw [← sure]
    simp only [rp0]
    rw [← e]
    unfold outputS errUp
    simp [regIn, natOps]

end KC.Hw

#print axioms KC.Hw.runFull_snd
#print axioms KC.Hw.sure_is_right
