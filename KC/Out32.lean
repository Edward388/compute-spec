import KC.Full

/-!
# The same unit with an fp32 output

The output circuit has the number of result bits as a parameter. With 24 instead of 8 it rounds the register to fp32. Everything before the output stays as it is:
bf16 inputs, 8 products per step, scale only up. The register holds `w` bits and the result takes 24 of them, so "not sure" comes more often than with bf16.
Used for the scores of an attention, which are not rounded to bf16 before the softmax.
-/

namespace KC.Hw

/-- fp32 out of windows 30 to 40: 24 significant bits, 8 exponent bits. -/
theorem fp32_out {w : ℕ} (h1 : 30 ≤ w) (h2 : w ≤ 40) : SizesOut (w + 1) 6 5 24 8 10 3971 1023 (-125) := by
  constructor <;> omega

/-- Printed answer in fp32: sign, exponent field, fraction (23 bits), "not sure". -/
def answer32 (w : ℕ) (l : List (Fin 8 → Pair ℕ)) : List ℕ :=
  let r := sum16unit w l
  outputFull natOps w 10 21 24 8 6 5 3971 fun n => if n = "rp" then r.2 else regIn r.1 (fun _ => l.length * 10) n

/-- **For any bf16 inputs whatever, up to `2^20` products: if the unit with the fp32 output does not say "not sure", its answer is the exact sum of the products, rounded once to fp32**
(half to even, subnormal results included, infinity exactly if the rounded sum is too large). Windows 30 to 40. -/
theorem sure_is_right32 {w : ℕ} (h1 : 30 ≤ w) (h2 : w ≤ 40) (l : List (Fin 8 → Pair ℕ)) (hl : l.length * 8 ≤ 2 ^ 20)
    (h : ∀ t ∈ l, ∀ i, Stored16 (t i).1 ∧ Stored16 (t i).2) {s ex f : ℕ} (sure : answer32 w l = [s, ex, f, 0]) :
    CorrectS 24 8 127 (l.map fun t => ∑ i, bf16 (t i).1 * bf16 (t i).2).sum s ex f := by
  unfold answer32 outputFull at sure
  have rp0 : (sum16unit w l).2 = 0 := by simpa using finishS_big sure
  have fin : ∀ t ∈ l, ∀ i, Finite16 (t i).1 ∧ Finite16 (t i).2 := fun t ht i => by
    have := ((runFull_snd 8 8 w 4 10 3 2 l (⟨0, 0, 126, 0⟩, 0)).mp rp0).2 t ht i
    obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := h t ht i
    obtain ⟨c1, c2⟩ : (t i).1.2.1 ≠ 255 ∧ (t i).2.2.1 ≠ 255 := by simpa using this
    exact ⟨⟨a1, by omega, a3⟩, ⟨b1, by omega, b3⟩⟩
  have r : outputS natOps w 10 21 24 8 6 5 3971 (regIn (runUp w 4 10 3 2 (l.map fun t i => term16 w (t i)) ⟨0, 0, 126, 0⟩) fun _ => l.length * 10) = [s, ex, f, 0] := by
    have e : (sum16unit w l).1 = runUp w 4 10 3 2 (l.map fun t i => term16 w (t i)) ⟨0, 0, 126, 0⟩ := runFull_fst 8 8 w 4 10 3 2 l _
    rw [← sure]
    simp only [rp0]
    rw [← e]
    unfold outputS errUp
    simp [regIn, natOps]
  have w32 : w < 2 ^ 32 := by omega
  have big : l.length * 10 < 2 ^ w := lt_of_lt_of_le (by omega : l.length * 10 < 2 ^ 30) (Nat.pow_le_pow_right (by norm_num) h1)
  have := outputS_up (bf16_sizesUp (by omega) h2) (fp32_out h1 h2 |>.mono (by norm_num)) (-268 - ((w : ℤ) - 16)) (R0 := 126) (by norm_num) (l.map fun t i => term16 w (t i)) (by simpa using hl) (by
    intro t ht i
    obtain ⟨t', q, rfl⟩ := List.mem_map.1 ht
    exact (term16_val (by omega) w32 (fin t' q i)).2) (by simpa using big) (s := s) (ex := ex) (f := f) (kb := 21) (by simpa using r)
  rw [sum16 (by omega) w32 l fin] at this
  convert this using 1; ring

end KC.Hw

#print axioms KC.Hw.fp32_out
#print axioms KC.Hw.sure_is_right32
