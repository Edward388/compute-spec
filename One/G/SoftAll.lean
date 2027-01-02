import One.CText
import One.G.SoftDiv
import One.G.SoftSum
import One.G.Moves
import One.G.Right32
import One.G.SoftDefG

/-!
# softmax_row, the whole of it

`SoftDef s n w`: w (bf16) is the softmax of the row s (fp32, n entries) as `softmax_row` in sameops.h gives it:
* a NaN anywhere: every weight is NaN (0x7fc0);
* m = s j, j the first place of the largest (argmax order, `Moves.rank`); m = +∞: every weight NaN; m = -∞: every weight 0;
* otherwise d_i = s_i·1 + m·(-1) rounded once to fp32, e_i = exp d_i rounded once to fp32, t = the exact sum of the e_i rounded
  once to fp64, w_i = e_i / t rounded once to fp64, then once to bf16.

`soft_compose`: the five pieces (argmax, the whole sum, exp, (a), (b)) meet `SoftDefG Ex` whenever each e_i meets `Ex` and no
weight is 0xffff (the glue stops there). With `Ex = ExpDef` this is `SoftDef`; exp32.c gives `ExpDef` whenever its answer is not
the flag 0x7fc00001 (`One.C.letters_exp_right`, if the exp program computes `alg`: tested, not proved).
`soft_progs`: the same for the programs themselves.
`letters_sum`, `letters_w`: the printed letters of soft_thi.c, soft_tlo.c and soft_w.c mean `SumT` and `DivDef`.
-/

set_option linter.all false
set_option exponentiation.threshold 3000

namespace One.G.SM
open One One.F32 Finset

/-! ## the order of argmax -/

theorem size_lt (a : BitVec 32) (h : F32.expo a ≠ 255) : F32.size a < 2 ^ 277 := by
  have e8 : F32.expo a < 256 := Nat.mod_lt _ (by norm_num)
  have f23 : F32.frac a < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
  unfold F32.size; split
  · omega
  · calc (2 ^ 23 + F32.frac a) * 2 ^ (F32.expo a - 1) < 2 ^ 24 * 2 ^ (F32.expo a - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ ≤ 2 ^ 24 * 2 ^ 253 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = 2 ^ 277 := by norm_num

theorem rank_le (a : BitVec 32) (h : ¬ F32.isNaN a) : Moves.rank a ≤ 2 ^ 277 := by
  unfold Moves.rank; rw [if_neg h]
  split
  · split <;> norm_num
  · have h255 : F32.expo a ≠ 255 := fun e => by
      unfold F32.isNaN at h; unfold F32.isInf at *; rename_i hi; exact hi ⟨e, by by_contra c; exact h ⟨e, c⟩⟩
    have := size_lt a h255
    unfold F32.units; split
    · have : (0:ℤ) ≤ F32.size a := by positivity
      linarith
    · exact_mod_cast this.le

theorem rank_nan (a : BitVec 32) (h : F32.isNaN a) : Moves.rank a = 2 ^ 300 := by unfold Moves.rank; rw [if_pos h]

/-! ## the pieces put together -/

theorem top_t : (0xffffffffffffffff#64).toNat / 2 ^ 52 = 4095 := by decide

theorem soft_compose (s : ℕ → BitVec 32) (n : ℕ) (hn : 0 < n) (j : ℕ) (hj : Moves.ArgmaxDef s n j)
    (Ex : BitVec 32 → BitVec 32 → Prop) (d e : ℕ → BitVec 32) (hd : ∀ i < n, Ops.Answer Ops.f32 (fun k : Fin 2 => pairS (s i) (s j) k) (fun k : Fin 2 => PM k) (d i))
    (he : ∀ i < n, Ex (d i) (e i)) (t : BitVec 64) (ht : SumT e n t)
    (w : ℕ → BitVec 16) (hw : ∀ i < n, DivDef (e i) t (s j) (w i)) (hw' : ∀ i < n, w i ≠ 0xffff#16) :
    SoftDefG Ex s n w := by
  unfold SoftDefG
  split
  · -- a NaN: it is the largest
    rename_i hN
    obtain ⟨k, hk, hkN⟩ := hN
    have hjN : F32.isNaN (s j) := by
      by_contra c
      have a1 := hj.2.1 k hk
      rw [rank_nan _ hkN] at a1
      have a2 := rank_le _ c
      have : (2:ℤ) ^ 277 < 2 ^ 300 := by norm_num
      linarith
    intro i hi
    have := hw i hi; unfold DivDef at this; rwa [if_pos (Or.inl hjN)] at this
  · rename_i hN
    push_neg at hN
    refine ⟨j, hj, ?_⟩
    have hjN : ¬ F32.isNaN (s j) := hN j hj.1
    split
    · rename_i hI
      intro i hi
      have := hw i hi; unfold DivDef at this
      by_cases hneg : F32.neg (s j) = false
      · rw [if_pos (Or.inr ⟨hI, hneg⟩)] at this; rw [this, if_neg (by simp [hneg])]
      · rw [if_neg (by rintro (c | ⟨-, c⟩) <;> [exact hjN c; exact hneg c]), if_pos hI] at this
        rw [this, if_pos (by simpa using hneg)]
    · rename_i hI
      have hW : ∀ i < n, (e i).toNat ≤ 0x3f800000 ∧ 1023 ≤ t.toNat / 2 ^ 52 ∧ t.toNat / 2 ^ 52 ≤ 1063 ∧ DivW (e i) t (w i) := by
        intro i hi
        have := hw i hi; unfold DivDef at this
        rw [if_neg (by rintro (c | ⟨c, -⟩) <;> [exact hjN c; exact hI c]), if_neg hI] at this
        by_cases c : (e i).toNat ≤ 0x3f800000 ∧ 1023 ≤ t.toNat / 2 ^ 52 ∧ t.toNat / 2 ^ 52 ≤ 1063
        · rw [if_pos c] at this; exact ⟨c.1, c.2.1, c.2.2, this⟩
        · rw [if_neg c] at this; exact absurd this (hw' i hi)
      refine ⟨d, e, t, hd, he, ?_, fun i hi => (hW i hi).2.2.2⟩
      unfold SumT at ht
      split at ht
      · exfalso
        have := (hW 0 hn).2.2.1
        rw [ht, top_t] at this; omega
      · exact ht

/-! ## the programs -/

theorem pair0 (a b : BitVec 32) : pairS a b 0 = a := rfl
theorem pair1 (a b : BitVec 32) : pairS a b 1 = b := rfl

/-- **The programs of the pieces, run as the glue runs them, give `SoftDefG Ex`** when the exp answers meet `Ex`
(for exp32.c: `One.C.letters_exp_right`, if the exp program computes `alg`) and no weight is 0xffff. -/
theorem soft_progs (Ex : BitVec 32 → BitVec 32 → Prop) (s : ℕ → BitVec 32) (n : ℕ) (hn : 0 < n) (hn2 : n ≤ 2 ^ 20)
    (y0 : ℕ → BitVec 32) (e : ℕ → BitVec 32) :
    let j := (Moves.argmaxP.answerW 64 32 s y0 n).toNat
    let d := fun i => (W32.wholeSum W32.onC W32.toF32).answerW 64 32 (pairS (s i) (s j)) PM 2
    let thi := progHi.answerW 64 32 e e n
    let tlo := progLo.answerW 64 32 e e n
    let w := fun i => progW.answerW 64 16 (pairS (e i) tlo) (pairS thi (s j)) 2
    (∀ i < n, Ex (d i) (e i)) → (∀ i < n, w i ≠ 0xffff#16) → SoftDefG Ex s n w := by
  intro j d thi tlo w hE hW
  have hj := Moves.argmax_right s y0 n hn (by omega)
  exact soft_compose s n hn j hj Ex d e (fun i _ => F32.wholeSum_f32 _ _ 2 (by norm_num)) hE (thi ++ tlo) (sum_right e e n hn2) w
    (fun i _ => div_right (pairS (e i) tlo) (pairS thi (s j))) hW

end One.G.SM

namespace One.C
open One.G.SM

theorem hi_fits : progHi.fits 64 = true := by decide +kernel
theorem lo_fits : progLo.fits 64 = true := by decide +kernel
theorem w_fits : progW.fits 64 = true := by decide +kernel

/-- **The letters of soft_thi.c and soft_tlo.c mean `SumT`**: t = the high word ++ the low word. -/
theorem letters_sum (x y : ℕ → BitVec 32) (K : ℕ) (hK : K ≤ 2 ^ 20) :
    ∃ fh fl rh rl, readBackT .u32 .u32 (lettersT .u32 .u32 (ofProg 64 progHi)) = some fh ∧
      readBackT .u32 .u32 (lettersT .u32 .u32 (ofProg 64 progLo)) = some fl ∧
      fh.answerW 64 32 32 x y K = some rh ∧ fl.answerW 64 32 32 x y K = some rl ∧ F32.SumT x K (rh ++ rl) :=
  ⟨_, _, _, _, readBack_lettersT _ _ _, readBack_lettersT _ _ _, ofProg_rightW _ hi_fits 32 32 x y K (by omega),
    ofProg_rightW _ lo_fits 32 32 x y K (by omega), sum_right x y K hK⟩

/-- **The letters of soft_w.c mean `DivDef`** (x = e, t_lo; y = t_hi, m). -/
theorem letters_w (x y : ℕ → BitVec 32) :
    ∃ f r, readBackT .u32 .u16 (lettersT .u32 .u16 (ofProg 64 progW)) = some f ∧ f.answerW 64 32 16 x y 2 = some r ∧
      F32.DivDef (x 0) (y 0 ++ x 1) (y 1) r :=
  ⟨_, _, readBack_lettersT _ _ _, ofProg_rightW _ w_fits 32 16 x y 2 (by norm_num), div_right x y⟩

end One.C
