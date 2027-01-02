import One.CText
import One.G.Right32

/-!
# From the letters to the right answer, for fp32 inputs

The files that are written hold `pre ++ lettersT .u32 .u32 (theC32 toF32)` and `pre ++ lettersT .u32 .u16 (theC32 toB16)`. Whoever reads the letters
by the grammar of `CText` gets a function; it has a meaning for all inputs up to 2^20 products and returns the answer of `One.Ops.Answer`: the exact sum
of the products of fp32 numbers, rounded once to fp32 or to bf16, with -0 when every product is a zero of negative sign.
-/

set_option linter.all false

namespace One.C

/-- the fp32 plan in C, with words of 64 bits -/
def theC32 (F : W32.Fmt) : CFun := ofProg 64 (W32.wholeSum W32.onC F)

theorem theC32_fits_f32 : (W32.wholeSum W32.onC W32.toF32).fits 64 = true := by decide +kernel
theorem theC32_fits_b16 : (W32.wholeSum W32.onC W32.toB16).fits 64 = true := by decide +kernel

/-- **The letters of `answer32_f32.c` mean the right answer, rounded to fp32.** -/
theorem letters_right_f32 (x y : ℕ → BitVec 32) (K : ℕ) (hK : K ≤ 2 ^ 20) :
    ∃ f r, readBackT .u32 .u32 (lettersT .u32 .u32 (theC32 W32.toF32)) = some f ∧ f.answerW 64 32 32 x y K = some r ∧
      Ops.Answer Ops.f32 (fun k : Fin K => x k) (fun k : Fin K => y k) r :=
  ⟨theC32 W32.toF32, _, readBack_lettersT _ _ _, ofProg_rightW _ theC32_fits_f32 32 32 x y K (by omega), F32.wholeSum_f32 x y K hK⟩

/-- **The letters of `answer32_b16.c` mean the right answer, rounded to bf16.** -/
theorem letters_right_b16 (x y : ℕ → BitVec 32) (K : ℕ) (hK : K ≤ 2 ^ 20) :
    ∃ f r, readBackT .u32 .u16 (lettersT .u32 .u16 (theC32 W32.toB16)) = some f ∧ f.answerW 64 32 16 x y K = some r ∧
      Ops.Answer Ops.b16 (fun k : Fin K => x k) (fun k : Fin K => y k) r :=
  ⟨theC32 W32.toB16, _, readBack_lettersT _ _ _, ofProg_rightW _ theC32_fits_b16 32 16 x y K (by omega), F32.wholeSum_b16 x y K hK⟩

end One.C
