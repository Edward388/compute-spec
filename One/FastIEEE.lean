import One.FastFile
import One.Model

/-! The theorem of the printed kernel, on the chip of the model: IEEE 754 fp64, to nearest, ties to even, subnormal numbers and signed zeros as in the
standard. The hypotheses are met, whichever operations the compiler has fused, so the theorem is not empty. -/

namespace One.FastText

/-- **The printed kernel on an IEEE chip.** No hypothesis on fp64 is left; only the sizes. -/
theorem fast_on_ieee (x y z : ℕ → BitVec 16) (R C K : ℕ) (hK : K ≤ 2 ^ 20) (hRC : R * C < 2 ^ 63) (hR : R * K < 2 ^ 64) (hC : C * K < 2 ^ 64)
    (hR' : R < 2 ^ 64) (hC' : C < 2 ^ 64) : type_of% (fast_letters_right Model.ieee x y z R C K hK hRC hR hC hR' hC') :=
  fast_letters_right Model.ieee x y z R C K hK hRC hR hC hR' hC'

end One.FastText

#print axioms One.FastText.fast_on_ieee
