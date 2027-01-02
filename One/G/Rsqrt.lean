import One.G.Round32
import One.G.SqrtInt

/-!
# rsqrt: the definition, and why whole numbers reach it

`Rsqrt x r`: r is the fp32 number nearest to 1/√x (IEEE rSqrt: ±0 gives ±∞, +∞ gives +0, a negative number or NaN gives NaN).
`rsqrt_nearest`: the integer square root of 2^T / size, with one comparison of whole numbers, gives that number.
-/

set_option linter.all false
set_option maxRecDepth 20000

namespace One.F32

open Real

/-- the real value of a finite fp32 number -/
noncomputable def val (a : BitVec 32) : ℝ := (units a : ℝ) / 2 ^ 149

/-- `r` is the finite fp32 number nearest to the real `t` -/
structure NearestR (t : ℝ) (r : BitVec 32) : Prop where
  finite : Finite r
  nearest : ∀ s, Finite s → |val r - t| ≤ |val s - t|

/-- **The definition of rsqrt.** -/
structure Rsqrt (x r : BitVec 32) : Prop where
  pos : Finite x → neg x = false → 0 < size x → NearestR (1 / √(val x)) r ∧ neg r = false
  zero : Finite x → size x = 0 → r = if neg x then 0xff800000#32 else 0x7f800000#32
  inf : isInf x → neg x = false → r = 0#32
  nan : isNaN x ∨ (neg x = true ∧ 0 < size x ∧ ¬ isNaN x) → r = 0x7fc00000#32

/-- a number of units at least 2^23 * 2^d is a multiple of 2^d -/
theorem dvd_of_large (s : BitVec 32) (d : ℕ) (h : 2 ^ 23 * 2 ^ d ≤ size s) : 2 ^ d ∣ size s := by
  unfold size at *
  split at *
  · exfalso; have : frac s < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
    have : 2 ^ 23 ≤ 2 ^ 23 * 2 ^ d := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  · have hf : frac s < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
    have : d ≤ expo s - 1 := by
      by_contra hc; push_neg at hc
      have : (2 ^ 23 + frac s) * 2 ^ (expo s - 1) < 2 ^ 23 * 2 ^ d := by
        calc (2 ^ 23 + frac s) * 2 ^ (expo s - 1) < 2 ^ 24 * 2 ^ (expo s - 1) := by
              apply Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
          _ = 2 ^ 23 * 2 ^ (expo s - 1 + 1) := by rw [pow_succ]; ring
          _ ≤ 2 ^ 23 * 2 ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    rename_i he; rw [if_neg he]; exact Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 this) _

/-- **Nearest within one binade.** u = t 2^(149-d)... in units: if n is the integer nearest to u and 2^23 <= u,
then n 2^d units is nearer to u 2^d units than any finite fp32 number. -/
theorem nearest_of_int (u : ℝ) (n : ℤ) (d : ℕ) (hu : 2 ^ 23 ≤ u) (hn : ∀ j : ℤ, |(n : ℝ) - u| ≤ |(j : ℝ) - u|)
    (s : BitVec 32) : |(n : ℝ) * 2 ^ d - u * 2 ^ d| ≤ |(units s : ℝ) - u * 2 ^ d| := by
  have hD : (0 : ℝ) < 2 ^ d := by positivity
  have e1 : (n : ℝ) * 2 ^ d - u * 2 ^ d = ((n : ℝ) - u) * 2 ^ d := by ring
  rw [e1, abs_mul, abs_of_pos hD]
  by_cases hdv : (2 ^ d : ℤ) ∣ units s
  · obtain ⟨j, hj⟩ := hdv
    have : (units s : ℝ) - u * 2 ^ d = ((j : ℝ) - u) * 2 ^ d := by rw [hj]; push_cast; ring
    rw [this, abs_mul, abs_of_pos hD]
    exact mul_le_mul_of_nonneg_right (hn j) hD.le
  · -- small: |units s| < 2^23 2^d
    have hsm : (size s : ℝ) < 2 ^ 23 * 2 ^ d := by
      by_contra hc; push_neg at hc
      have hc' : 2 ^ 23 * 2 ^ d ≤ size s := by exact_mod_cast hc
      apply hdv
      have := dvd_of_large s d hc'
      unfold units; split
      · exact (Int.dvd_neg).2 (by exact_mod_cast this)
      · exact_mod_cast this
    have hab : |(units s : ℝ)| = size s := by
      unfold units; split <;> push_cast <;> simp [abs_of_nonneg]
    have h23 := hn (2 ^ 23)
    have a1 : |(((2 : ℤ) ^ 23 : ℤ) : ℝ) - u| = u - 2 ^ 23 := by push_cast; rw [abs_sub_comm, abs_of_nonneg (by linarith)]; norm_num
    rw [a1] at h23
    have a2 : (units s : ℝ) ≤ |(units s : ℝ)| := le_abs_self _
    rw [hab] at a2
    have a3 : |(units s : ℝ) - u * 2 ^ d| ≥ u * 2 ^ d - units s := by rw [abs_sub_comm]; exact le_abs_self _
    have a4 : (u - 2 ^ 23) * 2 ^ d ≤ u * 2 ^ d - units s := by nlinarith
    calc |(n : ℝ) - u| * 2 ^ d ≤ (u - 2 ^ 23) * 2 ^ d := mul_le_mul_of_nonneg_right h23 hD.le
      _ ≤ _ := a4.trans a3

/-- the integer nearest to u, from ⌊u⌋ and the side of ⌊u⌋ + 1/2 -/
theorem nearest_int_of {u : ℝ} {q : ℕ} (h0 : (q : ℝ) ≤ u) (h1 : u < q + 1) (up : ℕ)
    (hup : (up = 1 ∧ (q : ℝ) + 1 / 2 < u) ∨ (up = 0 ∧ u < (q : ℝ) + 1 / 2)) :
    ∀ j : ℤ, |(((q + up : ℕ) : ℤ) : ℝ) - u| ≤ |(j : ℝ) - u| := by
  intro j
  rcases le_or_gt j q with hj | hj
  · have : (j : ℝ) ≤ q := by exact_mod_cast hj
    rw [abs_sub_comm (j : ℝ), abs_of_nonneg (by linarith : (0:ℝ) ≤ u - j)]
    rcases hup with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
  · have : (q : ℝ) + 1 ≤ j := by exact_mod_cast hj
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ j - u)]
    rcases hup with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

/-- **rsqrt from whole numbers.** `S` the size of a positive finite x, `T` odd with S 2^46 ≤ 2^T < S 2^48:
q the integer square root of ⌊2^T / S⌋, one more if (2q+1)^2 S < 4 2^T. The fp32 number of q (+1) times 2^((447 - T)/2) units
is the nearest to 1/√x. -/
theorem rsqrt_nearest (x r : BitVec 32) (hx : neg x = false) (S T : ℕ) (hS : size x = S) (hS0 : 0 < S) (hT : T % 2 = 1) (hT4 : T ≤ 447)
    (lo : S * 2 ^ 46 ≤ 2 ^ T) (up : ℕ)
    (hup : up = if (2 * Nat.sqrt (2 ^ T / S) + 1) * (2 * Nat.sqrt (2 ^ T / S) + 1) * S < 4 * 2 ^ T then 1 else 0)
    (hr : Finite r) (hru : units r = ((Nat.sqrt (2 ^ T / S) + up) * 2 ^ ((447 - T) / 2) : ℕ)) :
    NearestR (1 / √(val x)) r := by
  set q := Nat.sqrt (2 ^ T / S) with hq
  set d := (447 - T) / 2 with hd
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS0
  obtain ⟨f0, f1⟩ := One.G.sqrt_div_floor (2 ^ T) S hS0
  push_cast at f0 f1
  set u := √((2 : ℝ) ^ T / S) with hu
  -- u ≥ 2^23
  have hu23 : (2 : ℝ) ^ 23 ≤ u := by
    rw [hu, show (2 : ℝ) ^ 23 = √((2 ^ 23) * 2 ^ 23) by rw [Real.sqrt_mul_self (by positivity)]]
    apply Real.sqrt_le_sqrt; rw [le_div_iff₀ hSR]
    have : ((S * 2 ^ 46 : ℕ) : ℝ) ≤ ((2 ^ T : ℕ) : ℝ) := by exact_mod_cast lo
    push_cast at this; nlinarith
  have hq1 : 1 ≤ q := by
    have : 2 ^ 46 ≤ 2 ^ T / S := by rw [Nat.le_div_iff_mul_le hS0]; linarith
    have := Nat.sqrt_le_sqrt this
    rw [show (2 : ℕ) ^ 46 = 2 ^ 23 * 2 ^ 23 by norm_num, Nat.sqrt_eq] at this
    rw [hq]; omega
  have ht := One.G.half_test (2 ^ T) S q hS0
  push_cast at ht
  have hside : (up = 1 ∧ (q : ℝ) + 1 / 2 < u) ∨ (up = 0 ∧ u < (q : ℝ) + 1 / 2) := by
    rw [hup]; split
    · left; exact ⟨rfl, ht.1.2 (by assumption)⟩
    · right; refine ⟨rfl, ht.2.2 ?_⟩
      have hne := One.G.not_half T S q hq1
      omega
  have hn := nearest_int_of f0 f1 up hside
  -- 1/√x times 2^149 is u 2^d
  have key : 1 / √(val x) * 2 ^ 149 = u * 2 ^ d := by
    have hv : val x = S / 2 ^ 149 := by unfold val units; rw [hx, hS]; simp
    have hTd : T + 2 * d = 447 := by omega
    have A : 1 / √((S : ℝ) / 2 ^ 149) * 2 ^ 149 = √((2 : ℝ) ^ 447 / S) := by
      have hP2 : (2 : ℝ) ^ 149 = √((2 : ℝ) ^ 149 * 2 ^ 149) := (Real.sqrt_mul_self (by positivity)).symm
      rw [one_div, ← Real.sqrt_inv, inv_div]
      nth_rewrite 2 [hP2]
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; rw [div_mul_eq_mul_div, ← pow_add, ← pow_add]
    have B : u * 2 ^ d = √((2 : ℝ) ^ 447 / S) := by
      rw [hu, show (2 : ℝ) ^ d = √((2 : ℝ) ^ (2 * d)) by rw [pow_mul', Real.sqrt_sq (by positivity)], ← Real.sqrt_mul (by positivity)]
      congr 1; rw [div_mul_eq_mul_div, ← pow_add, hTd]
    rw [hv, A, B]
  refine ⟨hr, fun s _ => ?_⟩
  have m := nearest_of_int u ((q + up : ℕ) : ℤ) d hu23 hn s
  have hP : (0 : ℝ) < 2 ^ 149 := by positivity
  have ev : ∀ z : ℝ, |z / 2 ^ 149 - 1 / √(val x)| = |z - u * 2 ^ d| / 2 ^ 149 := fun z => by
    rw [← key, show z / 2 ^ 149 - 1 / √(val x) = (z - 1 / √(val x) * 2 ^ 149) / 2 ^ 149 by
      rw [sub_div, mul_div_assoc, div_self hP.ne', mul_one], abs_div, abs_of_pos hP]
  change |(units r : ℝ) / 2 ^ 149 - 1 / √(val x)| ≤ |(units s : ℝ) / 2 ^ 149 - 1 / √(val x)|
  rw [ev, ev, hru]
  apply div_le_div_of_nonneg_right _ hP.le
  push_cast at m ⊢; exact m

/-- **The same on a small number.** With size x = S 4^j the method runs on S (a few dozen bits) and shifts the answer by j. -/
theorem rsqrt_scaled (x r : BitVec 32) (hx : neg x = false) (S j T : ℕ) (hS : size x = S * 4 ^ j) (hS0 : 0 < S) (hT : T % 2 = 1)
    (hT4 : T + 2 * j ≤ 447) (lo : S * 2 ^ 46 ≤ 2 ^ T) (up : ℕ)
    (hup : up = if (2 * Nat.sqrt (2 ^ T / S) + 1) * (2 * Nat.sqrt (2 ^ T / S) + 1) * S < 4 * 2 ^ T then 1 else 0)
    (hr : Finite r) (hru : units r = ((Nat.sqrt (2 ^ T / S) + up) * 2 ^ ((447 - T - 2 * j) / 2) : ℕ)) :
    NearestR (1 / √(val x)) r := by
  have h4 : (4 : ℕ) ^ j = 2 ^ (2 * j) := by rw [pow_mul]; norm_num
  have hP : 0 < (4 : ℕ) ^ j := by positivity
  have hdiv : 2 ^ (T + 2 * j) / (S * 4 ^ j) = 2 ^ T / S := by
    rw [pow_add, ← h4, Nat.mul_div_mul_right _ _ hP]
  refine rsqrt_nearest x r hx (S * 4 ^ j) (T + 2 * j) hS (by positivity) (by omega) hT4 ?_ up ?_ hr ?_
  · rw [pow_add, ← h4]; nlinarith
  · rw [hdiv, hup]; congr 1; apply propext
    rw [pow_add, ← h4]
    constructor <;> intro h
    · calc (2 * Nat.sqrt (2 ^ T / S) + 1) * (2 * Nat.sqrt (2 ^ T / S) + 1) * (S * 4 ^ j)
            = (2 * Nat.sqrt (2 ^ T / S) + 1) * (2 * Nat.sqrt (2 ^ T / S) + 1) * S * 4 ^ j := by ring
        _ < 4 * 2 ^ T * 4 ^ j := Nat.mul_lt_mul_of_pos_right h hP
        _ = _ := by ring
    · have : (2 * Nat.sqrt (2 ^ T / S) + 1) * (2 * Nat.sqrt (2 ^ T / S) + 1) * S * 4 ^ j < 4 * 2 ^ T * 4 ^ j := by
        calc _ = (2 * Nat.sqrt (2 ^ T / S) + 1) * (2 * Nat.sqrt (2 ^ T / S) + 1) * (S * 4 ^ j) := by ring
          _ < 4 * (2 ^ T * 4 ^ j) := h
          _ = _ := by ring
      exact Nat.lt_of_mul_lt_mul_right this
  · rw [hru, hdiv]; congr 3; omega

end One.F32
