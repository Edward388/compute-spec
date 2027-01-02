import One.G.SoftDefExp
import One.G.Round32
import One.G.Round64

/-!
# The flag 0xffff of soft_w.c never comes with exp rounded once

`never_ffff`: in softmax (no NaN, the largest m finite), with d_i = s_i - m rounded once to fp32 (`Ops.Answer`), e_i = exp d_i
rounded once to fp32 (`ExpDef`) and t from `SumT` (at most 2^20 entries): every e_i is at most 1.0 (bits ≤ 0x3f800000), the e of
the largest is 1.0 exactly, and 1 ≤ t ≤ 2^20, so the exponent field of t is between 1023 and 1043. These are the conditions under
which `DivDef` is `DivW`, so soft_w.c never gives 0xffff there.
`soft_exp`: argmax, the whole sum, exp, (a) and (b) give `SoftDef` (exp rounded once) with no condition on the weights.

This file does not import Step32.lean (its `One.F32.size_eq` clashes with Exp.lean); `size_lt'`, `rank_le'`, `rank_nan'` are
copies of those in SoftAll.lean under other names.
-/

set_option linter.all false
set_option exponentiation.threshold 3000

set_option maxRecDepth 20000
set_option exponentiation.threshold 2200

namespace One.G.SM
open One Finset

/-! ## copies (SoftAll.lean cannot be imported here) -/

theorem size_lt' (a : BitVec 32) (h : F32.expo a ≠ 255) : F32.size a < 2 ^ 277 := by
  have e8 : F32.expo a < 256 := Nat.mod_lt _ (by norm_num)
  have f23 : F32.frac a < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
  unfold F32.size; split
  · omega
  · calc (2 ^ 23 + F32.frac a) * 2 ^ (F32.expo a - 1) < 2 ^ 24 * 2 ^ (F32.expo a - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ ≤ 2 ^ 24 * 2 ^ 253 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = 2 ^ 277 := by norm_num

theorem expo_ne (a : BitVec 32) (h1 : ¬ F32.isNaN a) (h2 : ¬ F32.isInf a) : F32.expo a ≠ 255 := fun e => by
  by_cases f : F32.frac a = 0
  · exact h2 ⟨e, f⟩
  · exact h1 ⟨e, f⟩

theorem fin_of (a : BitVec 32) (h1 : ¬ F32.isNaN a) (h2 : ¬ F32.isInf a) : F32.Finite a := by
  have := expo_ne a h1 h2; have e8 : F32.expo a < 256 := Nat.mod_lt _ (by norm_num); unfold F32.Finite; omega

theorem units_lt (a : BitVec 32) (h : F32.expo a ≠ 255) : F32.units a < 2 ^ 277 := by
  have := size_lt' a h
  unfold F32.units; split
  · have : (0:ℤ) ≤ F32.size a := by positivity
    linarith
  · exact_mod_cast this

theorem rank_fin (a : BitVec 32) (h1 : ¬ F32.isNaN a) (h2 : ¬ F32.isInf a) : Moves.rank a = F32.units a := by
  unfold Moves.rank; rw [if_neg h1, if_neg h2]

/-! ## fp32 numbers used -/

theorem u_one : F32.units 0x3f800000#32 = 2 ^ 149 := by decide +kernel
theorem u_mone : F32.units 0xbf800000#32 = -2 ^ 149 := by decide +kernel
theorem u_zero : F32.units 0#32 = 0 := by decide +kernel
theorem u_mzero : F32.units 0x80000000#32 = 0 := by decide +kernel
theorem f_one : F32.Finite 0x3f800000#32 := by unfold F32.Finite F32.expo; decide
theorem f_mone : F32.Finite 0xbf800000#32 := by unfold F32.Finite F32.expo; decide
theorem f_zero : F32.Finite 0#32 := by unfold F32.Finite F32.expo; decide
theorem f_mzero : F32.Finite 0x80000000#32 := by unfold F32.Finite F32.expo; decide
theorem n_one : ¬ F32.isNaN 0x3f800000#32 := by unfold F32.isNaN F32.expo F32.frac; decide
theorem n_mone : ¬ F32.isNaN 0xbf800000#32 := by unfold F32.isNaN F32.expo F32.frac; decide
theorem i_one : ¬ F32.isInf 0x3f800000#32 := by unfold F32.isInf F32.expo F32.frac; decide
theorem i_mone : ¬ F32.isInf 0xbf800000#32 := by unfold F32.isInf F32.expo F32.frac; decide
theorem s_one : F32.size 0x3f800000#32 ≠ 0 := by unfold F32.size F32.expo F32.frac; decide
theorem i_minf : F32.isInf 0xff800000#32 := by unfold F32.isInf F32.expo F32.frac; decide
theorem neg_minf : F32.neg 0xff800000#32 = true := by decide
theorem neg_one : F32.neg 0x3f800000#32 = false := by decide
theorem neg_mone : F32.neg 0xbf800000#32 = true := by decide
theorem mval_one : F32.mval 0x3f800000 = 2 ^ 149 := by decide +kernel
theorem pm0 : PM 0 = 0x3f800000#32 := rfl
theorem pm1 : PM 1 = 0xbf800000#32 := rfl

/-! ## d = s_i - m -/

/-- what d is: a finite number of value ≤ 0, or -∞ -/
def NonPos (d : BitVec 32) : Prop := (F32.Finite d ∧ F32.units d ≤ 0) ∨ (F32.isInf d ∧ F32.neg d = true)

theorem rounded_nonpos {z : ℤ} {d : BitVec 32} (h : F32.Rounded z d) (hz : z ≤ 0) : NonPos d := by
  by_cases hb : |z| < 2 ^ 426 - 2 ^ 401
  · left; refine ⟨h.finite hb, ?_⟩
    rcases lt_or_eq_of_le hz with hz | hz
    · have hs := h.sign; rw [decide_eq_true hz] at hs
      unfold F32.units; rw [if_pos hs]; simp
    · have hn := h.nearest hb 0#32 f_zero
      rw [u_zero, zero_mul, hz] at hn; simp only [sub_zero, abs_zero] at hn
      have : F32.units d * 2 ^ 149 = 0 := abs_nonpos_iff.1 hn
      rcases mul_eq_zero.1 this with h0 | h0
      · rw [h0]
      · norm_num at h0
  · right; push_neg at hb
    refine ⟨h.large hb, ?_⟩
    have hs := h.sign
    have : z < 0 := by
      by_contra c; push_neg at c
      have : z = 0 := le_antisymm hz c
      rw [this] at hb; norm_num at hb
    rw [hs, decide_eq_true this]

theorem total_pair (a b : BitVec 32) : F32.total (fun k : Fin 2 => pairS a b k) (fun k : Fin 2 => PM k) = (F32.units a - F32.units b) * 2 ^ 149 := by
  unfold F32.total; rw [Fin.sum_univ_two]
  show F32.units a * F32.units 0x3f800000#32 + F32.units b * F32.units 0xbf800000#32 = _
  rw [u_one, u_mone]; ring

/-- d_i is ≤ 0 or -∞, when s_i ≤ m (argmax order), m finite, s_i not NaN -/
theorem d_nonpos {a m d : BitVec 32} (hA : Ops.Answer Ops.f32 (fun k : Fin 2 => pairS a m k) (fun k : Fin 2 => PM k) d)
    (ha : ¬ F32.isNaN a) (hm1 : ¬ F32.isNaN m) (hm2 : ¬ F32.isInf m) (hr : Moves.rank a ≤ Moves.rank m) : NonPos d := by
  have fm := fin_of m hm1 hm2
  by_cases hai : F32.isInf a
  · -- a = ±∞
    by_cases hneg : F32.neg a = true
    · have nP : ∀ k : Fin 2, ¬ F32.prodNaN ((fun k : Fin 2 => pairS a m k) k) ((fun k : Fin 2 => PM k) k) := by
        intro k; fin_cases k
        · show ¬ F32.prodNaN a 0x3f800000#32
          rintro (c | c | ⟨-, c⟩ | ⟨c, -⟩)
          · exact ha c
          · exact n_one c
          · exact s_one c
          · exact i_one c
        · show ¬ F32.prodNaN m 0xbf800000#32
          rintro (c | c | ⟨c, -⟩ | ⟨c, -⟩)
          · exact hm1 c
          · exact n_mone c
          · exact hm2 c
          · exact i_mone c
      have sp0 : F32.special ((fun k : Fin 2 => pairS a m k) 0) ((fun k : Fin 2 => PM k) 0) :=
        Or.inl (show ¬ F32.Finite a from fun hf => by unfold F32.Finite at hf; unfold F32.isInf at hai; omega)
      have : d = 0xff800000#32 := hA.minus nP ⟨0, sp0⟩ (by
          intro k hk; fin_cases k
          · show F32.neg a ≠ F32.neg 0x3f800000#32
            rw [hneg, neg_one]; decide
          · exfalso
            have hk' : ¬ F32.Finite m ∨ ¬ F32.Finite 0xbf800000#32 := hk
            rcases hk' with c | c
            · exact c fm
            · exact c f_mone)
      rw [this]; right; exact ⟨i_minf, neg_minf⟩
    · exfalso
      have r1 : Moves.rank a = 2 ^ 277 := by unfold Moves.rank; rw [if_neg ha, if_pos hai, if_neg hneg]
      rw [r1, rank_fin m hm1 hm2] at hr
      have := units_lt m (expo_ne m hm1 hm2); linarith
  · have fa := fin_of a ha hai
    have hsp : ∀ k, ¬ F32.special ((fun k : Fin 2 => pairS a m k) k) ((fun k : Fin 2 => PM k) k) := by
      intro k; fin_cases k
      · show ¬ (¬ F32.Finite a ∨ ¬ F32.Finite 0x3f800000#32)
        rintro (c | c)
        · exact c fa
        · exact c f_one
      · show ¬ (¬ F32.Finite m ∨ ¬ F32.Finite 0xbf800000#32)
        rintro (c | c)
        · exact c fm
        · exact c f_mone
    by_cases hz : Ops.negZeros (fun k : Fin 2 => pairS a m k) (fun k : Fin 2 => PM k)
    · rw [hA.zero hz]; left; exact ⟨f_mzero, by rw [show Ops.f32.negZero = 0x80000000#32 from rfl, u_mzero]⟩
    · have hR := hA.number hsp hz
      rw [show Ops.f32.Rounded = F32.Rounded from rfl, total_pair] at hR
      refine rounded_nonpos hR ?_
      rw [rank_fin a ha hai, rank_fin m hm1 hm2] at hr
      have : F32.units a - F32.units m ≤ 0 := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg this (by positivity)

/-- d of the largest is a finite zero -/
theorem d_zero {m d : BitVec 32} (hA : Ops.Answer Ops.f32 (fun k : Fin 2 => pairS m m k) (fun k : Fin 2 => PM k) d)
    (hm1 : ¬ F32.isNaN m) (hm2 : ¬ F32.isInf m) : F32.Finite d ∧ F32.units d = 0 := by
  have fm := fin_of m hm1 hm2
  have hsp : ∀ k, ¬ F32.special ((fun k : Fin 2 => pairS m m k) k) ((fun k : Fin 2 => PM k) k) := by
    intro k; fin_cases k
    · show ¬ (¬ F32.Finite m ∨ ¬ F32.Finite 0x3f800000#32)
      rintro (c | c)
      · exact c fm
      · exact c f_one
    · show ¬ (¬ F32.Finite m ∨ ¬ F32.Finite 0xbf800000#32)
      rintro (c | c)
      · exact c fm
      · exact c f_mone
  have hz : ¬ Ops.negZeros (fun k : Fin 2 => pairS m m k) (fun k : Fin 2 => PM k) := by
    rintro ⟨-, h⟩
    have h0 : F32.neg m ≠ F32.neg 0x3f800000#32 := (h 0).2.2
    have h1 : F32.neg m ≠ F32.neg 0xbf800000#32 := (h 1).2.2
    rw [neg_one] at h0; rw [neg_mone] at h1
    cases hm : F32.neg m <;> simp_all
  have hR := hA.number hsp hz
  rw [show Ops.f32.Rounded = F32.Rounded from rfl, total_pair, sub_self, zero_mul] at hR
  have hb : |(0:ℤ)| < 2 ^ 426 - 2 ^ 401 := by norm_num
  refine ⟨hR.finite hb, ?_⟩
  have hn := hR.nearest hb 0#32 f_zero
  rw [u_zero, zero_mul, sub_zero, sub_zero, abs_zero] at hn
  have : F32.units d * 2 ^ 149 = 0 := abs_nonpos_iff.1 hn
  rcases mul_eq_zero.1 this with h0 | h0
  · exact h0
  · norm_num at h0

/-! ## e = exp d -/

theorem bits_of_units {r : BitVec 32} (hs : F32.neg r = false) (hu : F32.units r ≤ 2 ^ 149) : r.toNat ≤ 0x3f800000 := by
  have hr : r.toNat < 2 ^ 31 := by unfold F32.neg at hs; simpa using hs
  have hm : F32.mag r = r.toNat := Nat.mod_eq_of_lt hr
  rw [F32.units_sign, if_neg (by simp [hs]), hm] at hu
  have : F32.mval r.toNat ≤ F32.mval 0x3f800000 := by rw [mval_one]; exact_mod_cast hu
  exact F32.mval_mono.le_iff_le.1 this

/-- e ≤ 1.0 from d ≤ 0 -/
theorem e_le_one {d e : BitVec 32} (hE : F32.ExpDef d e) (hd : NonPos d) :
    e.toNat ≤ 0x3f800000 ∧ 0 ≤ F32.units e ∧ F32.units e ≤ 2 ^ 149 := by
  rcases hd with ⟨fd, ud⟩ | ⟨id, nd⟩
  · have R := hE.fin fd
    have hv : F32.val d ≤ 0 := by unfold F32.val; apply div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ud) (by positivity)
    have hx : Real.exp (F32.val d) ≤ 1 := Real.exp_le_one_iff.2 hv
    have hx0 : 0 < Real.exp (F32.val d) := Real.exp_pos _
    set T := Real.exp (F32.val d) * 2 ^ 298 with hT
    have T1 : T ≤ 2 ^ 298 := by rw [hT]; nlinarith
    have T0 : 0 < T := by positivity
    have Tb : T < 2 ^ 426 - 2 ^ 401 := by
      have : (2:ℝ) ^ 298 < 2 ^ 426 - 2 ^ 401 := by norm_num
      linarith
    have hs := R.sign
    have u0 : 0 ≤ F32.units e := by unfold F32.units; rw [if_neg (by simp [hs])]; positivity
    have hn := R.nearest Tb _ f_one
    rw [u_one, Int.cast_pow, Int.cast_two] at hn
    have k2 : (2:ℝ) ^ 149 * 2 ^ 149 = 2 ^ 298 := by norm_num
    rw [k2, abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 ^ 298 - T)] at hn
    have hu : F32.units e ≤ 2 ^ 149 := by
      by_contra c; push_neg at c
      have c1 : (2:ℝ) ^ 149 + 1 ≤ F32.units e := by exact_mod_cast c
      have := le_abs_self ((F32.units e : ℝ) * 2 ^ 149 - T)
      nlinarith
    exact ⟨bits_of_units hs hu, u0, hu⟩
  · have : e = 0#32 := hE.minf id nd
    rw [this]; exact ⟨by decide, by rw [u_zero], by rw [u_zero]; positivity⟩

/-- the e of the largest is 1.0 -/
theorem e_one {d e : BitVec 32} (hE : F32.ExpDef d e) (fd : F32.Finite d) (ud : F32.units d = 0) : F32.units e = 2 ^ 149 := by
  have R := hE.fin fd
  have hv : F32.val d = 0 := by unfold F32.val; rw [ud]; simp
  rw [hv, Real.exp_zero, one_mul] at R
  have Tb : (2:ℝ) ^ 298 < 2 ^ 426 - 2 ^ 401 := by norm_num
  have hn := R.nearest Tb _ f_one
  rw [u_one, Int.cast_pow, Int.cast_two] at hn
  have k2 : (2:ℝ) ^ 149 * 2 ^ 149 - 2 ^ 298 = 0 := by norm_num
  rw [k2, abs_zero] at hn
  have h0 : (F32.units e : ℝ) * 2 ^ 149 - 2 ^ 298 = 0 := abs_nonpos_iff.1 hn
  have : (F32.units e : ℝ) = 2 ^ 149 := by nlinarith
  exact_mod_cast this

/-! ## t -/

theorem f64_one : F64.Finite 0x3ff0000000000000#64 := by unfold F64.Finite F64.expo; decide
theorem f64_big : F64.Finite 0x4130000000000000#64 := by unfold F64.Finite F64.expo; decide
theorem u64_one : F64.units 0x3ff0000000000000#64 = 2 ^ 1074 := by decide +kernel
theorem u64_big : F64.units 0x4130000000000000#64 = 2 ^ 1094 := by decide +kernel
theorem m64_one : F64.mval (1023 * 2 ^ 52) = 2 ^ 1074 := by decide +kernel
theorem m64_big : F64.mval (1043 * 2 ^ 52) = 2 ^ 1094 := by decide +kernel

theorem t_range {z : ℤ} {t : BitVec 64} (h : F64.Rounded z t) (h1 : 2 ^ 1074 ≤ z) (h2 : z ≤ 2 ^ 1094) :
    1023 ≤ t.toNat / 2 ^ 52 ∧ t.toNat / 2 ^ 52 ≤ 1043 := by
  have hb : |z| < 2 ^ 2098 - 2 ^ 2044 := by rw [abs_of_nonneg (by linarith)]; linarith [show (2:ℤ) ^ 1094 < 2 ^ 2098 - 2 ^ 2044 by norm_num]
  have hs := h.sign; rw [decide_eq_false (by linarith)] at hs
  have hu : F64.units t = F64.mval (F64.mag t) := by rw [F64.units_sign, if_neg (by simp [hs])]
  have hr : t.toNat < 2 ^ 63 := by unfold F64.neg at hs; simpa using hs
  have hm : F64.mag t = t.toNat := Nat.mod_eq_of_lt hr
  rw [hm] at hu
  have n1 := h.nearest hb _ f64_one
  have n2 := h.nearest hb _ f64_big
  rw [u64_one] at n1; rw [u64_big] at n2; simp only [pow_zero, mul_one] at n1 n2
  constructor
  · by_contra c; push_neg at c
    have c2 : t.toNat < 1023 * 2 ^ 52 := by omega
    have : F64.mval t.toNat < 2 ^ 1074 := by rw [← m64_one]; exact F64.mval_mono c2
    have a1 : (F64.mval t.toNat : ℤ) < 2 ^ 1074 := by exact_mod_cast this
    rw [hu, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at n1
    linarith
  · by_contra c; push_neg at c
    have c2 : 1044 * 2 ^ 52 ≤ t.toNat := by omega
    have : 2 ^ 1094 < F64.mval t.toNat := by rw [← m64_big]; exact F64.mval_mono (by omega)
    have a1 : (2:ℤ) ^ 1094 < F64.mval t.toNat := by exact_mod_cast this
    rw [hu, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at n2
    linarith

/-! ## the flag never comes -/

/-- **In softmax with exp rounded once, every e_i ≤ 1.0 and 1 ≤ t ≤ 2^20: the conditions of `DivW` in `DivDef`.** -/
theorem never_ffff (s : ℕ → BitVec 32) (n : ℕ) (hn : 0 < n) (hn2 : n ≤ 2 ^ 20) (hN : ∀ i < n, ¬ F32.isNaN (s i))
    (j : ℕ) (hj : Moves.ArgmaxDef s n j) (hI : ¬ F32.isInf (s j)) (d e : ℕ → BitVec 32)
    (hd : ∀ i < n, Ops.Answer Ops.f32 (fun k : Fin 2 => pairS (s i) (s j) k) (fun k : Fin 2 => PM k) (d i))
    (he : ∀ i < n, F32.ExpDef (d i) (e i)) (t : BitVec 64) (ht : F32.SumT e n t) :
    ∀ i < n, (e i).toNat ≤ 0x3f800000 ∧ 1023 ≤ t.toNat / 2 ^ 52 ∧ t.toNat / 2 ^ 52 ≤ 1043 := by
  have hjN := hN j hj.1
  have E : ∀ i < n, (e i).toNat ≤ 0x3f800000 ∧ 0 ≤ F32.units (e i) ∧ F32.units (e i) ≤ 2 ^ 149 := fun i hi =>
    e_le_one (he i hi) (d_nonpos (hd i hi) (hN i hi) hjN hI (hj.2.1 i hi))
  have Ej : F32.units (e j) = 2 ^ 149 := by
    obtain ⟨f0, u0⟩ := d_zero (hd j hj.1) hjN hI; exact e_one (he j hj.1) f0 u0
  have no255 : ¬ ∃ k < n, F32.expo (e k) = 255 := by
    rintro ⟨k, hk, h⟩
    have := (E k hk).1; unfold F32.expo at h
    have : (e k).toNat / 2 ^ 23 ≤ 127 := by omega
    omega
  unfold F32.SumT at ht; rw [if_neg no255] at ht
  set S := ∑ k ∈ range n, F32.units (e k) with hS
  have S1 : 2 ^ 149 ≤ S := by
    rw [hS, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hj.1), Ej]
    have : 0 ≤ ∑ k ∈ (range n).erase j, F32.units (e k) :=
      Finset.sum_nonneg fun k hk => (E k (Finset.mem_range.1 (Finset.mem_of_mem_erase hk))).2.1
    linarith
  have S2 : S ≤ 2 ^ 169 := by
    calc S ≤ ∑ k ∈ range n, (2:ℤ) ^ 149 := Finset.sum_le_sum fun k hk => (E k (Finset.mem_range.1 hk)).2.2
      _ = n * 2 ^ 149 := by simp
      _ ≤ 2 ^ 20 * 2 ^ 149 := by
        have : (n:ℤ) ≤ 2 ^ 20 := by exact_mod_cast hn2
        nlinarith
      _ = 2 ^ 169 := by norm_num
  have tr := t_range ht
    (calc (2:ℤ) ^ 1074 = 2 ^ 149 * 2 ^ 925 := by norm_num
      _ ≤ S * 2 ^ 925 := mul_le_mul_of_nonneg_right S1 (by positivity))
    (calc S * 2 ^ 925 ≤ 2 ^ 169 * 2 ^ 925 := mul_le_mul_of_nonneg_right S2 (by positivity)
      _ ≤ 2 ^ 1094 := by norm_num)
  exact fun i hi => ⟨(E i hi).1, tr.1, tr.2⟩

/-- **softmax_row from the pieces, exp rounded once, with no condition on the weights.** -/
theorem soft_exp (s : ℕ → BitVec 32) (n : ℕ) (hn : 0 < n) (hn2 : n ≤ 2 ^ 20) (j : ℕ) (hj : Moves.ArgmaxDef s n j)
    (d e : ℕ → BitVec 32) (hd : ∀ i < n, Ops.Answer Ops.f32 (fun k : Fin 2 => pairS (s i) (s j) k) (fun k : Fin 2 => PM k) (d i))
    (he : ∀ i < n, F32.ExpDef (d i) (e i)) (t : BitVec 64) (ht : F32.SumT e n t)
    (w : ℕ → BitVec 16) (hw : ∀ i < n, F32.DivDef (e i) t (s j) (w i)) : SoftDef s n w := by
  unfold SoftDef SoftDefG
  split
  · rename_i hN
    obtain ⟨k, hk, hkN⟩ := hN
    have hjN : F32.isNaN (s j) := by
      by_contra c
      have a1 := hj.2.1 k hk
      have r1 : Moves.rank (s k) = 2 ^ 300 := by unfold Moves.rank; rw [if_pos hkN]
      rw [r1] at a1
      have a2 : Moves.rank (s j) ≤ 2 ^ 277 := by
        by_cases hi : F32.isInf (s j)
        · unfold Moves.rank; rw [if_neg c, if_pos hi]; split <;> norm_num
        · rw [rank_fin _ c hi]; exact (units_lt _ (expo_ne _ c hi)).le
      have : (2:ℤ) ^ 277 < 2 ^ 300 := by norm_num
      linarith
    intro i hi
    have := hw i hi; unfold F32.DivDef at this; rwa [if_pos (Or.inl hjN)] at this
  · rename_i hN
    push_neg at hN
    refine ⟨j, hj, ?_⟩
    have hjN : ¬ F32.isNaN (s j) := hN j hj.1
    split
    · rename_i hI
      intro i hi
      have := hw i hi; unfold F32.DivDef at this
      by_cases hneg : F32.neg (s j) = false
      · rw [if_pos (Or.inr ⟨hI, hneg⟩)] at this; rw [this, if_neg (by simp [hneg])]
      · rw [if_neg (by rintro (c | ⟨-, c⟩) <;> [exact hjN c; exact hneg c]), if_pos hI] at this
        rw [this, if_pos (by simpa using hneg)]
    · rename_i hI
      have nf := never_ffff s n hn hn2 hN j hj hI d e hd he t ht
      have hW : ∀ i < n, F32.DivW (e i) t (w i) := by
        intro i hi
        have := hw i hi; unfold F32.DivDef at this
        obtain ⟨c1, c2, c3⟩ := nf i hi
        rwa [if_neg (by rintro (c | ⟨c, -⟩) <;> [exact hjN c; exact hI c]), if_neg hI, if_pos ⟨c1, c2, by omega⟩] at this
      refine ⟨d, e, t, hd, he, ?_, hW⟩
      have no255 : ¬ ∃ k < n, F32.expo (e k) = 255 := by
        rintro ⟨k, hk, h⟩
        have := (nf k hk).1; unfold F32.expo at h
        have : (e k).toNat / 2 ^ 23 ≤ 127 := by omega
        omega
      unfold F32.SumT at ht; rwa [if_neg no255] at ht

end One.G.SM
