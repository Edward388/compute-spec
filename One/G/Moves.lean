import One.Eval
import One.Spec
import One.G.Round32

/-!
# Moves that do not round: neg of bf16, bf16 to fp32, argmax of fp32

Definitions (as PyTorch 2.8 does them on the CPU, checked on all 65,536 bf16 inputs and on rows with NaN, ties, ±0, ±inf):
* `NegDef x r`: a NaN gives 0x7fc0; otherwise r has the same exponent and fraction and the other sign.
* `WidenDef x r`: r has the same sign, exponent and fraction (the fraction 16 places up), so the same value
  (`widen_units`); a NaN keeps its payload this way.
* `ArgmaxDef x K i`: i is the first place of a largest number of x 0 .. x (K-1); NaN is larger than every number and
  equal to every NaN; +0 and -0 are equal (`rank`).
Programs in the small language, and the proofs that they meet the definitions.
-/

set_option linter.all false
set_option exponentiation.threshold 400

namespace One.G.Moves
open One

/-! ## Definitions -/

/-- **neg of bf16.** -/
def NegDef (x r : BitVec 16) : Prop :=
  (isNaN x → r = 0x7fc0#16) ∧ (¬ isNaN x → expo r = expo x ∧ frac r = frac x ∧ neg r = !neg x)

/-- **bf16 to fp32.** -/
def WidenDef (x : BitVec 16) (r : BitVec 32) : Prop :=
  F32.expo r = expo x ∧ F32.frac r = frac x * 2 ^ 16 ∧ F32.neg r = neg x

open Classical in
/-- the order argmax uses: NaN above everything, infinities at ±2^277 (beyond every finite number), finite numbers by value -/
noncomputable def rank (a : BitVec 32) : ℤ :=
  if F32.isNaN a then 2 ^ 300 else if F32.isInf a then (if F32.neg a then -2 ^ 277 else 2 ^ 277) else F32.units a

/-- **argmax of fp32.** -/
def ArgmaxDef (x : ℕ → BitVec 32) (K i : ℕ) : Prop :=
  i < K ∧ (∀ j < K, rank (x j) ≤ rank (x i)) ∧ (∀ j < i, rank (x j) < rank (x i))

/-! ## Programs -/

open Exp in
def negP : Prog where
  boxes := 1
  body := .set 2 (sel (bin .lt (lit 0x7f80) (bin .and (var 0) (lit 0x7fff))) (lit 0x7fc0)
                  (sel (bin .shr (var 0) (lit 15)) (bin .sub (var 0) (lit 0x8000)) (bin .add (var 0) (lit 0x8000))))
  fin := .skip
  res := var 2

open Exp in
def widenP : Prog where
  boxes := 1
  body := .set 2 (bin .shl (var 0) (lit 16))
  fin := .skip
  res := var 2

open Exp in
/-- v2 magnitude, v3 key, v6 take, v5 best place, v4 best key, v7 count -/
def argmaxP : Prog where
  boxes := 1
  body := .seq (.set 2 (bin .and (var 0) (lit 0x7fffffff)))
         (.seq (.set 3 (sel (bin .lt (lit 2139095040) (var 2)) (lit 4294967297)
                        (sel (bin .shr (var 0) (lit 31)) (bin .sub (lit 2147483649) (var 2)) (bin .add (var 2) (lit 2147483649)))))
         (.seq (.set 6 (bin .lt (var 4) (var 3)))
         (.seq (.set 5 (sel (var 6) (var 7) (var 5)))
         (.seq (.set 4 (sel (var 6) (var 3) (var 4)))
               (.set 7 (bin .add (var 7) (lit 1)))))))
  fin := .skip
  res := var 5

/-! ## neg and widen -/

theorem bit_ne (P : Prop) [Decidable P] : bit 64 (decide P) ≠ 0 ↔ P := by
  unfold bit; by_cases h : P <;> simp [h]

theorem bit_tn_ne (P : Prop) [Decidable P] : (bit 64 (decide P)).toNat ≠ 0 ↔ P := by
  unfold bit; by_cases h : P <;> simp [h]

theorem bv_ne (b : BitVec 64) : b ≠ 0 ↔ b.toNat ≠ 0 := by
  rw [ne_eq, BitVec.toNat_eq]; simp

theorem mask (b : BitVec 64) (n : ℕ) (m : ℕ) (hm : m = 2 ^ n - 1) : (b &&& BitVec.ofNat 64 m).toNat = b.toNat % 2 ^ n := by
  subst hm; exact tn_mask b n

theorem lit64 (n : ℕ) (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := tn_lit n h

theorem neg_right (x y : ℕ → BitVec 16) : NegDef (x 0) (negP.answerW 64 16 x y 1) := by
  set a := x 0
  have ha := a.isLt
  have hr : (negP.answerW 64 16 x y 1).toNat =
      if 0x7f80 < a.toNat % 2 ^ 15 then 0x7fc0 else if a.toNat / 2 ^ 15 ≠ 0 then a.toNat - 0x8000 else a.toNat + 0x8000 := by
    simp only [Prog.answerW, Prog.stepsW, times_succ, times_zero, Prog.stepW, negP, Stm.run, Exp.run, Op.run, State.setV,
      Function.update_apply, BitVec.toNat_setWidth]
    have h0 : ((a.setWidth 64)).toNat = a.toNat := by rw [BitVec.toNat_setWidth]; omega
    simp only [if_true, show (0:ℕ) ≠ 1 from by decide, if_false, show (2:ℕ) ≠ 0 from by decide, show (2:ℕ) ≠ 1 from by decide]
    change (if bit 64 (decide ((BitVec.ofNat 64 32640).toNat < (BitVec.setWidth 64 a &&& BitVec.ofNat 64 32767).toNat)) ≠ 0 then BitVec.ofNat 64 32704
        else if BitVec.setWidth 64 a >>> (BitVec.ofNat 64 15).toNat ≠ 0 then BitVec.setWidth 64 a - BitVec.ofNat 64 32768
        else BitVec.setWidth 64 a + BitVec.ofNat 64 32768).toNat % 2 ^ 16 = _
    have l1 : (BitVec.ofNat 64 32640).toNat = 32640 := lit64 _ (by norm_num)
    have l2 : (BitVec.ofNat 64 15).toNat = 15 := lit64 _ (by norm_num)
    have l3 : (BitVec.ofNat 64 32768).toNat = 32768 := lit64 _ (by norm_num)
    have l4 : (BitVec.ofNat 64 32704).toNat = 32704 := lit64 _ (by norm_num)
    have m1 : (BitVec.setWidth 64 a &&& BitVec.ofNat 64 32767).toNat = a.toNat % 2 ^ 15 := by rw [mask _ 15 _ (by norm_num), h0]
    have s1 : (BitVec.setWidth 64 a >>> (BitVec.ofNat 64 15).toNat).toNat = a.toNat / 2 ^ 15 := by rw [tn_shr, h0, l2]
    split_ifs with c1 c2 c3 c4 c5 c6
    all_goals simp only [bit_ne, bv_ne, bit_tn_ne, l1, m1, s1] at *
    all_goals first
      | omega
      | (rw [l4]; omega)
      | (rw [tn_sub (by rw [h0, l3]; omega), h0, l3]; omega)
      | (rw [BitVec.toNat_add, h0, l3]; omega)
  have hx := hr
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · apply BitVec.eq_of_toNat_eq; rw [hr]; unfold isNaN expo frac at hn
    rw [if_pos (by omega)]; rfl
  · unfold isNaN expo frac at hn; unfold expo frac neg
    rw [hr, if_neg (by omega)]
    split_ifs with c
    · refine ⟨by omega, by omega, ?_⟩
      rw [decide_eq_false (by omega), decide_eq_true (by omega)]; rfl
    · refine ⟨by omega, by omega, ?_⟩
      rw [decide_eq_true (by omega), decide_eq_false (by omega)]; rfl

theorem widen_right (x y : ℕ → BitVec 16) : WidenDef (x 0) (widenP.answerW 64 32 x y 1) := by
  set a := x 0
  have ha := a.isLt
  have hr : (widenP.answerW 64 32 x y 1).toNat = a.toNat * 2 ^ 16 := by
    simp only [Prog.answerW, Prog.stepsW, times_succ, times_zero, Prog.stepW, widenP, Stm.run, Exp.run, Op.run, State.setV,
      Function.update_apply, BitVec.toNat_setWidth]
    simp only [if_true, show (0:ℕ) ≠ 1 from by decide, if_false, show (2:ℕ) ≠ 0 from by decide, show (2:ℕ) ≠ 1 from by decide]
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_setWidth, show (BitVec.ofNat 64 16).toNat = 16 from lit64 _ (by norm_num)]
    have : a.toNat % 2 ^ 64 = a.toNat := Nat.mod_eq_of_lt (by omega)
    rw [this]; omega
  unfold WidenDef F32.expo F32.frac F32.neg expo frac neg; rw [hr]
  refine ⟨by omega, by omega, ?_⟩
  simp only [decide_eq_decide]; omega

/-- the same value: fp32 units (2^-149) are bf16 units (2^-133) times 2^16 -/
theorem widen_units (x : BitVec 16) (r : BitVec 32) (h : WidenDef x r) : F32.units r = units x * 2 ^ 16 := by
  obtain ⟨he, hf, hs⟩ := h
  unfold F32.units units F32.size size; rw [he, hf, hs]
  split_ifs <;> push_cast <;> ring

/-! ## argmax -/

/-- the key the program compares: NaN highest, then by sign and magnitude -/
def keyN (a : BitVec 32) : ℕ :=
  if 2139095040 < F32.mag a then 2 ^ 32 + 1 else if F32.neg a then 2 ^ 31 + 1 - F32.mag a else F32.mag a + 2 ^ 31 + 1

theorem keyN_pos (a : BitVec 32) : 1 ≤ keyN a := by
  have := F32.mag_lt a; unfold keyN; split_ifs <;> omega
theorem keyN_lt (a : BitVec 32) : keyN a < 2 ^ 33 := by
  have := F32.mag_lt a; unfold keyN; split_ifs <;> omega

/-- the key as the program computes it -/
def kvE (a : BitVec 32) : BitVec 64 :=
  (if bit 64 (decide ((BitVec.ofNat 64 2139095040).toNat < (BitVec.setWidth 64 a &&& BitVec.ofNat 64 2147483647).toNat)) ≠ 0 then BitVec.ofNat 64 4294967297
      else if BitVec.setWidth 64 a >>> (BitVec.ofNat 64 31).toNat ≠ 0 then BitVec.ofNat 64 2147483649 - (BitVec.setWidth 64 a &&& BitVec.ofNat 64 2147483647)
      else (BitVec.setWidth 64 a &&& BitVec.ofNat 64 2147483647) + BitVec.ofNat 64 2147483649)

theorem kvE_toNat (a : BitVec 32) : (kvE a).toNat = keyN a := by
  have ha := a.isLt
  have h0 : (BitVec.setWidth 64 a).toNat = a.toNat := by rw [BitVec.toNat_setWidth]; omega
  have m1 : (BitVec.setWidth 64 a &&& BitVec.ofNat 64 2147483647).toNat = a.toNat % 2 ^ 31 := by rw [mask _ 31 _ (by norm_num), h0]
  have s1 : (BitVec.setWidth 64 a >>> (BitVec.ofNat 64 31).toNat).toNat = a.toNat / 2 ^ 31 := by
    rw [tn_shr, h0, lit64 _ (by norm_num)]
  have l1 : (BitVec.ofNat 64 2139095040).toNat = 2139095040 := lit64 _ (by norm_num)
  have l2 : (BitVec.ofNat 64 2147483649).toNat = 2147483649 := lit64 _ (by norm_num)
  have l3 : (BitVec.ofNat 64 4294967297).toNat = 4294967297 := lit64 _ (by norm_num)
  unfold kvE keyN F32.mag F32.neg
  split_ifs with c1 c2 c3 c4 c5 c6
  all_goals simp only [bit_ne, bv_ne, bit_tn_ne, l1, m1, s1, decide_eq_true_eq] at *
  all_goals have m2 : (BitVec.setWidth 64 a &&& BitVec.ofNat 64 2147483647).toNat = a.toNat % 2 ^ 31 := by rw [mask _ 31 _ (by norm_num), h0]
  all_goals first
    | omega
    | (rw [l3]; omega)
    | (rw [tn_sub (by rw [m2, l2]; omega), m2, l2]; omega)
    | (rw [BitVec.toNat_add, m2, l2]; omega)

/-- one step of the body, on the numbers -/
theorem step_run (s : State 64) (a : BitVec 32) (b : BitVec 32) (hk : (s.v 4).toNat < 2 ^ 33) (hc : (s.v 7).toNat < 2 ^ 63) :
    let r := argmaxP.body.run argmaxP.boxes ((s.setV 0 (a.setWidth 64)).setV 1 (b.setWidth 64))
    (r.v 7).toNat = (s.v 7).toNat + 1 ∧
    (r.v 4).toNat = (if (s.v 4).toNat < keyN a then keyN a else (s.v 4).toNat) ∧
    (r.v 5).toNat = (if (s.v 4).toNat < keyN a then (s.v 7).toNat else (s.v 5).toNat) := by
  intro r
  simp only [r, argmaxP, Stm.run, Exp.run, Op.run, State.setV, Function.update_apply, Nat.reduceEqDiff, reduceIte]
  rw [show (if bit 64 (decide ((BitVec.ofNat 64 2139095040).toNat < (BitVec.setWidth 64 a &&& BitVec.ofNat 64 2147483647).toNat)) ≠ 0 then BitVec.ofNat 64 4294967297
      else if BitVec.setWidth 64 a >>> (BitVec.ofNat 64 31).toNat ≠ 0 then BitVec.ofNat 64 2147483649 - (BitVec.setWidth 64 a &&& BitVec.ofNat 64 2147483647)
      else (BitVec.setWidth 64 a &&& BitVec.ofNat 64 2147483647) + BitVec.ofNat 64 2147483649) = kvE a from rfl, kvE_toNat]
  have k1 := keyN_lt a
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.toNat_add, lit64 _ (by norm_num)]; omega
  · split_ifs with c1 c2 c3 <;> simp only [bit_ne] at * <;> first | rfl | omega | (rw [kvE_toNat])
  · split_ifs with c1 c2 c3 <;> simp only [bit_ne] at * <;> first | rfl | omega

/-! ### the key orders as the definition -/

def sm (a : BitVec 32) : ℤ := if F32.neg a then -(F32.mag a : ℤ) else F32.mag a
def phi (t : ℤ) : ℤ := if t < 0 then -(F32.mval t.natAbs : ℤ) else F32.mval t.natAbs

theorem mval_zero : F32.mval 0 = 0 := by simp [F32.mval]

theorem mval_pos {m : ℕ} (h : 0 < m) : 0 < F32.mval m := by
  have := F32.mval_mono h; rw [mval_zero] at this; exact this

theorem phi_mono : StrictMono phi := by
  intro s t hst
  unfold phi
  have M := @F32.mval_mono
  split_ifs with h1 h2 h2
  · have : t.natAbs < s.natAbs := by omega
    have := M this; push_cast; omega
  · have := mval_pos (show 0 < s.natAbs by omega); push_cast; omega
  · omega
  · have : s.natAbs < t.natAbs := by omega
    have := M this; push_cast; omega

theorem nan_iff (a : BitVec 32) : F32.isNaN a ↔ 2139095040 < F32.mag a := by
  have := a.isLt; unfold F32.isNaN F32.expo F32.frac F32.mag; omega

theorem rank_of (a : BitVec 32) (h : ¬ 2139095040 < F32.mag a) : rank a = phi (sm a) := by
  have hn : ¬ F32.isNaN a := by rw [nan_iff]; exact h
  unfold rank; rw [if_neg hn]
  by_cases hi : F32.isInf a
  · rw [if_pos hi]; rw [F32.inf_mag] at hi
    unfold sm phi; rw [hi]
    cases F32.neg a <;> simp [F32.mval_inf]
  · rw [if_neg hi, F32.units_sign]
    unfold sm phi
    by_cases hs : F32.neg a = true
    · simp only [hs, if_true]
      by_cases h0 : F32.mag a = 0
      · rw [h0]; simp [mval_zero]
      · rw [if_pos (by omega)]; simp
    · simp only [hs, Bool.false_eq_true, if_false]; rw [if_neg (by omega)]; simp

theorem key_of (a : BitVec 32) (h : ¬ 2139095040 < F32.mag a) : (keyN a : ℤ) = sm a + 2 ^ 31 + 1 := by
  have := F32.mag_lt a
  unfold keyN sm; rw [if_neg h]; split_ifs <;> push_cast <;> omega

theorem phi_bound (a : BitVec 32) (h : ¬ 2139095040 < F32.mag a) : |phi (sm a)| ≤ 2 ^ 277 := by
  have hm : F32.mval (F32.mag a) ≤ 2 ^ 277 := by
    rw [← F32.mval_inf]; exact F32.mval_mono.monotone (by omega)
  unfold phi sm
  split_ifs <;> simp_all [abs_of_nonneg] <;> push_cast <;> (try rw [abs_neg]) <;> (try simp) <;> omega

theorem rank_lt_iff (a b : BitVec 32) : rank a < rank b ↔ keyN a < keyN b := by
  have hp : (2:ℤ) ^ 277 < 2 ^ 300 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
  by_cases ha : 2139095040 < F32.mag a <;> by_cases hb : 2139095040 < F32.mag b
  · have h1 : rank a = 2 ^ 300 := by unfold rank; rw [if_pos ((nan_iff a).2 ha)]
    have h2 : rank b = 2 ^ 300 := by unfold rank; rw [if_pos ((nan_iff b).2 hb)]
    unfold keyN; rw [if_pos ha, if_pos hb, h1, h2]; simp
  · have h1 : rank a = 2 ^ 300 := by unfold rank; rw [if_pos ((nan_iff a).2 ha)]
    have h2 := rank_of b hb; have hB := phi_bound b hb; have kb := key_of b hb
    have := F32.mag_lt b
    have ka : keyN a = 2 ^ 32 + 1 := by unfold keyN; rw [if_pos ha]
    rw [h1, h2, ka]; rw [abs_le] at hB
    constructor <;> intro hh
    · exfalso; linarith [hB.2, hp]
    · exfalso
      have : (keyN b : ℤ) ≤ 2 ^ 32 := by unfold sm at kb; split_ifs at kb <;> push_cast at kb ⊢ <;> omega
      have : ((2 ^ 32 + 1 : ℕ) : ℤ) < keyN b := by exact_mod_cast hh
      push_cast at this; linarith
  · have h2 : rank b = 2 ^ 300 := by unfold rank; rw [if_pos ((nan_iff b).2 hb)]
    have h1 := rank_of a ha; have hA := phi_bound a ha; have ka := key_of a ha
    have kb : keyN b = 2 ^ 32 + 1 := by unfold keyN; rw [if_pos hb]
    rw [h1, h2, kb]; rw [abs_le] at hA
    constructor <;> intro _
    · have : (keyN a : ℤ) ≤ 2 ^ 32 := by
        have := F32.mag_lt a; unfold sm at ka; split_ifs at ka <;> push_cast at ka ⊢ <;> omega
      have : (keyN a : ℤ) < ((2 ^ 32 + 1 : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    · linarith [hA.2, hp]
  · rw [rank_of a ha, rank_of b hb, phi_mono.lt_iff_lt]
    have ka := key_of a ha; have kb := key_of b hb
    constructor <;> intro hh
    · have : (keyN a : ℤ) < keyN b := by linarith
      exact_mod_cast this
    · have : (keyN a : ℤ) < keyN b := by exact_mod_cast hh
      linarith

/-! ### the loop -/

def Inv (x : ℕ → BitVec 32) (k : ℕ) (s : State 64) : Prop :=
  (s.v 7).toNat = k ∧ (s.v 4).toNat < 2 ^ 33 ∧ (k = 0 → (s.v 4).toNat = 0) ∧
  (0 < k → (s.v 5).toNat < k ∧ (s.v 4).toNat = keyN (x (s.v 5).toNat) ∧ (∀ j < k, keyN (x j) ≤ keyN (x (s.v 5).toNat)) ∧
    ∀ j < (s.v 5).toNat, keyN (x j) < keyN (x (s.v 5).toNat))

theorem inv_steps (x y : ℕ → BitVec 32) (K : ℕ) (hK : K < 2 ^ 32) : ∀ k ≤ K, Inv x k (argmaxP.stepsW x y k : State 64) := by
  intro k
  induction k with
  | zero => intro _; refine ⟨rfl, ?_, fun _ => rfl, fun h => absurd h (lt_irrefl 0)⟩; show (0 : BitVec 64).toNat < _; simp
  | succ k ih =>
    intro hk
    obtain ⟨i7, i4, i0, ip⟩ := ih (by omega)
    set s : State 64 := argmaxP.stepsW x y k
    have hs : (argmaxP.stepsW x y (k + 1) : State 64) = argmaxP.body.run argmaxP.boxes ((s.setV 0 ((x k).setWidth 64)).setV 1 ((y k).setWidth 64)) := rfl
    obtain ⟨r7, r4, r5⟩ := step_run s (x k) (y k) i4 (by omega)
    rw [hs]
    have kp := keyN_pos (x k); have kl := keyN_lt (x k)
    refine ⟨by rw [r7, i7], by rw [r4]; split_ifs <;> omega, fun h => absurd h (by omega), fun _ => ?_⟩
    rw [r4, r5]
    by_cases hk0 : k = 0
    · subst hk0
      have : (s.v 4).toNat < keyN (x 0) := by rw [i0 rfl]; omega
      rw [if_pos this, if_pos this, i7]
      refine ⟨by omega, rfl, fun j hj => by rw [show j = 0 by omega], fun j hj => absurd hj (by omega)⟩
    · obtain ⟨b1, b2, b3, b4⟩ := ip (by omega)
      by_cases hc : (s.v 4).toNat < keyN (x k)
      · rw [if_pos hc, if_pos hc, i7]
        refine ⟨by omega, rfl, fun j hj => ?_, fun j hj => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
          · have := b3 j hj; omega
          · rw [hj]
        · have := b3 j hj; omega
      · rw [if_neg hc, if_neg hc]
        refine ⟨by omega, b2, fun j hj => ?_, b4⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · exact b3 j hj
        · rw [hj]; omega

/-- **argmax: the program meets the definition** (at least one number, fewer than 2^32). -/
theorem argmax_right (x y : ℕ → BitVec 32) (K : ℕ) (h0 : 0 < K) (hK : K < 2 ^ 32) :
    ArgmaxDef x K (argmaxP.answerW 64 32 x y K).toNat := by
  obtain ⟨i7, i4, i0, ip⟩ := inv_steps x y K hK K le_rfl
  obtain ⟨b1, b2, b3, b4⟩ := ip h0
  have e : (argmaxP.answerW 64 32 x y K).toNat = ((argmaxP.stepsW x y K : State 64).v 5).toNat := by
    show (((argmaxP.stepsW x y K : State 64).v 5).setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth]; omega
  rw [e]
  refine ⟨b1, fun j hj => ?_, fun j hj => ?_⟩
  · rw [← not_lt, rank_lt_iff]; have := b3 j hj; omega
  · rw [rank_lt_iff]; exact b4 j hj

end One.G.Moves
