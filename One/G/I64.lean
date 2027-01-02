import One.G.RsqrtRight
import One.G.Round32

/-!
# int64 to fp32 (the position numbers of rotary embedding)

`I64Def lo hi r`: with `lo`, `hi` the low and high 32 bits of a 64-bit two's-complement number `v` (`sval`), `r` is `v` rounded
once to fp32, half to even (`F32.Rounded`, units of 2^-298). Every such number is finite in fp32 (|v| ≤ 2^63), so `r` is finite.
As PyTorch 2.8 does `aten._to_copy` int64 -> float32 on the CPU (checked on the Mac, see tests/g32/i64_check.py).

The program (words of 64 bits; v0 = lo, v1 = hi, one step): u = hi 2^32 + lo, s = u >> 63, a = |v| (2^64 - u if s),
then sixty-four rounds "while A < 2^63: A := 2 A, c := c + 1" (A = a 2^c in [2^63, 2^64) when a ≠ 0),
q = A >> 40, rest = A mod 2^40, up by half to even, m = (189 - c) 2^23 + q + up (0 when a = 0), answer m + s 2^31.
`i64_right`: the program meets `I64Def`.
-/

set_option linter.all false
set_option maxRecDepth 200000
set_option exponentiation.threshold 1000

namespace One.G.IT
open One

def v (i : ℕ) : Exp := .var i
def l (n : ℕ) : Exp := .lit n
def B (o : Op) (a b : Exp) : Exp := .bin o a b

/-! ## The definition -/

/-- the 64 bits as a whole number -/
def uval (lo hi : BitVec 32) : ℕ := hi.toNat * 2 ^ 32 + lo.toNat

/-- the 64 bits as a two's-complement number -/
def sval (lo hi : BitVec 32) : ℤ := if 2 ^ 63 ≤ uval lo hi then (uval lo hi : ℤ) - 2 ^ 64 else uval lo hi

/-- **int64 to fp32**: the number rounded once to fp32, half to even. -/
def I64Def (lo hi r : BitVec 32) : Prop := F32.Rounded (sval lo hi * 2 ^ 298) r

/-! ## The program -/

def pre : Stm := RS.sq [
  .set 2 (B .add (B .shl (v 1) (l 32)) (v 0)),
  .set 3 (B .shr (v 2) (l 63)),
  .set 4 (.sel (v 3) (B .sub (l 0) (v 2)) (v 2)),
  .set 5 (v 4),
  .set 7 (l 0)]

def lb : Stm := RS.sq [
  .set 8 (B .lt (v 5) (l (2 ^ 63))),
  .set 5 (.sel (v 8) (B .shl (v 5) (l 1)) (v 5)),
  .set 7 (.sel (v 8) (B .add (v 7) (l 1)) (v 7))]

def post : Stm := RS.sq [
  .set 9 (B .shr (v 5) (l 40)),
  .set 10 (B .and (v 5) (l (2 ^ 40 - 1))),
  .set 11 (.sel (B .lt (l (2 ^ 39)) (v 10)) (l 1) (.sel (B .eq (v 10) (l (2 ^ 39))) (B .and (v 9) (l 1)) (l 0))),
  .set 12 (.sel (v 4) (B .add (B .add (B .shl (B .sub (l 189) (v 7)) (l 23)) (v 9)) (v 11)) (l 0)),
  .set 13 (B .add (v 12) (B .shl (v 3) (l 31)))]

def prog : Prog := ⟨1, RS.sq [pre, .loop 6 64 lb, post], .skip, v 13⟩

theorem prog_fits : prog.fits 64 = true := by decide +kernel

/-! ## Rounding of a whole number -/

theorem up_eq (r q : ℕ) : (if 2 ^ 40 < 2 * r ∨ 2 * r = 2 ^ 40 ∧ q % 2 = 1 then 1 else 0) =
    (if 2 ^ 39 < r then 1 else if r = 2 ^ 39 then q % 2 else 0) := by
  split_ifs <;> omega

theorem min_small (c q w : ℕ) (hc : c ≤ 63) (hq : q < 16777216) (hw : w ≤ 1) :
    min ((338 - c - 149) * 8388608 + q + w) 2139095040 = (189 - c) * 8388608 + q + w := by
  have e : 338 - c - 149 = 189 - c := by omega
  rw [e]; apply min_eq_left
  have hb : (189 - c) * 8388608 ≤ 189 * 8388608 := Nat.mul_le_mul_right _ (by omega)
  have h2 : (189 : ℕ) * 8388608 = 1585446912 := by norm_num
  linarith

/-- a whole number a ≥ 1 with A = a 2^c in [2^63, 2^64): cut at bit 40 of A, half to even -/
theorem round_pos (a c : ℕ) (s : Bool) (ha : 1 ≤ a) (hlo : 2 ^ 63 ≤ a * 2 ^ c) (hhi : a * 2 ^ c < 2 ^ 64) :
    F32.Rounded ((if s then -(a : ℤ) else a) * 2 ^ 298)
      (F32.pack s ((189 - c) * 8388608 + a * 2 ^ c / 2 ^ 40 +
        (if 2 ^ 40 < 2 * (a * 2 ^ c % 2 ^ 40) ∨ 2 * (a * 2 ^ c % 2 ^ 40) = 2 ^ 40 ∧ a * 2 ^ c / 2 ^ 40 % 2 = 1 then 1 else 0))) := by
  have hc : c ≤ 63 := by
    by_contra h; push_neg at h
    have h1 : 2 ^ 64 ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ c ≤ a * 2 ^ c := Nat.le_mul_of_pos_left _ (by omega)
    omega
  set A := a * 2 ^ c with hA
  set z : ℤ := (if s then -(a : ℤ) else a) * 2 ^ 298 with hz
  have hn : z.natAbs = a * 2 ^ 298 := by
    rw [hz]; split_ifs <;> simp [Int.natAbs_mul, Int.natAbs_pow]
  have hs : decide (z < 0) = s := by
    have ha' : (0 : ℤ) < a := by exact_mod_cast ha
    have hp : (0 : ℤ) < (a : ℤ) * 2 ^ 298 := by positivity
    rw [hz]; cases s
    · simp only [Bool.false_eq_true, if_false]; exact decide_eq_false (by linarith)
    · simp only [if_true]; exact decide_eq_true (by linarith)
  set K : ℕ := 2 ^ (298 - c) with hK
  have hKp : 0 < K := by positivity
  have hp2 : 2 ^ (338 - c) = 2 ^ 40 * K := by rw [hK, ← pow_add]; congr 1; omega
  have hn2 : a * 2 ^ 298 = A * K := by
    rw [hA, hK, mul_assoc, ← pow_add]; congr 2; omega
  have hdiv : z.natAbs / 2 ^ (338 - c) = A / 2 ^ 40 := by
    rw [hn, hn2, hp2, Nat.mul_div_mul_right _ _ hKp]
  have hmod : z.natAbs % 2 ^ (338 - c) = A % 2 ^ 40 * K := by
    rw [hn, hn2, hp2, Nat.mul_mod_mul_right]
  have h1 : z.natAbs < 2 ^ (338 - c + 24) := by
    rw [hn, hn2, show 2 ^ (338 - c + 24) = 2 ^ 64 * K by rw [hK, ← pow_add]; congr 1; omega]
    exact Nat.mul_lt_mul_of_pos_right hhi hKp
  have h2 : 338 - c = 149 ∨ 2 ^ (338 - c + 23) ≤ z.natAbs := by
    right
    rw [hn, hn2, show 2 ^ (338 - c + 23) = 2 ^ 63 * K by rw [hK, ← pow_add]; congr 1; omega]
    exact Nat.mul_le_mul_right _ hlo
  set U := (if 2 ^ 40 < 2 * (A % 2 ^ 40) ∨ 2 * (A % 2 ^ 40) = 2 ^ 40 ∧ A / 2 ^ 40 % 2 = 1 then 1 else 0) with hU
  have hup : U = if 2 ^ (338 - c) < 2 * (z.natAbs % 2 ^ (338 - c)) ∨
      2 * (z.natAbs % 2 ^ (338 - c)) = 2 ^ (338 - c) ∧ z.natAbs / 2 ^ (338 - c) % 2 = 1 then 1 else 0 := by
    rw [hmod, hdiv, hp2, hU]
    have e1 : 2 ^ 40 * K < 2 * (A % 2 ^ 40 * K) ↔ 2 ^ 40 < 2 * (A % 2 ^ 40) := by
      rw [← mul_assoc]; exact Nat.mul_lt_mul_right hKp
    have e2 : 2 * (A % 2 ^ 40 * K) = 2 ^ 40 * K ↔ 2 * (A % 2 ^ 40) = 2 ^ 40 := by
      rw [← mul_assoc]; exact Nat.mul_left_inj (by omega)
    simp only [e1, e2]
  have R := F32.rounded_steps (z := z) (p := 338 - c) (up := U) (by omega) h1 h2 hup
  rw [hs, hdiv] at R
  have hq : A / 2 ^ 40 < 16777216 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have hU1 : U ≤ 1 := by rw [hU]; split_ifs <;> omega
  rw [min_small c _ _ hc hq hU1] at R; exact R

theorem round_zero : F32.Rounded ((0 : ℤ) * 2 ^ 298) (F32.pack false 0) := by
  have R := F32.rounded_steps (z := 0) (p := 149) (up := 0) le_rfl (by simp) (Or.inl rfl) (by simp)
  simpa using R

/-! ## The program, step by step -/

theorem ne0 (b : BitVec 64) : b ≠ 0 ↔ b.toNat ≠ 0 := by
  rw [ne_eq, ne_eq, BitVec.toNat_eq]; simp

theorem lb_shape (s : State 64) (k : ℕ) :
    let s' := lb.run 1 (s.setV 6 (BitVec.ofNat 64 k))
    s'.v 5 = (if Op.lt.run (s.v 5) (BitVec.ofNat 64 (2 ^ 63)) ≠ 0 then Op.shl.run (s.v 5) (BitVec.ofNat 64 1) else s.v 5) ∧
    s'.v 7 = (if Op.lt.run (s.v 5) (BitVec.ofNat 64 (2 ^ 63)) ≠ 0 then Op.add.run (s.v 7) (BitVec.ofNat 64 1) else s.v 7) := by
  intro s'; constructor <;> rfl

/-- the sixty-four rounds: A = a 2^c, and A ≥ 2^63 unless c = 64 -/
theorem loop_right (s : State 64) (a : ℕ) (h5 : (s.v 5).toNat = a) (h7 : (s.v 7).toNat = 0) :
    let s' := (Stm.loop 6 64 lb).run 1 s
    (s'.v 5).toNat = a * 2 ^ (s'.v 7).toNat ∧ (s'.v 7).toNat ≤ 64 ∧ (2 ^ 63 ≤ (s'.v 5).toNat ∨ (s'.v 7).toNat = 64) := by
  intro s'
  have key := RS.loop_inv 6 64 1 lb (fun k (s : State 64) => (s.v 5).toNat = a * 2 ^ (s.v 7).toNat ∧ (s.v 7).toNat ≤ k ∧
      (2 ^ 63 ≤ (s.v 5).toNat ∨ (s.v 7).toNat = k)) s
    ⟨by rw [h5, h7]; simp, by rw [h7], Or.inr h7⟩ (by
      intro k hk s ⟨a1, a2, a4⟩
      obtain ⟨b5, b7⟩ := lb_shape s k
      rw [b5, b7]
      have l63 : (BitVec.ofNat 64 (2 ^ 63)).toNat = 2 ^ 63 := RS.tn_lit (by norm_num)
      have hv := (s.v 5).isLt
      by_cases hc : (s.v 5).toNat < 2 ^ 63
      · have hc' : Op.lt.run (s.v 5) (BitVec.ofNat 64 (2 ^ 63)) ≠ 0 := (RS.lt_run _ _).2 (by rw [l63]; exact hc)
        rw [if_pos hc', if_pos hc']
        have e5 : (Op.shl.run (s.v 5) (BitVec.ofNat 64 1)).toNat = (s.v 5).toNat * 2 := by
          simp only [Op.run]; rw [RS.tn_lit (by norm_num), RS.tn_shl (by norm_num; omega)]; norm_num
        have e7 : (Op.add.run (s.v 7) (BitVec.ofNat 64 1)).toNat = (s.v 7).toNat + 1 := by
          simp only [Op.run]; rw [RS.tn_add (by rw [RS.tn_lit (by norm_num)]; omega), RS.tn_lit (by norm_num)]
        rw [e5, e7]
        have : (s.v 7).toNat = k := by omega
        refine ⟨by rw [a1, pow_succ]; ring, by omega, Or.inr (by omega)⟩
      · have hc' : ¬ Op.lt.run (s.v 5) (BitVec.ofNat 64 (2 ^ 63)) ≠ 0 := fun h => hc (by rw [← l63]; exact (RS.lt_run _ _).1 h)
        rw [if_neg hc', if_neg hc']
        exact ⟨a1, by omega, Or.inl (by omega)⟩)
  exact key

/-- the magnitude and the sign -/
def mag (u : ℕ) : ℕ := if 2 ^ 63 ≤ u then 2 ^ 64 - u else u

theorem pre_vals (lo hi : BitVec 32) :
    let s := pre.run 1 ((State.start.setV 0 (lo.setWidth 64)).setV 1 (hi.setWidth 64) : State 64)
    (s.v 3).toNat = uval lo hi / 2 ^ 63 ∧ (s.v 4).toNat = mag (uval lo hi) ∧ (s.v 5).toNat = mag (uval lo hi) ∧ (s.v 7).toNat = 0 := by
  intro s
  have hl := lo.isLt
  have hh := hi.isLt
  set X : BitVec 64 := hi.setWidth 64 <<< (BitVec.ofNat 64 32).toNat + lo.setWidth 64 with hXd
  have hX : X.toNat = uval lo hi := by
    have a1 : (hi.setWidth 64).toNat = hi.toNat := by rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
    have a2 : (lo.setWidth 64).toNat = lo.toNat := by rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
    have a3 : (hi.setWidth 64 <<< (BitVec.ofNat 64 32).toNat).toNat = hi.toNat * 2 ^ 32 := by
      rw [RS.tn_lit (by norm_num), RS.tn_shl (by rw [a1]; omega), a1]
    rw [hXd, RS.tn_add (by rw [a3, a2]; omega), a3, a2]; rfl
  have hu : uval lo hi < 2 ^ 64 := by unfold uval; omega
  have s3 : s.v 3 = X >>> (BitVec.ofNat 64 63).toNat := rfl
  have e3 : (s.v 3).toNat = uval lo hi / 2 ^ 63 := by rw [s3, RS.tn_shr, hX, RS.tn_lit (by norm_num)]
  have hm : (if X >>> (BitVec.ofNat 64 63).toNat ≠ 0 then BitVec.ofNat 64 0 - X else X).toNat = mag (uval lo hi) := by
    have hc : X >>> (BitVec.ofNat 64 63).toNat ≠ 0 ↔ 2 ^ 63 ≤ uval lo hi := by
      rw [ne0, ← s3, e3]; omega
    unfold mag
    split_ifs with h1 h2 h2
    · rw [BitVec.toNat_sub, RS.tn_lit (by norm_num), hX]; omega
    · exact absurd (hc.1 h1) h2
    · exact absurd (hc.2 h2) h1
    · exact hX
  have s4 : s.v 4 = (if X >>> (BitVec.ofNat 64 63).toNat ≠ 0 then BitVec.ofNat 64 0 - X else X) := rfl
  have s5 : s.v 5 = (if X >>> (BitVec.ofNat 64 63).toNat ≠ 0 then BitVec.ofNat 64 0 - X else X) := rfl
  have s7 : s.v 7 = BitVec.ofNat 64 0 := rfl
  exact ⟨e3, by rw [s4, hm], by rw [s5, hm], by rw [s7]; rfl⟩

theorem post_vals (s : State 64) (A c av sv : ℕ) (h5 : (s.v 5).toNat = A) (h7 : (s.v 7).toNat = c) (hc : c ≤ 189)
    (h4 : (s.v 4).toNat = av) (h3 : (s.v 3).toNat = sv) (hs : sv ≤ 1) :
    ((post.run 1 s).v 13).toNat =
      (if av ≠ 0 then (189 - c) * 8388608 + A / 2 ^ 40 +
        (if 2 ^ 39 < A % 2 ^ 40 then 1 else if A % 2 ^ 40 = 2 ^ 39 then A / 2 ^ 40 % 2 else 0) else 0) + sv * 2 ^ 31 := by
  have hA := (s.v 5).isLt
  rw [h5] at hA
  set T9 := Op.shr.run (s.v 5) (BitVec.ofNat 64 40) with hT9
  set T10 := Op.and.run (s.v 5) (BitVec.ofNat 64 (2 ^ 40 - 1)) with hT10
  set T11 := (if Op.lt.run (BitVec.ofNat 64 (2 ^ 39)) T10 ≠ 0 then BitVec.ofNat 64 1 else
    if Op.eq.run T10 (BitVec.ofNat 64 (2 ^ 39)) ≠ 0 then Op.and.run T9 (BitVec.ofNat 64 1) else BitVec.ofNat 64 0) with hT11
  set T12 := (if s.v 4 ≠ 0 then Op.add.run (Op.add.run (Op.shl.run (Op.sub.run (BitVec.ofNat 64 189) (s.v 7)) (BitVec.ofNat 64 23)) T9) T11
    else BitVec.ofNat 64 0) with hT12
  have shape : (post.run 1 s).v 13 = Op.add.run T12 (Op.shl.run (s.v 3) (BitVec.ofNat 64 31)) := rfl
  have t9 : T9.toNat = A / 2 ^ 40 := by
    rw [hT9]; simp only [Op.run]; rw [RS.tn_lit (by norm_num), RS.tn_shr, h5]
  have t10 : T10.toNat = A % 2 ^ 40 := by
    rw [hT10]; simp only [Op.run]; rw [RS.tn_mask _ 40 (by norm_num), h5]
  have hq : A / 2 ^ 40 < 16777216 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have t11 : T11.toNat = (if 2 ^ 39 < A % 2 ^ 40 then 1 else if A % 2 ^ 40 = 2 ^ 39 then A / 2 ^ 40 % 2 else 0) := by
    rw [hT11]
    have c1 : Op.lt.run (BitVec.ofNat 64 (2 ^ 39)) T10 ≠ 0 ↔ 2 ^ 39 < A % 2 ^ 40 := by
      rw [RS.lt_run, RS.tn_lit (by norm_num), t10]
    have c2 : Op.eq.run T10 (BitVec.ofNat 64 (2 ^ 39)) ≠ 0 ↔ A % 2 ^ 40 = 2 ^ 39 := by
      rw [RS.eq_run _ _ (by norm_num), t10]
    have a1 : (Op.and.run T9 (BitVec.ofNat 64 1)).toNat = A / 2 ^ 40 % 2 := by
      simp only [Op.run]; rw [show (BitVec.ofNat 64 1) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl, RS.tn_mask _ 1 (by norm_num), t9]; norm_num
    by_cases d1 : 2 ^ 39 < A % 2 ^ 40
    · rw [if_pos (c1.2 d1), if_pos d1]; rfl
    · rw [if_neg (fun h => d1 (c1.1 h)), if_neg d1]
      by_cases d2 : A % 2 ^ 40 = 2 ^ 39
      · rw [if_pos (c2.2 d2), if_pos d2, a1]
      · rw [if_neg (fun h => d2 (c2.1 h)), if_neg d2]; rfl
  have hU1 : (if 2 ^ 39 < A % 2 ^ 40 then 1 else if A % 2 ^ 40 = 2 ^ 39 then A / 2 ^ 40 % 2 else 0) ≤ 1 := by
    split_ifs <;> omega
  have t12 : T12.toNat = (if av ≠ 0 then (189 - c) * 8388608 + A / 2 ^ 40 +
      (if 2 ^ 39 < A % 2 ^ 40 then 1 else if A % 2 ^ 40 = 2 ^ 39 then A / 2 ^ 40 % 2 else 0) else 0) := by
    rw [hT12]
    by_cases d : av ≠ 0
    · have d' : s.v 4 ≠ 0 := by rw [ne0, h4]; exact d
      rw [if_pos d', if_pos d]
      have e1 : (Op.sub.run (BitVec.ofNat 64 189) (s.v 7)).toNat = 189 - c := by
        simp only [Op.run]; rw [RS.tn_sub (by rw [RS.tn_lit (by norm_num), h7]; omega), RS.tn_lit (by norm_num), h7]
      have hb : (189 - c) * 8388608 ≤ 189 * 8388608 := Nat.mul_le_mul_right _ (by omega)
      have e2 : (Op.shl.run (Op.sub.run (BitVec.ofNat 64 189) (s.v 7)) (BitVec.ofNat 64 23)).toNat = (189 - c) * 8388608 := by
        simp only [Op.run] at e1 ⊢; rw [RS.tn_lit (by norm_num), RS.tn_shl (by rw [e1]; norm_num; omega), e1]; norm_num
      simp only [Op.run] at e2 ⊢
      rw [RS.tn_add (by rw [RS.tn_add (by rw [e2, t9]; omega), e2, t9, t11]; omega), RS.tn_add (by rw [e2, t9]; omega), e2, t9, t11]
    · have d' : ¬ s.v 4 ≠ 0 := by rw [ne0, h4]; exact d
      rw [if_neg d', if_neg d]; rfl
  rw [shape]; simp only [Op.run]
  have e3 : (s.v 3 <<< (BitVec.ofNat 64 31).toNat).toNat = sv * 2 ^ 31 := by
    rw [RS.tn_lit (by norm_num), RS.tn_shl (by rw [h3]; omega), h3]
  have hb : (189 - c) * 8388608 ≤ 189 * 8388608 := Nat.mul_le_mul_right _ (by omega)
  have h12 : T12.toNat < 2 ^ 31 := by rw [t12]; split_ifs <;> omega
  rw [RS.tn_add (by rw [e3]; omega), e3]
  rw [t12]

theorem answer_eq (x y : ℕ → BitVec 32) : prog.answerW 64 32 x y 1 =
    ((post.run 1 ((Stm.loop 6 64 lb).run 1 (pre.run 1 ((State.start.setV 0 ((x 0).setWidth 64)).setV 1 ((y 0).setWidth 64) : State 64)))).v 13).setWidth 32 := rfl

/-- **int64 to fp32: the program meets the definition.** -/
theorem i64_right (x y : ℕ → BitVec 32) : I64Def (x 0) (y 0) (prog.answerW 64 32 x y 1) := by
  rw [answer_eq]
  set lo := x 0
  set hi := y 0
  set u := uval lo hi with hu_def
  have hu : u < 2 ^ 64 := by have := lo.isLt; have := hi.isLt; rw [hu_def]; unfold uval; omega
  obtain ⟨e3, e4, e5, e7⟩ := pre_vals lo hi
  set s1 := pre.run 1 ((State.start.setV 0 (lo.setWidth 64)).setV 1 (hi.setWidth 64) : State 64) with hs1
  obtain ⟨f5, f7, f8⟩ := loop_right s1 (mag u) e5 e7
  set s2 := (Stm.loop 6 64 lb).run 1 s1 with hs2
  have w3 : RS.wr (Stm.loop 6 64 lb) 3 = false := by decide
  have w4 : RS.wr (Stm.loop 6 64 lb) 4 = false := by decide
  have g3 : (s2.v 3).toNat = u / 2 ^ 63 := by rw [hs2, RS.run_other _ _ _ w3, e3]
  have g4 : (s2.v 4).toNat = mag u := by rw [hs2, RS.run_other _ _ _ w4, e4]
  set c := (s2.v 7).toNat with hc
  set A := (s2.v 5).toNat with hA
  have hAlt : A < 2 ^ 64 := (s2.v 5).isLt
  have hsv : u / 2 ^ 63 ≤ 1 := by omega
  have P := post_vals s2 A c (mag u) (u / 2 ^ 63) rfl rfl (by omega) g4 g3 hsv
  have hfin : ∀ n : ℕ, n < 2 ^ 32 → ∀ r : BitVec 64, r.toNat = n → (r.setWidth 32).toNat = n := by
    intro n hn r hr; rw [BitVec.toNat_setWidth, hr]; exact Nat.mod_eq_of_lt hn
  unfold I64Def
  by_cases ha : mag u = 0
  · -- zero
    have hu0 : u = 0 := by unfold mag at ha; split_ifs at ha <;> omega
    have hsz : sval lo hi = 0 := by unfold sval; rw [← hu_def, hu0]; simp
    rw [hsz]
    have hz : (((post.run 1 s2).v 13).setWidth 32) = F32.pack false 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [F32.toNat_pack _ (by norm_num), hfin 0 (by norm_num) _ (by rw [P, if_neg (by simpa using ha), hu0]; simp)]; simp
    rw [hz]; exact round_zero
  · -- a number other than zero
    have ha1 : 1 ≤ mag u := by omega
    have hc63 : 2 ^ 63 ≤ A := by
      rcases f8 with h | h
      · exact h
      · exfalso
        have : 2 ^ 64 ≤ mag u * 2 ^ c := by rw [h]; exact Nat.le_mul_of_pos_left _ (by omega)
        rw [← f5] at this; omega
    have hcl : c ≤ 63 := by
      by_contra h; push_neg at h
      have h1 : 2 ^ 64 ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ c ≤ mag u * 2 ^ c := Nat.le_mul_of_pos_left _ (by omega)
      rw [← f5] at h2; omega
    set sg := decide (2 ^ 63 ≤ u) with hsg
    have hsz : sval lo hi * 2 ^ 298 = (if sg then -((mag u : ℕ) : ℤ) else (mag u : ℤ)) * 2 ^ 298 := by
      unfold sval mag; rw [← hu_def, hsg]
      by_cases h : 2 ^ 63 ≤ u
      · simp only [h, if_true, decide_true]
        have : ((2 ^ 64 - u : ℕ) : ℤ) = 2 ^ 64 - (u : ℤ) := by omega
        rw [this]; ring
      · simp only [h, if_false, decide_false, Bool.false_eq_true]
    rw [hsz]
    have R := round_pos (mag u) c sg ha1 (by rw [← f5]; exact hc63) (by rw [← f5]; exact hAlt)
    rw [← f5, up_eq] at R
    convert R using 1
    apply BitVec.eq_of_toNat_eq
    have hq : A / 2 ^ 40 < 16777216 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
    have hb : (189 - c) * 8388608 ≤ 189 * 8388608 := Nat.mul_le_mul_right _ (by omega)
    have hU1 : (if 2 ^ 39 < A % 2 ^ 40 then 1 else if A % 2 ^ 40 = 2 ^ 39 then A / 2 ^ 40 % 2 else 0) ≤ 1 := by
      split_ifs <;> omega
    rw [F32.toNat_pack _ (by omega)]
    rw [BitVec.toNat_setWidth, P, if_pos ha]
    have hsgv : u / 2 ^ 63 = if sg then 1 else 0 := by rw [hsg]; split_ifs with h <;> simp at h <;> omega
    rw [hsgv]; split_ifs <;> omega

end One.G.IT
