import One.Decide
import One.Eval

/-!
# The end of the fast kernel in whole numbers

`endS` is a piece of program of the small language, the one from which the C function is made. It gets the 64 bits of the two ends and of the sum of the
absolute values in v_0, v_1, v_2, and leaves in v_4 the bf16 bits of the lower end and in v_3 whether they are the answer. `endS_right`: exactly `round16`
and `enough` of the theorem. No fp64 comparison, no table.
-/

set_option linter.all false
set_option maxRecDepth 8000

namespace One.Bits
open One

/-- round the fp64 number in v_s to bf16; b .. b+7 are free places, v_(b+7) is the number of the size -/
def rndS (s b : ℕ) : Stm :=
  .seq (.set b ((.var s >>' 52) &' 2047)) <|
  .seq (.set (b+1) (.sel (.var b) (.var b) 1)) <|
  .seq (.set (b+2) ((.var s &' 4503599627370495) +' .sel (.var b) 4503599627370496 0)) <|
  .seq (.set (b+3) (.sel (.var (b+1) <' 897) (.sel ((942 -' .var (b+1)) <' 63) (942 -' .var (b+1)) 63) 45)) <|
  .seq (.set (b+4) (.var (b+2) >>' .var (b+3))) <|
  .seq (.set (b+5) (2 *' (.var (b+2) &' ((1 <<' .var (b+3)) -' 1)))) <|
  .seq (.set (b+6) (.sel (.var (b+1) <' 897) 0 ((.var (b+1) -' 897) *' 128) +' (.var (b+4) +'
    (((1 <<' .var (b+3)) <' .var (b+5)) |' ((.var (b+5) =' (1 <<' .var (b+3))) &' (.var (b+4) &' 1)))))) <|
  .set (b+7) (.sel (32640 <' .var (b+6)) 32640 (.var (b+6)))

def endS : Stm :=
  .seq (rndS 0 6) <| .seq (rndS 1 14) <|
  .seq (.set 4 (.var 13 +' ((.var 0 >>' 63) <<' 15))) <|
  .seq (.set 5 (.var 21 +' ((.var 1 >>' 63) <<' 15))) <|
  .set 3 (.sel (.var 6 =' 2047) 0 (.sel (.var 14 =' 2047) 0 (.sel (.var 2 <<' 1) (.sel (.var 4 =' .var 5) (.sel (.var 13) 1 0) 0) 0)))

theorem lit64 (n : ℕ) (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := tn_lit n h

theorem sel_bit {α : Type*} (p : Prop) [Decidable p] (a b : α) : (if bit 64 (decide p) ≠ 0 then a else b) = if p then a else b := by
  by_cases h : p <;> simp [h, bit]

theorem sel_word {α : Type*} (x : BitVec 64) (a b : α) : (if x ≠ 0 then a else b) = if x.toNat ≠ 0 then a else b := by
  by_cases h : x.toNat ≠ 0
  · rw [if_pos h, if_pos ((ne_zero_iff x).2 h)]
  · rw [if_neg h, if_neg fun q => h ((ne_zero_iff x).1 q)]

theorem bit_nat (p : Prop) [Decidable p] : (bit 64 (decide p)).toNat = if p then 1 else 0 := by
  rw [tn_bit (by norm_num)]; by_cases h : p <;> simp [h]

theorem dexp_range (u : ℕ) : 1 ≤ dexp u ∧ dexp u ≤ 2047 := by unfold dexp; omega
theorem move_range (u : ℕ) : move u ≤ 63 := by unfold move; split_ifs <;> omega

/-- **The steps in words are `index`.** -/
theorem rndS_run (N s b : ℕ) (hs : s < b) (t : State 64) (u : ℕ) (hu : (t.v s).toNat = u) :
    ∃ t' : State 64, (rndS s b).run N t = t' ∧ (∀ j, j < b ∨ b + 7 < j → t'.v j = t.v j) ∧ (t'.v b).toNat = u / 2 ^ 52 % 2 ^ 11 ∧ (t'.v (b + 7)).toNat = index u := by
  have D := dexp_range u; have P := move_range u; have M := dman_lt u
  have m11 : ∀ x : BitVec 64, (x &&& BitVec.ofNat 64 2047).toNat = x.toNat % 2 ^ 11 := fun x => tn_mask x 11
  have m52 : ∀ x : BitVec 64, (x &&& BitVec.ofNat 64 4503599627370495).toNat = x.toNat % 2 ^ 52 := fun x => tn_mask x 52
  have m1 : ∀ x : BitVec 64, (x &&& BitVec.ofNat 64 1).toNat = x.toNat % 2 ^ 1 := fun x => tn_mask x 1
  unfold rndS; simp only [run_seq]
  obtain ⟨s1, e1, v1, o1, _⟩ := run_set N b ((.var s >>' 52) &' 2047) t
  have v1' : (s1.v b).toNat = u / 2 ^ 52 % 2 ^ 11 := by
    rw [v1]; show ((t.v s >>> (BitVec.ofNat 64 52).toNat) &&& BitVec.ofNat 64 2047).toNat = _
    rw [m11, tn_shr, lit64 52 (by norm_num), hu]
  rw [e1]
  obtain ⟨s2, e2, v2, o2, _⟩ := run_set N (b+1) (.sel (.var b) (.var b) 1) s1
  have v2' : (s2.v (b+1)).toNat = dexp u := by
    rw [v2]; show (if s1.v b ≠ 0 then s1.v b else BitVec.ofNat 64 1).toNat = _
    rw [tn_ite, v1', lit64 1 (by norm_num)]; unfold dexp; split_ifs <;> omega
  rw [e2]
  obtain ⟨s3, e3, v3, o3, _⟩ := run_set N (b+2) ((.var s &' 4503599627370495) +' .sel (.var b) 4503599627370496 0) s2
  have v3' : (s3.v (b+2)).toNat = dman u := by
    rw [v3]; show ((s2.v s &&& BitVec.ofNat 64 4503599627370495) + (if s2.v b ≠ 0 then BitVec.ofNat 64 4503599627370496 else BitVec.ofNat 64 0)).toNat = _
    rw [BitVec.toNat_add, m52, tn_ite, o2 s (by omega), o1 s (by omega), hu, o2 b (by omega), v1', lit64 4503599627370496 (by norm_num), lit64 0 (by norm_num)]
    unfold dman; split_ifs <;> omega
  rw [e3]
  obtain ⟨s4, e4, v4, o4, _⟩ := run_set N (b+3) (.sel (.var (b+1) <' 897) (.sel ((942 -' .var (b+1)) <' 63) (942 -' .var (b+1)) 63) 45) s3
  have g3 : (s3.v (b+1)).toNat = dexp u := by rw [o3 _ (by omega), v2']
  have v4' : (s4.v (b+3)).toNat = move u := by
    rw [v4]; show (if bit 64 (decide ((s3.v (b+1)).toNat < (BitVec.ofNat 64 897).toNat)) ≠ 0 then
      (if bit 64 (decide ((BitVec.ofNat 64 942 - s3.v (b+1)).toNat < (BitVec.ofNat 64 63).toNat)) ≠ 0 then BitVec.ofNat 64 942 - s3.v (b+1) else BitVec.ofNat 64 63)
      else BitVec.ofNat 64 45).toNat = _
    rw [sel_bit, sel_bit, g3, lit64 897 (by norm_num), lit64 63 (by norm_num)]
    unfold move
    by_cases h : dexp u < 897
    · have q : (BitVec.ofNat 64 942 - s3.v (b+1)).toNat = 942 - dexp u := by
        rw [tn_sub (by rw [g3, lit64 942 (by norm_num)]; omega), g3, lit64 942 (by norm_num)]
      rw [if_pos h, if_neg (show ¬ 897 ≤ dexp u by omega), q]
      by_cases h2 : 942 - dexp u < 63
      · rw [if_pos h2, q]; omega
      · rw [if_neg h2, lit64 63 (by norm_num)]; omega
    · rw [if_neg h, if_pos (show 897 ≤ dexp u by omega)]; exact lit64 45 (by norm_num)
  rw [e4]
  obtain ⟨s5, e5, v5, o5, _⟩ := run_set N (b+4) (.var (b+2) >>' .var (b+3)) s4
  have v5' : (s5.v (b+4)).toNat = dman u / 2 ^ move u := by
    rw [v5]; show (s4.v (b+2) >>> (s4.v (b+3)).toNat).toNat = _
    rw [tn_shr, o4 _ (by omega), v3', v4']
  rw [e5]
  have r0 : dman u % 2 ^ move u ≤ dman u := Nat.mod_le _ _
  obtain ⟨s6, e6, v6, o6, _⟩ := run_set N (b+5) (2 *' (.var (b+2) &' ((1 <<' .var (b+3)) -' 1))) s5
  have v6' : (s6.v (b+5)).toNat = 2 * (dman u % 2 ^ move u) := by
    rw [v6]; show (BitVec.ofNat 64 2 * (s5.v (b+2) &&& ((BitVec.ofNat 64 1 <<< (s5.v (b+3)).toNat) - BitVec.ofNat 64 1))).toNat = _
    rw [run_mask (by norm_num), BitVec.toNat_mul, tn_mask, o5 (b+2) (by omega), o4 (b+2) (by omega), v3', o5 (b+3) (by omega), v4', lit64 2 (by norm_num)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [e6]
  have p1 : 1 ≤ 2 ^ move u := Nat.one_le_two_pow
  have p2 : 2 ^ move u ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) P
  have q0 : dman u / 2 ^ move u ≤ dman u := Nat.div_le_self _ _
  obtain ⟨s7, e7, v7, o7, _⟩ := run_set N (b+6) (.sel (.var (b+1) <' 897) 0 ((.var (b+1) -' 897) *' 128) +' (.var (b+4) +'
    (((1 <<' .var (b+3)) <' .var (b+5)) |' ((.var (b+5) =' (1 <<' .var (b+3))) &' (.var (b+4) &' 1))))) s6
  have g1 : (s6.v (b+1)).toNat = dexp u := by rw [o6 _ (by omega), o5 _ (by omega), o4 _ (by omega), g3]
  have g4 : (s6.v (b+4)).toNat = dman u / 2 ^ move u := by rw [o6 _ (by omega), v5']
  have one : (BitVec.ofNat 64 1 <<< (s6.v (b+3)).toNat).toNat = 2 ^ move u := by
    rw [tn_shl, o6 _ (by omega), o5 _ (by omega), v4', lit64 1 (by norm_num), one_mul]; exact Nat.mod_eq_of_lt (by omega)
  have v7' : (s7.v (b+6)).toNat = (dexp u - 897) * 128 + dman u / 2 ^ move u +
      if 2 ^ move u < 2 * (dman u % 2 ^ move u) ∨ 2 * (dman u % 2 ^ move u) = 2 ^ move u ∧ dman u / 2 ^ move u % 2 = 1 then 1 else 0 := by
    rw [v7]; show ((if bit 64 (decide ((s6.v (b+1)).toNat < (BitVec.ofNat 64 897).toNat)) ≠ 0 then BitVec.ofNat 64 0 else (s6.v (b+1) - BitVec.ofNat 64 897) * BitVec.ofNat 64 128) +
      (s6.v (b+4) + (bit 64 (decide ((BitVec.ofNat 64 1 <<< (s6.v (b+3)).toNat).toNat < (s6.v (b+5)).toNat)) |||
        (bit 64 (decide (s6.v (b+5) = BitVec.ofNat 64 1 <<< (s6.v (b+3)).toNat)) &&& (s6.v (b+4) &&& BitVec.ofNat 64 1))))).toNat = _
    have a : (if bit 64 (decide ((s6.v (b+1)).toNat < (BitVec.ofNat 64 897).toNat)) ≠ 0 then BitVec.ofNat 64 0 else (s6.v (b+1) - BitVec.ofNat 64 897) * BitVec.ofNat 64 128).toNat = (dexp u - 897) * 128 := by
      rw [sel_bit, g1, lit64 897 (by norm_num)]
      by_cases h : dexp u < 897
      · rw [if_pos h, lit64 0 (by norm_num)]; omega
      · rw [if_neg h, BitVec.toNat_mul, tn_sub (by rw [g1, lit64 897 (by norm_num)]; omega), g1, lit64 897 (by norm_num), lit64 128 (by norm_num)]
        exact Nat.mod_eq_of_lt (by omega)
    have c : (bit 64 (decide ((BitVec.ofNat 64 1 <<< (s6.v (b+3)).toNat).toNat < (s6.v (b+5)).toNat)) |||
        (bit 64 (decide (s6.v (b+5) = BitVec.ofNat 64 1 <<< (s6.v (b+3)).toNat)) &&& (s6.v (b+4) &&& BitVec.ofNat 64 1))).toNat =
        if 2 ^ move u < 2 * (dman u % 2 ^ move u) ∨ 2 * (dman u % 2 ^ move u) = 2 ^ move u ∧ dman u / 2 ^ move u % 2 = 1 then 1 else 0 := by
      have eq : (s6.v (b+5) = BitVec.ofNat 64 1 <<< (s6.v (b+3)).toNat) ↔ 2 * (dman u % 2 ^ move u) = 2 ^ move u := by
        rw [← BitVec.toNat_inj, one, v6']
      rw [BitVec.toNat_or, BitVec.toNat_and, bit_nat, bit_nat, m1, one, v6', g4, pow_one]
      simp only [eq]
      rcases Nat.mod_two_eq_zero_or_one (dman u / 2 ^ move u) with q | q <;> rw [q] <;>
        by_cases h1 : 2 ^ move u < 2 * (dman u % 2 ^ move u) <;> by_cases h2 : 2 * (dman u % 2 ^ move u) = 2 ^ move u <;> simp [h1, h2]
    have c1 : (if 2 ^ move u < 2 * (dman u % 2 ^ move u) ∨ 2 * (dman u % 2 ^ move u) = 2 ^ move u ∧ dman u / 2 ^ move u % 2 = 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    rw [BitVec.toNat_add, BitVec.toNat_add, a, c, g4]
    generalize (if 2 ^ move u < 2 * (dman u % 2 ^ move u) ∨ 2 * (dman u % 2 ^ move u) = 2 ^ move u ∧ dman u / 2 ^ move u % 2 = 1 then 1 else 0) = w at c1 ⊢
    omega
  rw [e7]
  obtain ⟨s8, e8, v8, o8, _⟩ := run_set N (b+7) (.sel (32640 <' .var (b+6)) 32640 (.var (b+6))) s7
  have v8' : (s8.v (b+7)).toNat = index u := by
    rw [v8]; show (if bit 64 (decide ((BitVec.ofNat 64 32640).toNat < (s7.v (b+6)).toNat)) ≠ 0 then BitVec.ofNat 64 32640 else s7.v (b+6)).toNat = _
    rw [sel_bit, lit64 32640 (by norm_num)]
    have : index u = min (s7.v (b+6)).toNat 32640 := by rw [v7']; rfl
    rw [this]
    by_cases h : 32640 < (s7.v (b+6)).toNat
    · rw [if_pos h, lit64 32640 (by norm_num)]; omega
    · rw [if_neg h]; omega
  refine ⟨s8, e8, fun j hj => ?_, ?_, v8'⟩
  · rw [o8 j (by omega), o7 j (by omega), o6 j (by omega), o5 j (by omega), o4 j (by omega), o3 j (by omega), o2 j (by omega), o1 j (by omega)]
  · rw [o8 b (by omega), o7 b (by omega), o6 b (by omega), o5 b (by omega), o4 b (by omega), o3 b (by omega), o2 b (by omega), v1']

theorem index_le (u : ℕ) : index u ≤ 32640 := Nat.min_le_right _ _

theorem round16_nat {u : ℕ} (hu : u < 2 ^ 64) : (round16 u).toNat = index u + u / 2 ^ 63 * 2 ^ 15 := by
  have := index_le u
  unfold round16 dneg
  rw [toNat_pack _ (by omega)]
  by_cases h : 2 ^ 63 ≤ u
  · rw [decide_eq_true h]; simp only [if_true]; omega
  · rw [decide_eq_false h]; simp only [Bool.false_eq_true, if_false]; omega

/-- **The program piece decides as the theorem does, and rounds as the theorem does.** -/
theorem endS_right (N : ℕ) (t : State 64) :
    ((endS.run N t).v 3 ≠ 0 ↔ enough (t.v 0).toNat (t.v 1).toNat (t.v 2).toNat) ∧ ((endS.run N t).v 4).setWidth 16 = round16 (t.v 0).toNat := by
  have l0 := (t.v 0).isLt; have l1 := (t.v 1).isLt; have l2 := (t.v 2).isLt
  unfold endS; simp only [run_seq]
  obtain ⟨a, ea, oa, xa, ia⟩ := rndS_run N 0 6 (by norm_num) t _ rfl
  rw [ea]
  obtain ⟨b, eb, ob, xb, ib⟩ := rndS_run N 1 14 (by norm_num) a (t.v 1).toNat (by rw [oa 1 (by omega)])
  rw [eb]
  have pk : ∀ (s : State 64) (i j u : ℕ), u < 2 ^ 64 → (s.v i).toNat = index u → (s.v j).toNat = u →
      ((.var i +' ((.var j >>' 63) <<' 15) : Exp).run N s).toNat = (round16 u).toNat := by
    intro s i j u hu hi hj
    have := index_le u
    show (s.v i + ((s.v j >>> (BitVec.ofNat 64 63).toNat) <<< (BitVec.ofNat 64 15).toNat)).toNat = _
    rw [BitVec.toNat_add, tn_shl, tn_shr, hi, hj, lit64 63 (by norm_num), lit64 15 (by norm_num), round16_nat hu]
    have : u / 2 ^ 63 ≤ 1 := by omega
    omega
  obtain ⟨c, ec, vc, oc, _⟩ := run_set N 4 (.var 13 +' ((.var 0 >>' 63) <<' 15)) b
  have vc' : (c.v 4).toNat = (round16 (t.v 0).toNat).toNat := by
    rw [vc]; exact pk b 13 0 _ l0 (by rw [ob 13 (by omega)]; exact ia) (by rw [ob 0 (by omega), oa 0 (by omega)])
  rw [ec]
  obtain ⟨d, ed, vd, od, _⟩ := run_set N 5 (.var 21 +' ((.var 1 >>' 63) <<' 15)) c
  have vd' : (d.v 5).toNat = (round16 (t.v 1).toNat).toNat := by
    rw [vd]; exact pk c 21 1 _ l1 (by rw [oc 21 (by omega)]; exact ib) (by rw [oc 1 (by omega), ob 1 (by omega), oa 1 (by omega)])
  rw [ed]
  obtain ⟨e, ee, ve, oe, _⟩ := run_set N 3 (.sel (.var 6 =' 2047) 0 (.sel (.var 14 =' 2047) 0 (.sel (.var 2 <<' 1) (.sel (.var 4 =' .var 5) (.sel (.var 13) 1 0) 0) 0))) d
  rw [ee]
  constructor
  · have g6 : (d.v 6).toNat = (t.v 0).toNat / 2 ^ 52 % 2 ^ 11 := by rw [od 6 (by omega), oc 6 (by omega), ob 6 (by omega)]; exact xa
    have g14 : (d.v 14).toNat = (t.v 1).toNat / 2 ^ 52 % 2 ^ 11 := by rw [od 14 (by omega), oc 14 (by omega)]; exact xb
    have g2 : (d.v 2).toNat = (t.v 2).toNat := by rw [od 2 (by omega), oc 2 (by omega), ob 2 (by omega), oa 2 (by omega)]
    have g4 : (d.v 4).toNat = (round16 (t.v 0).toNat).toNat := by rw [od 4 (by omega), vc']
    have g13 : (d.v 13).toNat = index (t.v 0).toNat := by rw [od 13 (by omega), oc 13 (by omega), ob 13 (by omega)]; exact ia
    have k : ∀ x : BitVec 64, x = BitVec.ofNat 64 2047 ↔ x.toNat = 2047 := fun x => by rw [← BitVec.toNat_inj, lit64 2047 (by norm_num)]
    have k2 : (d.v 2 <<< (BitVec.ofNat 64 1).toNat).toNat ≠ 0 ↔ (t.v 2).toNat % 2 ^ 63 ≠ 0 := by
      rw [tn_shl, lit64 1 (by norm_num), g2]; omega
    have k3 : d.v 4 = d.v 5 ↔ round16 (t.v 0).toNat = round16 (t.v 1).toNat := by rw [← BitVec.toNat_inj, g4, vd', BitVec.toNat_inj]
    have z : ¬ (BitVec.ofNat 64 0 ≠ (0 : BitVec 64)) := by decide
    have w : BitVec.ofNat 64 1 ≠ (0 : BitVec 64) := by decide
    rw [ve]
    show (if bit 64 (decide (d.v 6 = BitVec.ofNat 64 2047)) ≠ 0 then BitVec.ofNat 64 0 else if bit 64 (decide (d.v 14 = BitVec.ofNat 64 2047)) ≠ 0 then BitVec.ofNat 64 0 else
      if d.v 2 <<< (BitVec.ofNat 64 1).toNat ≠ 0 then (if bit 64 (decide (d.v 4 = d.v 5)) ≠ 0 then (if d.v 13 ≠ 0 then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) else BitVec.ofNat 64 0)
        else BitVec.ofNat 64 0) ≠ 0 ↔ _
    rw [sel_bit, sel_bit, sel_bit, sel_word, sel_word, g13]
    simp only [k, g6, g14, k2, k3]
    unfold enough dfin
    split_ifs <;> simp_all
  · apply BitVec.eq_of_toNat_eq
    rw [oe 4 (by omega), od 4 (by omega), BitVec.toNat_setWidth, vc']
    exact Nat.mod_eq_of_lt (round16 _).isLt

end One.Bits

#print axioms One.Bits.endS_right
