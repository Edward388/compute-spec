import One.WholeRight
import One.G.Pieces32
import One.G.CutG

/-! # After the last fp32 product: sign, digits, highest bit, the cut, -0 and the special answers (as `One.WholeRight`) -/

set_option linter.all false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000

namespace One.F32
open One

variable {W : ℕ}

theorem or_lowS {m S : ℕ} (h : m < 2 ^ S) (b : Bool) : m ||| b.toNat * 2 ^ S = m + if b then 2 ^ S else 0 := by
  have := Nat.two_pow_add_eq_or_of_lt h b.toNat
  rw [Nat.or_comm, mul_comm, ← this]; cases b <;> simp; omega

/-- what the format must satisfy -/
structure FmtOk (F : W32.Fmt) : Prop where
  f1 : 1 ≤ F.f
  f23 : F.f ≤ 23
  E1 : 1 ≤ F.E
  E : F.E ≤ 2 ^ 11

theorem fmt_facts {F : W32.Fmt} (hF : FmtOk F) : F.inf < 2 ^ F.S ∧ F.nan < 2 ^ 32 ∧ F.minf < 2 ^ 32 ∧ 2 ^ F.S < 2 ^ 32 ∧ F.S ≤ 31 := by
  have h1 := hF.f1; have h2 := hF.f23
  have a : F.inf < 2 ^ F.S := by
    unfold W32.Fmt.inf W32.Fmt.S; rw [pow_add]; have : 0 < 2 ^ F.f := by positivity
    nlinarith
  have b : 2 ^ F.S ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by unfold W32.Fmt.S; omega)
  have c : 2 ^ (F.f - 1) ≤ 2 ^ F.S := Nat.pow_le_pow_right (by norm_num) (by unfold W32.Fmt.S; omega)
  refine ⟨a, ?_, ?_, by omega, by unfold W32.Fmt.S; omega⟩
  · unfold W32.Fmt.nan; omega
  · unfold W32.Fmt.minf; omega

/-- the last part of the program, in numbers -/
theorem round_run (hW : 64 ≤ W) {F : W32.Fmt} (hF : FmtOk F) (N P : ℕ) (s : State W) {V l g at_ st p up : ℕ} {b n i j za zo : Bool}
    (h24 : (s.v 24).toNat = V) (h25 : (s.v 25).toNat = l) (h26 : (s.v 26).toNat = g) (h21 : (s.v 21).toNat = at_) (h20 : (s.v 20).toNat = st)
    (h15 : s.v 15 = ones W b) (h10 : (s.v 10).toNat = n.toNat) (h11 : (s.v 11).toNat = i.toNat) (h12 : (s.v 12).toNat = j.toNat)
    (h31 : (s.v 31).toNat = za.toNat) (h32 : (s.v 32).toNat = zo.toNat)
    (bl : l ≤ 2 ^ 12) (bg : g ≤ 2 ^ 12) (ba : at_ ≤ 2 ^ 12) (bP : P ≤ 2 ^ 12) (hV : V < 2 ^ (l + 1))
    (hp : p = if l + 1 < g + (F.f + 1) then g else l - F.f) (p1 : 1 ≤ p) (p2 : P ≤ p + at_)
    (hup : up = if V / 2 ^ (p - 1) % 2 = 1 ∧ (V / 2 ^ p % 2 = 1 ∨ V % 2 ^ (p - 1) ≠ 0 ∨ st ≠ 0) then 1 else 0) :
    (Whole.r.run N ((W32.round F P).run N s)).toNat =
      if n || i && j then F.nan else if i then F.inf else if j then F.minf
      else min ((p + at_ - P) * 2 ^ F.f + V / 2 ^ p + up) F.inf + if b || za && !zo then 2 ^ F.S else 0 := by
  have hM : 2 ^ 32 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hM64 : 2 ^ 64 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  have lit : ∀ n, n < 2 ^ 32 → (BitVec.ofNat W n).toNat = n := fun n h => tn_lit n (by omega)
  obtain ⟨fi, fn, fm, fS, fS31⟩ := fmt_facts hF
  have hf1 := hF.f1; have hf23 := hF.f23
  have f2 : 2 ^ F.f ≤ 2 ^ 23 := Nat.pow_le_pow_right (by norm_num) hf23
  have pb : p ≤ 2 ^ 12 := by split at hp <;> omega
  have p3 : l + 1 ≤ p + (F.f + 1) := by split at hp <;> omega
  have qb : V / 2 ^ p < 2 ^ (F.f + 1) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact lt_of_lt_of_le hV (Nat.pow_le_pow_right (by norm_num) (by omega))
  have qb' : V / 2 ^ p < 2 ^ 24 := lt_of_lt_of_le qb (Nat.pow_le_pow_right (by norm_num) (by omega))
  have ub : up ≤ 1 := by split at hup <;> omega
  unfold W32.round; simp only [run_seq]
  obtain ⟨s1, r1, v1, o1, w1⟩ := run_set N 27 (.sel ((Whole.lg +' 1) <' (Whole.g +' ((F.f + 1 : ℕ) : Exp))) Whole.g (Whole.lg -' (F.f : Exp))) s
  have v1' : (s1.v 27).toNat = p := by
    have a1 : (s.v 25 + BitVec.ofNat W 1).toNat = l + 1 := by rw [BitVec.toNat_add, h25, lit 1 (by norm_num)]; exact Nat.mod_eq_of_lt (by omega)
    have a2 : (s.v 26 + BitVec.ofNat W (F.f + 1)).toNat = g + (F.f + 1) := by rw [BitVec.toNat_add, h26, lit _ (by omega)]; exact Nat.mod_eq_of_lt (by omega)
    have c0 : (((Whole.lg +' 1) <' (Whole.g +' ((F.f + 1 : ℕ) : Exp)) : Exp).run N s).toNat = (decide (l + 1 < g + (F.f + 1))).toNat := by
      show (bit W (decide ((s.v 25 + BitVec.ofNat W 1).toNat < (s.v 26 + BitVec.ofNat W (F.f + 1)).toNat))).toNat = _
      rw [tn_bit (by omega), a1, a2]
    rw [v1, sel_num c0 (show (Exp.run N s Whole.g).toNat = g from h26) rfl, hp]
    by_cases h : l + 1 < g + (F.f + 1)
    · simp [h]
    · rw [if_neg (by simp [h]), if_neg h]
      show (s.v 25 - BitVec.ofNat W F.f).toNat = _
      rw [tn_sub (by rw [h25, lit _ (by omega)]; omega), h25, lit _ (by omega)]
  rw [r1]
  obtain ⟨s2, r2, v2, o2, w2⟩ := run_set N 28 (Whole.v >>' Whole.p) s1
  have v2' : (s2.v 28).toNat = V / 2 ^ p := by
    rw [v2]; simp only [Exp.run, Op.run, tn_shr]; rw [v1', o1 24 (by decide), h24]
  rw [r2]
  obtain ⟨s3, r3, v3, o3, w3⟩ := run_set N 29 (((Whole.v >>' (Whole.p -' 1)) &' 1) &' ((Whole.q &' 1) |' ((0 : Exp) <' ((Whole.v &' (((1 : Exp) <<' (Whole.p -' 1)) -' 1)) |' Whole.st)))) s2
  have v3' : (s3.v 29).toNat = up := by
    have c27 : (s2.v 27 - BitVec.ofNat W 1).toNat = p - 1 := by rw [tn_sub (by rw [o2 27 (by decide), v1', lit 1 (by norm_num)]; omega), o2 27 (by decide), v1', lit 1 (by norm_num)]
    have m1 : ∀ x : BitVec W, (x &&& BitVec.ofNat W 1).toNat = x.toNat % 2 := fun x => tn_mask x 1
    have cL : (((0 : Exp) <' ((Whole.v &' (((1 : Exp) <<' (Whole.p -' 1)) -' 1)) |' Whole.st)).run N s2).toNat = (decide (0 < V % 2 ^ (p - 1) ||| st)).toNat := by
      show (bit W (decide ((BitVec.ofNat W 0).toNat < ((s2.v 24 &&& ((BitVec.ofNat W 1 <<< (s2.v 27 - BitVec.ofNat W 1).toNat) - BitVec.ofNat W 1)) ||| s2.v 20).toNat))).toNat = _
      rw [tn_bit (by omega), c27, BitVec.toNat_or]
      have a1 : (s2.v 24 &&& ((BitVec.ofNat W 1 <<< (p - 1)) - BitVec.ofNat W 1)).toNat = V % 2 ^ (p - 1) := by
        rw [show (BitVec.ofNat W 1 <<< (p - 1)) - BitVec.ofNat W 1 = BitVec.ofNat W (2 ^ (p - 1) - 1) from run_mask (by omega) _, tn_mask, o2 24 (by decide), o1 24 (by decide), h24]
      rw [a1, o2 20 (by decide), o1 20 (by decide), h20, lit 0 (by norm_num)]
    rw [v3]
    show (((s2.v 24 >>> (s2.v 27 - BitVec.ofNat W 1).toNat) &&& BitVec.ofNat W 1) &&& ((s2.v 28 &&& BitVec.ofNat W 1) ||| Exp.run N s2 ((0 : Exp) <' ((Whole.v &' (((1 : Exp) <<' (Whole.p -' 1)) -' 1)) |' Whole.st)))).toNat = _
    rw [BitVec.toNat_and, m1, tn_shr, c27, BitVec.toNat_or, m1, v2', cL, o2 24 (by decide), o1 24 (by decide), h24, hup]
    have e1 : (0 < V % 2 ^ (p - 1) ||| st) ↔ (V % 2 ^ (p - 1) ≠ 0 ∨ st ≠ 0) := by
      rw [Nat.pos_iff_ne_zero, ne_eq, Nat.or_eq_zero_iff]; tauto
    have e0 : decide (0 < V % 2 ^ (p - 1) ||| st) = decide (V % 2 ^ (p - 1) ≠ 0 ∨ st ≠ 0) := decide_eq_decide.2 e1
    rw [e0]
    have e2 := Nat.mod_two_eq_zero_or_one (V / 2 ^ (p - 1)); have e3 := Nat.mod_two_eq_zero_or_one (V / 2 ^ p)
    by_cases e4 : V % 2 ^ (p - 1) ≠ 0 ∨ st ≠ 0 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3 <;> simp [e2, e3, e4]
  rw [r3]
  obtain ⟨s4, r4, v4, o4, w4⟩ := run_set N 30 (((((Whole.p +' Whole.at') -' (P : Exp)) <<' (F.f : Exp)) +' Whole.q) +' Whole.u) s3
  set M := (p + at_ - P) * 2 ^ F.f + V / 2 ^ p + up with hMdef
  have hMb : (p + at_ - P) * 2 ^ F.f < 2 ^ 37 := by
    calc (p + at_ - P) * 2 ^ F.f ≤ 2 ^ 13 * 2 ^ 23 := Nat.mul_le_mul (by omega) f2
      _ < _ := by norm_num
  have v4' : (s4.v 30).toNat = M := by
    have c1 : (s3.v 27 + s3.v 21).toNat = p + at_ := by
      rw [BitVec.toNat_add, o3 27 (by decide), o2 27 (by decide), v1', o3 21 (by decide), o2 21 (by decide), o1 21 (by decide), h21]; exact Nat.mod_eq_of_lt (by omega)
    have c2 : (s3.v 27 + s3.v 21 - BitVec.ofNat W P).toNat = p + at_ - P := by rw [tn_sub (by rw [c1, lit P (by omega)]; exact p2), c1, lit P (by omega)]
    rw [v4]; simp only [Exp.run, Op.run, run_num]
    rw [BitVec.toNat_add, BitVec.toNat_add, tn_shl, c2, lit _ (show F.f < 2 ^ 32 by omega), o3 28 (by decide), v2', v3']
    rw [Nat.mod_eq_of_lt (show (p + at_ - P) * 2 ^ F.f < 2 ^ W by omega), Nat.mod_eq_of_lt (show (p + at_ - P) * 2 ^ F.f + V / 2 ^ p < 2 ^ W by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [r4]
  obtain ⟨s5, r5, v5, o5, w5⟩ := run_set N 30 ((.sel (Whole.r <' (F.inf : Exp)) Whole.r (F.inf : Exp)) |' ((Whole.ng &' 1) <<' (F.S : Exp))) s4
  have v5' : (s5.v 30).toNat = min M F.inf + if b then 2 ^ F.S else 0 := by
    have c0 : ((Whole.r <' (F.inf : Exp) : Exp).run N s4).toNat = (decide (M < F.inf)).toNat := by
      show (bit W (decide ((s4.v 30).toNat < (BitVec.ofNat W F.inf).toNat))).toNat = _
      rw [tn_bit (by omega), v4', lit _ (by omega)]
    rw [v5]; show (Exp.run N s4 (.sel (Whole.r <' (F.inf : Exp)) Whole.r (F.inf : Exp)) ||| ((s4.v 15 &&& BitVec.ofNat W 1) <<< (BitVec.ofNat W F.S).toNat)).toNat = _
    rw [BitVec.toNat_or, sel_num c0 (show (Exp.run N s4 Whole.r).toNat = M from v4') (show (Exp.run N s4 (F.inf : Exp)).toNat = F.inf from lit _ (by omega)), tn_shl, o4 15 (by decide), o3 15 (by decide), o2 15 (by decide), o1 15 (by decide), h15, ones_low (by omega), lit _ (show F.S < 2 ^ 32 by omega)]
    rw [Nat.mod_eq_of_lt (show b.toNat * 2 ^ F.S < 2 ^ W by cases b <;> simp <;> omega)]
    have : (if (decide (M < F.inf)).toNat ≠ 0 then M else F.inf) = min M F.inf := by
      by_cases h : M < F.inf
      · simp [h, min_eq_left h.le]
      · simp [h, min_eq_right (not_lt.1 h)]
    rw [this]; exact or_lowS (lt_of_le_of_lt (min_le_right _ _) fi) b
  rw [r5]
  obtain ⟨s5', r5', v5'', o5', w5'⟩ := run_set N 30 (.sel (W32.any &' (W32.other ^' 1)) (Whole.r |' ((2 ^ F.S : ℕ) : Exp)) Whole.r) s5
  have f' : ∀ k, k ≠ 27 → k ≠ 28 → k ≠ 29 → k ≠ 30 → s5.v k = s.v k := fun k a1 a2 a3 a4 => by rw [o5 k a4, o4 k a4, o3 k a3, o2 k a2, o1 k a1]
  have v6' : (s5'.v 30).toNat = min M F.inf + if b || za && !zo then 2 ^ F.S else 0 := by
    have c0 : ((W32.any &' (W32.other ^' 1) : Exp).run N s5).toNat = (za && !zo).toNat := by
      show (s5.v 31 &&& (s5.v 32 ^^^ BitVec.ofNat W 1)).toNat = _
      rw [BitVec.toNat_and, BitVec.toNat_xor, f' 31 (by decide) (by decide) (by decide) (by decide), f' 32 (by decide) (by decide) (by decide) (by decide), h31, h32, lit 1 (by norm_num)]
      cases za <;> cases zo <;> rfl
    have c1 : ((Whole.r |' ((2 ^ F.S : ℕ) : Exp) : Exp).run N s5).toNat = min M F.inf + 2 ^ F.S := by
      show (s5.v 30 ||| BitVec.ofNat W (2 ^ F.S)).toNat = _
      rw [BitVec.toNat_or, v5', lit _ fS]
      have hm := lt_of_le_of_lt (min_le_right M F.inf) fi
      have e1 : min M F.inf + (if b then 2 ^ F.S else 0) = min M F.inf ||| b.toNat * 2 ^ F.S := (or_lowS hm b).symm
      have e2 : min M F.inf + 2 ^ F.S = min M F.inf ||| true.toNat * 2 ^ F.S := by rw [or_lowS hm true]; simp
      rw [e1, e2, Nat.or_assoc]; congr 1; cases b <;> simp
    rw [v5'', sel_num c0 c1 (show (Exp.run N s5 Whole.r).toNat = _ from v5')]
    cases za <;> cases zo <;> cases b <;> simp
  rw [r5']
  obtain ⟨s6, r6, v6, o6, w6⟩ := run_set N 30 (.sel (Whole.nan |' (Whole.pinf &' Whole.ninf)) (F.nan : Exp) (.sel Whole.pinf (F.inf : Exp) (.sel Whole.ninf (F.minf : Exp) Whole.r))) s5'
  rw [r6]; show (s6.v 30).toNat = _
  have f : ∀ k, k < 15 → s5'.v k = s.v k := fun k hk => by rw [o5' k (by omega), f' k (by omega) (by omega) (by omega) (by omega)]
  have c0 : ((Whole.nan |' (Whole.pinf &' Whole.ninf) : Exp).run N s5').toNat = n.toNat ||| (i.toNat &&& j.toNat) := by
    show (s5'.v 10 ||| (s5'.v 11 &&& s5'.v 12)).toNat = _
    rw [BitVec.toNat_or, BitVec.toNat_and, f 10 (by decide), f 11 (by decide), f 12 (by decide), h10, h11, h12]
  have c1 : (Exp.run N s5' Whole.pinf).toNat = i.toNat := by show (s5'.v 11).toNat = _; rw [f 11 (by decide), h11]
  have c2 : (Exp.run N s5' Whole.ninf).toNat = j.toNat := by show (s5'.v 12).toNat = _; rw [f 12 (by decide), h12]
  have c3 : (Exp.run N s5' Whole.r).toNat = min M F.inf + if b || za && !zo then 2 ^ F.S else 0 := v6'
  have n1 : (Exp.run N s5' (F.nan : Exp)).toNat = F.nan := lit _ fn
  have n2 : (Exp.run N s5' (F.inf : Exp)).toNat = F.inf := lit _ (by omega)
  have n3 : (Exp.run N s5' (F.minf : Exp)).toNat = F.minf := lit _ fm
  rw [v6, sel_num c0 n1 (sel_num c1 n2 (sel_num c2 n3 c3))]
  cases n <;> cases i <;> cases j <;> simp

end One.F32
