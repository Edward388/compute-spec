import One.G.MeanWalk
import One.G.MeanMath

/-!
# The mean program after the last number: the three roundings

`stageA_run`, `stageB_run`, `stageC_run`: what each part leaves, ending in the cuts of `MeanMath`.
Which variables each part writes holds always; what it computes holds under the conditions named.
-/

set_option linter.all false
set_option exponentiation.threshold 3000
set_option maxRecDepth 100000

namespace One.G.MN
open One

/-! ## values of expressions as natural numbers -/

section ev
variable {N : ℕ} {s : State 64} {a b : Exp} {A C : ℕ}

theorem ev_var (i : ℕ) : ((v i).run N s).toNat = (s.v i).toNat := rfl
theorem ev_lit (n : ℕ) (h : n < 2 ^ 64) : ((l n).run N s).toNat = n := by
  show (BitVec.ofNat 64 n).toNat = n; exact One.tn_lit n h
theorem ev_add (ha : (a.run N s).toNat = A) (hb : (b.run N s).toNat = C) (h : A + C < 2 ^ 64) : ((B .add a b).run N s).toNat = A + C := by
  show (a.run N s + b.run N s).toNat = _; rw [BitVec.toNat_add, ha, hb]; exact Nat.mod_eq_of_lt h
theorem ev_sub (ha : (a.run N s).toNat = A) (hb : (b.run N s).toNat = C) (h : C ≤ A) : ((B .sub a b).run N s).toNat = A - C := by
  show (a.run N s - b.run N s).toNat = _; rw [One.tn_sub (by rw [ha, hb]; exact h), ha, hb]
theorem ev_mul (ha : (a.run N s).toNat = A) (hb : (b.run N s).toNat = C) (h : A * C < 2 ^ 64) : ((B .mul a b).run N s).toNat = A * C := by
  show (a.run N s * b.run N s).toNat = _; rw [BitVec.toNat_mul, ha, hb]; exact Nat.mod_eq_of_lt h
theorem ev_shl (ha : (a.run N s).toNat = A) (hb : (b.run N s).toNat = C) (h : A * 2 ^ C < 2 ^ 64) : ((B .shl a b).run N s).toNat = A * 2 ^ C := by
  show (a.run N s <<< (b.run N s).toNat).toNat = _; rw [One.tn_shl, ha, hb]; exact Nat.mod_eq_of_lt h
theorem ev_shr (ha : (a.run N s).toNat = A) (hb : (b.run N s).toNat = C) : ((B .shr a b).run N s).toNat = A / 2 ^ C := by
  show (a.run N s >>> (b.run N s).toNat).toNat = _; rw [One.tn_shr, ha, hb]
theorem ev_or (ha : (a.run N s).toNat = A) (hb : (b.run N s).toNat = C) : ((B .or a b).run N s).toNat = A ||| C := by
  show (a.run N s ||| b.run N s).toNat = _; rw [BitVec.toNat_or, ha, hb]
theorem ev_and (ha : (a.run N s).toNat = A) (hb : (b.run N s).toNat = C) : ((B .and a b).run N s).toNat = A &&& C := by
  show (a.run N s &&& b.run N s).toNat = _; rw [BitVec.toNat_and, ha, hb]
theorem ev_div (ha : (a.run N s).toNat = A) (hb : (b.run N s).toNat = C) : ((B .div a b).run N s).toNat = A / C := by
  show (a.run N s / b.run N s).toNat = _; rw [BitVec.toNat_udiv, ha, hb]
theorem ev_mod (ha : (a.run N s).toNat = A) (hb : (b.run N s).toNat = C) : ((B .mod a b).run N s).toNat = A % C := by
  show (a.run N s % b.run N s).toNat = _; rw [BitVec.toNat_umod, ha, hb]
theorem ev_lt (ha : (a.run N s).toNat = A) (hb : (b.run N s).toNat = C) : ((B .lt a b).run N s).toNat = (decide (A < C)).toNat := by
  show (bit 64 (decide ((a.run N s).toNat < (b.run N s).toNat))).toNat = _; rw [One.tn_bit (by norm_num), ha, hb]
theorem ev_eq (ha : (a.run N s).toNat = A) (hb : (b.run N s).toNat = C) : ((B .eq a b).run N s).toNat = (decide (A = C)).toNat := by
  show (bit 64 (decide (a.run N s = b.run N s))).toNat = _; rw [One.tn_bit (by norm_num)]; subst ha hb; simp only [BitVec.toNat_inj]
/-- `a & (2^k - 1)` -/
theorem ev_mask (ha : (a.run N s).toNat = A) (k : ℕ) : ((B .and a (l (2 ^ k - 1))).run N s).toNat = A % 2 ^ k := by
  show (a.run N s &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = _; rw [One.tn_mask, ha]
/-- `a & 1` -/
theorem ev_and1 (ha : (a.run N s).toNat = A) : ((B .and a (l 1)).run N s).toNat = A % 2 := by
  show (a.run N s &&& BitVec.ofNat 64 1).toNat = _
  have := One.tn_mask (a.run N s) 1; rw [show (2:ℕ) ^ 1 - 1 = 1 by norm_num, pow_one] at this; rw [this, ha]
/-- `a & ((1 << c) - 1)` with the shift made at run time -/
theorem ev_rmask (ha : (a.run N s).toNat = A) (hb : (b.run N s).toNat = C) : ((B .and a (B .sub (B .shl (l 1) b) (l 1))).run N s).toNat = A % 2 ^ C := by
  show (a.run N s &&& ((BitVec.ofNat 64 1 <<< (b.run N s).toNat) - BitVec.ofNat 64 1)).toNat = _
  rw [One.run_mask (by norm_num), One.tn_mask, ha, hb]

end ev

theorem upc (a b c d : ℕ) (ha : a < 2) (hb : b < 2) :
    a &&& ((b ||| (decide (0 < c)).toNat) ||| (decide (0 < d)).toNat) = if a = 1 ∧ (b = 1 ∨ c ≠ 0 ∨ d ≠ 0) then 1 else 0 := by
  have ec : (decide (0 < c)).toNat = if c ≠ 0 then 1 else 0 := by by_cases h : c = 0 <;> simp [h, Nat.pos_iff_ne_zero]
  have ed : (decide (0 < d)).toNat = if d ≠ 0 then 1 else 0 := by by_cases h : d = 0 <;> simp [h, Nat.pos_iff_ne_zero]
  rw [ec, ed]
  interval_cases a <;> interval_cases b <;> by_cases hc : c = 0 <;> by_cases hd : d = 0 <;> simp [hc, hd] <;> decide

/-- **the bit that rounds up** -/
theorem ev_up {N : ℕ} {s : State 64} {V p st : Exp} {Vn P S : ℕ} (hV : (V.run N s).toNat = Vn) (hp : (p.run N s).toNat = P) (hs : (st.run N s).toNat = S) (hP : 1 ≤ P) :
    ((up V p st).run N s).toNat = if Vn / 2 ^ (P - 1) % 2 = 1 ∧ (Vn / 2 ^ P % 2 = 1 ∨ Vn % 2 ^ (P - 1) ≠ 0 ∨ S ≠ 0) then 1 else 0 := by
  have h1 : ((B .sub p (l 1)).run N s).toNat = P - 1 := ev_sub hp (ev_lit 1 (by norm_num)) hP
  have x1 : ((B .and (B .shr V (B .sub p (l 1))) (l 1)).run N s).toNat = Vn / 2 ^ (P - 1) % 2 := ev_and1 (ev_shr hV h1)
  have x2 : ((B .and (B .shr V p) (l 1)).run N s).toNat = Vn / 2 ^ P % 2 := ev_and1 (ev_shr hV hp)
  have x3 : ((B .lt (l 0) (B .and V (B .sub (B .shl (l 1) (B .sub p (l 1))) (l 1)))).run N s).toNat = (decide (0 < Vn % 2 ^ (P - 1))).toNat :=
    ev_lt (ev_lit 0 (by norm_num)) (ev_rmask hV h1)
  have x4 : ((B .lt (l 0) st).run N s).toNat = (decide (0 < S)).toNat := ev_lt (ev_lit 0 (by norm_num)) hs
  unfold up
  rw [ev_and x1 (ev_or (ev_or x2 x3) x4), upc _ _ _ _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))]

theorem or_top {b k : ℕ} (hb : b < 2 ^ k) : b ||| 2 ^ k = b + 2 ^ k := by
  have := or_low (a := 1) hb; rw [one_mul] at this; rw [Nat.lor_comm, this, add_comm]

/-! ## the first part: the exact sum to fp64 -/

theorem stageA_run (N : ℕ) (s : State 64) (hhi : (s.v 18).toNat < 2 ^ 32) :
    ∃ s', stageA.run N s = s' ∧ s'.w = s.w ∧ (∀ j, j ≠ 20 → j ≠ 24 → j ≠ 25 → j ≠ 35 → j ≠ 37 → s'.v j = s.v j) ∧
    ∀ (D r : ℕ), (s.v 18).toNat ≠ 0 →
      D * 2 ^ 64 = ((s.v 18).toNat * 2 ^ 64 + (s.v 19).toNat * 2 ^ 32 + (s.v 33).toNat) * 2 ^ (32 * (s.v 21).toNat) + r →
      r < 2 ^ (32 * (s.v 21).toNat) → ((s.v 20).toNat = 0 ↔ r = 0) → (s.v 19).toNat < 2 ^ 32 → (s.v 33).toNat < 2 ^ 32 → (s.v 21).toNat ≤ 18 →
      (∀ z : ℤ, z.natAbs = D * 2 ^ 776 → F64.Rounded z (F64.pack (decide (z < 0)) (s'.v 37).toNat)) ∧
      724 * 2 ^ 52 ≤ (s'.v 37).toNat ∧ (s'.v 37).toNat < 1400 * 2 ^ 52 := by
  unfold stageA; simp only [sq, run_seq]
  obtain ⟨s1, r1, v1, o1, w1⟩ := One.run_set N 24 (v 18) s
  rw [r1]
  obtain ⟨s2, r2, v2, o2, w2⟩ := One.run_set N 25 (l 0) s1
  rw [r2]
  obtain ⟨s3, lg, r3, w3, o3, v3, l1, l2, l3⟩ := One.highest_run (by norm_num) N (s.v 18).toNat 5 s2 0 (by norm_num)
    (by rw [o2 24 (by decide), v1]; rfl) (by rw [v2]; exact ev_lit 0 (by norm_num)) (by norm_num) (Or.inl rfl) (by simpa using hhi)
  rw [r3]
  obtain ⟨s4, r4, v4, o4, w4⟩ := One.run_set N 35 (B .or (B .or (B .shl (v 18) (B .sub (l 63) (v 25))) (B .shl (v 19) (B .sub (l 31) (v 25)))) (B .shr (v 33) (B .add (v 25) (l 1)))) s3
  rw [r4]
  obtain ⟨s5, r5, v5, o5, w5⟩ := One.run_set N 20 (B .or (v 20) (B .and (v 33) (B .sub (B .shl (l 1) (B .add (v 25) (l 1))) (l 1)))) s4
  rw [r5]
  obtain ⟨s6, r6, v6, o6, w6⟩ := One.run_set N 37 (B .add (B .add (B .shl (B .add (B .add (v 25) (B .mul (v 21) (l 32))) (l 724)) (l 52)) (B .shr (v 35) (l 11))) (up (v 35) (l 11) (v 20))) s5
  have f3 : ∀ j, j ≠ 24 → j ≠ 25 → s3.v j = s.v j := fun j a b => by rw [o3 j b, o2 j b, o1 j a]
  refine ⟨s6, r6, by rw [w6, w5, w4, w3, w2, w1], fun j a b c d e => by rw [o6 j e, o5 j a, o4 j d, f3 j b c], ?_⟩
  intro D r hne e hr hst hlo hlo2 hat
  have g18 : ((v 18).run N s3).toNat = (s.v 18).toNat := by rw [ev_var, f3 18 (by decide) (by decide)]
  have g19 : ((v 19).run N s3).toNat = (s.v 19).toNat := by rw [ev_var, f3 19 (by decide) (by decide)]
  have g33 : ((v 33).run N s3).toNat = (s.v 33).toNat := by rw [ev_var, f3 33 (by decide) (by decide)]
  have g20 : ((v 20).run N s4).toNat = (s.v 20).toNat := by rw [ev_var, o4 20 (by decide), f3 20 (by decide) (by decide)]
  have g33' : ((v 33).run N s4).toNat = (s.v 33).toNat := by rw [ev_var, o4 33 (by decide), f3 33 (by decide) (by decide)]
  have g21 : ((v 21).run N s5).toNat = (s.v 21).toNat := by rw [ev_var, o5 21 (by decide), o4 21 (by decide), f3 21 (by decide) (by decide)]
  have g25 : ((v 25).run N s3).toNat = lg := by rw [ev_var]; exact v3
  have g25' : ((v 25).run N s4).toNat = lg := by rw [ev_var, o4 25 (by decide)]; exact v3
  have g25'' : ((v 25).run N s5).toNat = lg := by rw [ev_var, o5 25 (by decide), o4 25 (by decide)]; exact v3
  generalize (s.v 18).toNat = hi at *
  generalize (s.v 19).toNat = lo at *
  generalize (s.v 33).toNat = lo2 at *
  generalize (s.v 20).toNat = st at *
  generalize (s.v 21).toNat = at_ at *
  have lg1 : 2 ^ lg ≤ hi := by
    rcases l1 with h | h
    · rw [h, pow_zero]; omega
    · exact h
  have lg2 : lg ≤ 31 := by
    by_contra h; have : 2 ^ 32 ≤ 2 ^ lg := Nat.pow_le_pow_right (by norm_num) (by omega); omega
  have k64 : (2:ℕ) ^ 64 = 2 ^ (lg + 1) * 2 ^ (63 - lg) := by rw [← pow_add, show lg + 1 + (63 - lg) = 64 by omega]
  have a1 : hi * 2 ^ (63 - lg) < 2 ^ 64 := by rw [k64]; exact Nat.mul_lt_mul_of_pos_right l2 (by positivity)
  have a2 : lo * 2 ^ (31 - lg) < 2 ^ (63 - lg) := by
    rw [show 63 - lg = 32 + (31 - lg) by omega, pow_add]; exact Nat.mul_lt_mul_of_pos_right hlo (by positivity)
  have a2' : lo * 2 ^ (31 - lg) < 2 ^ 64 := lt_of_lt_of_le a2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have a3 : lo2 / 2 ^ (lg + 1) < 2 ^ (31 - lg) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 31 - lg + (lg + 1) = 32 by omega]; exact hlo2
  have a4 : hi * 2 ^ (63 - lg) = (hi * 2 ^ 32) * 2 ^ (31 - lg) := by rw [mul_assoc, ← pow_add, show 32 + (31 - lg) = 63 - lg by omega]
  obtain ⟨M, hM⟩ : ∃ M, M = hi * 2 ^ (63 - lg) + lo * 2 ^ (31 - lg) + lo2 / 2 ^ (lg + 1) := ⟨_, rfl⟩
  have h35 : (s4.v 35).toNat = M := by
    rw [v4, hM]
    have b1 := ev_shl g18 (ev_sub (ev_lit 63 (by norm_num)) g25 (by omega)) a1
    have b2 := ev_shl g19 (ev_sub (ev_lit 31 (by norm_num)) g25 lg2) a2'
    have b3 := ev_shr g33 (ev_add g25 (ev_lit 1 (by norm_num)) (by omega))
    rw [ev_or (ev_or b1 b2) b3, or_low a2, a4,
      show hi * 2 ^ 32 * 2 ^ (31 - lg) + lo * 2 ^ (31 - lg) = (hi * 2 ^ 32 + lo) * 2 ^ (31 - lg) by ring, or_low a3]
    try ring
  have hM64 : M < 2 ^ 64 := by rw [← h35]; exact (s4.v 35).isLt
  have h20 : (s5.v 20).toNat = st ||| lo2 % 2 ^ (lg + 1) := by
    rw [v5]; exact ev_or g20 (ev_rmask g33' (ev_add g25' (ev_lit 1 (by norm_num)) (by omega)))
  have g35 : ((v 35).run N s5).toNat = M := by rw [ev_var, o5 35 (by decide), h35]
  have g20' : ((v 20).run N s5).toNat = st ||| lo2 % 2 ^ (lg + 1) := by rw [ev_var, h20]
  have gup := ev_up g35 (ev_lit 11 (by norm_num)) g20' (by norm_num)
  obtain ⟨u, hu⟩ : ∃ u, u = (if M / 2 ^ (11 - 1) % 2 = 1 ∧ (M / 2 ^ 11 % 2 = 1 ∨ M % 2 ^ (11 - 1) ≠ 0 ∨ (st ||| lo2 % 2 ^ (lg + 1)) ≠ 0) then 1 else 0) := ⟨_, rfl⟩
  have u1 : u ≤ 1 := by rw [hu]; split <;> omega
  have h37 : (s6.v 37).toNat = (lg + 32 * at_ + 724) * 2 ^ 52 + M / 2 ^ 11 + u := by
    rw [v6]
    have c1 := ev_add (ev_add g25'' (ev_mul g21 (ev_lit 32 (by norm_num)) (by omega)) (by omega)) (ev_lit 724 (by norm_num)) (by omega)
    have c2 := ev_shl c1 (ev_lit 52 (by norm_num)) (by omega)
    have c3 := ev_add c2 (ev_shr g35 (ev_lit 11 (by norm_num))) (by omega)
    rw [ev_add c3 (gup.trans hu.symm) (by omega), Nat.mul_comm at_ 32]
  exact cutA e hr hst hlo hlo2 lg1 l2 lg2 hat hM rfl hu h37

/-! ## the second part: divided by the count, rounded to fp64 -/

theorem stageB_run (N : ℕ) (s : State 64) :
    ∃ s', stageB.run N s = s' ∧ s'.w = s.w ∧ (∀ j, j ≠ 24 → j ≠ 25 → j < 38 ∨ 46 < j → s'.v j = s.v j) ∧
    ((s.v 36).toNat ≠ 0 → (s.v 36).toNat < 2 ^ 20 → 724 * 2 ^ 52 ≤ (s.v 37).toNat → (s.v 37).toNat < 1400 * 2 ^ 52 →
      (∀ u : ℤ, u.natAbs = F64.mval (s.v 37).toNat → F64.Q61.Rounded (F64.stickyZ u (s.v 36).toNat) (F64.Q61.pack (decide (u < 0)) (s'.v 46).toNat)) ∧
      704 * 2 ^ 52 ≤ (s'.v 46).toNat ∧ (s'.v 46).toNat < 1403 * 2 ^ 52) := by
  unfold stageB; simp only [sq, run_seq]
  obtain ⟨s1, r1, v1, o1, w1⟩ := One.run_set N 38 (B .or (B .and (v 37) (l (2 ^ 52 - 1))) (l (2 ^ 52))) s
  rw [r1]
  obtain ⟨s2, r2, v2, o2, w2⟩ := One.run_set N 39 (B .sub (B .shr (v 37) (l 52)) (l 1)) s1
  rw [r2]
  obtain ⟨s3, r3, v3, o3, w3⟩ := One.run_set N 40 (B .div (B .shl (v 38) (l 10)) (v 36)) s2
  rw [r3]
  obtain ⟨s4, r4, v4, o4, w4⟩ := One.run_set N 41 (B .mod (B .shl (v 38) (l 10)) (v 36)) s3
  rw [r4]
  obtain ⟨s5, r5, v5, o5, w5⟩ := One.run_set N 42 (B .div (B .shl (v 41) (l 32)) (v 36)) s4
  rw [r5]
  obtain ⟨s6, r6, v6, o6, w6⟩ := One.run_set N 43 (B .mod (B .shl (v 41) (l 32)) (v 36)) s5
  rw [r6]
  obtain ⟨s7, r7, v7, o7, w7⟩ := One.run_set N 24 (v 40) s6
  rw [r7]
  obtain ⟨s8, r8, v8, o8, w8⟩ := One.run_set N 25 (l 0) s7
  rw [r8]
  obtain ⟨s9, lg, r9, w9, o9, v9, l1, l2, l3⟩ := One.highest_run (by norm_num) N (s6.v 40).toNat 6 s8 0 (by norm_num)
    (by rw [o8 24 (by decide), v7]; rfl) (by rw [v8]; exact ev_lit 0 (by norm_num)) (by norm_num) (Or.inl rfl) (by have := (s6.v 40).isLt; simpa using this)
  rw [r9]
  obtain ⟨sa, ra, va, oa, wa⟩ := One.run_set N 44 (B .or (B .shl (v 40) (B .sub (l 63) (v 25))) (B .shr (v 42) (B .sub (v 25) (l 31)))) s9
  rw [ra]
  obtain ⟨sb, rb, vb, ob, wb⟩ := One.run_set N 45 (B .or (B .and (v 42) (B .sub (B .shl (l 1) (B .sub (v 25) (l 31))) (l 1))) (v 43)) sa
  rw [rb]
  obtain ⟨sc, rc, vc, oc, wc⟩ := One.run_set N 46 (B .add (B .add (B .shl (B .sub (B .add (B .sub (v 25) (l 31)) (v 39)) (l 31)) (l 52)) (B .shr (v 44) (l 11))) (up (v 44) (l 11) (v 45))) sb
  have f6 : ∀ j, j < 38 ∨ 43 < j → s6.v j = s.v j := fun j h => by
    rw [o6 j (by omega), o5 j (by omega), o4 j (by omega), o3 j (by omega), o2 j (by omega), o1 j (by omega)]
  have f9 : ∀ j, j ≠ 24 → j ≠ 25 → s9.v j = s6.v j := fun j a b => by rw [o9 j b, o8 j b, o7 j a]
  refine ⟨sc, rc, by rw [wc, wb, wa, w9, w8, w7, w6, w5, w4, w3, w2, w1], fun j a b c => ?_, ?_⟩
  · rw [oc j (by omega), ob j (by omega), oa j (by omega), f9 j a b, f6 j (by omega)]
  intro hK0 hK hm1 hm2
  have g37 : ((v 37).run N s).toNat = (s.v 37).toNat := rfl
  have g37' : ((v 37).run N s1).toNat = (s.v 37).toNat := by rw [ev_var, o1 37 (by decide)]
  have g36 : ∀ t : State 64, t.v 36 = s.v 36 → ((v 36).run N t).toNat = (s.v 36).toNat := fun t h => by rw [ev_var, h]
  generalize (s.v 36).toNat = K at *
  generalize (s.v 37).toNat = mA at *
  have kA1 : 724 ≤ mA / 2 ^ 52 := (Nat.le_div_iff_mul_le (by positivity)).2 hm1
  have kA2 : mA / 2 ^ 52 < 1400 := (Nat.div_lt_iff_lt_mul (by positivity)).2 hm2
  have mlo : mA % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by positivity)
  obtain ⟨qa, hqa⟩ : ∃ qa, qa = mA % 2 ^ 52 + 2 ^ 52 := ⟨_, rfl⟩
  obtain ⟨ka, hka⟩ : ∃ ka, ka = mA / 2 ^ 52 - 1 := ⟨_, rfl⟩
  have h38 : (s1.v 38).toNat = qa := by
    rw [v1, ev_or (ev_mask g37 52) (ev_lit (2 ^ 52) (by norm_num)), or_top mlo, hqa]
  have h39 : (s2.v 39).toNat = ka := by
    rw [v2, hka]; exact ev_sub (ev_shr g37' (ev_lit 52 (by norm_num))) (ev_lit 1 (by norm_num)) (by omega)
  have qa1 : 2 ^ 52 ≤ qa := by omega
  have qa2 : qa < 2 ^ 53 := by omega
  have g38 : ((v 38).run N s2).toNat = qa := by rw [ev_var, o2 38 (by decide)]; exact h38
  have g38' : ((v 38).run N s3).toNat = qa := by rw [ev_var, o3 38 (by decide), o2 38 (by decide)]; exact h38
  have hKp : 0 < K := Nat.pos_of_ne_zero hK0
  obtain ⟨q1, hq1⟩ : ∃ q1, q1 = qa * 2 ^ 10 / K := ⟨_, rfl⟩
  obtain ⟨r1, hr1⟩ : ∃ r1, r1 = qa * 2 ^ 10 % K := ⟨_, rfl⟩
  obtain ⟨q2, hq2⟩ : ∃ q2, q2 = r1 * 2 ^ 32 / K := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ r2, r2 = r1 * 2 ^ 32 % K := ⟨_, rfl⟩
  have r1K : r1 < K := by rw [hr1]; exact Nat.mod_lt _ hKp
  have h40 : (s3.v 40).toNat = q1 := by
    rw [v3, hq1]; exact ev_div (ev_shl g38 (ev_lit 10 (by norm_num)) (by omega)) (g36 s2 (by rw [o2 36 (by decide), o1 36 (by decide)]))
  have h41 : (s4.v 41).toNat = r1 := by
    rw [v4, hr1]; exact ev_mod (ev_shl g38' (ev_lit 10 (by norm_num)) (by omega)) (g36 s3 (by rw [o3 36 (by decide), o2 36 (by decide), o1 36 (by decide)]))
  have g41 : ((v 41).run N s4).toNat = r1 := by rw [ev_var]; exact h41
  have g41' : ((v 41).run N s5).toNat = r1 := by rw [ev_var, o5 41 (by decide)]; exact h41
  have h42 : (s5.v 42).toNat = q2 := by
    rw [v5, hq2]; exact ev_div (ev_shl g41 (ev_lit 32 (by norm_num)) (by omega))
      (g36 s4 (by rw [o4 36 (by decide), o3 36 (by decide), o2 36 (by decide), o1 36 (by decide)]))
  have h43 : (s6.v 43).toNat = r2 := by
    rw [v6, hr2]; exact ev_mod (ev_shl g41' (ev_lit 32 (by norm_num)) (by omega))
      (g36 s5 (by rw [o5 36 (by decide), o4 36 (by decide), o3 36 (by decide), o2 36 (by decide), o1 36 (by decide)]))
  have h40' : (s6.v 40).toNat = q1 := by rw [o6 40 (by decide), o5 40 (by decide), o4 40 (by decide)]; exact h40
  rw [h40'] at l1 l2
  have q1lo : 2 ^ 42 ≤ q1 := by rw [hq1, Nat.le_div_iff_mul_le hKp]; omega
  have q1hi : q1 < 2 ^ 63 := by rw [hq1]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have q2hi : q2 < 2 ^ 32 := by rw [hq2, Nat.div_lt_iff_lt_mul hKp]; omega
  have lg1 : 2 ^ lg ≤ q1 := by
    rcases l1 with h | h
    · rw [h, pow_zero]; omega
    · exact h
  have lg3 : 42 ≤ lg := by
    by_contra h; have : 2 ^ (lg + 1) ≤ 2 ^ 42 := Nat.pow_le_pow_right (by norm_num) (by omega); omega
  have lg4 : lg ≤ 62 := by
    by_contra h; have : 2 ^ 63 ≤ 2 ^ lg := Nat.pow_le_pow_right (by norm_num) (by omega); omega
  have g25 : ((v 25).run N s9).toNat = lg := by rw [ev_var]; exact v9
  have g25a : ((v 25).run N sa).toNat = lg := by rw [ev_var, oa 25 (by decide)]; exact v9
  have g25b : ((v 25).run N sb).toNat = lg := by rw [ev_var, ob 25 (by decide), oa 25 (by decide)]; exact v9
  have g40 : ((v 40).run N s9).toNat = q1 := by rw [ev_var, f9 40 (by decide) (by decide)]; exact h40'
  have g42 : ((v 42).run N s9).toNat = q2 := by rw [ev_var, f9 42 (by decide) (by decide), o6 42 (by decide)]; exact h42
  have g42a : ((v 42).run N sa).toNat = q2 := by rw [ev_var, oa 42 (by decide)]; exact g42
  have g43a : ((v 43).run N sa).toNat = r2 := by rw [ev_var, oa 43 (by decide), f9 43 (by decide) (by decide)]; exact h43
  have g39 : ((v 39).run N sb).toNat = ka := by
    rw [ev_var, ob 39 (by decide), oa 39 (by decide), f9 39 (by decide) (by decide), o6 39 (by decide), o5 39 (by decide), o4 39 (by decide), o3 39 (by decide)]; exact h39
  have k64 : (2:ℕ) ^ 64 = 2 ^ (lg + 1) * 2 ^ (63 - lg) := by rw [← pow_add, show lg + 1 + (63 - lg) = 64 by omega]
  have a1 : q1 * 2 ^ (63 - lg) < 2 ^ 64 := by rw [k64]; exact Nat.mul_lt_mul_of_pos_right l2 (by positivity)
  have a2 : q2 / 2 ^ (lg - 31) < 2 ^ (63 - lg) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 63 - lg + (lg - 31) = 32 by omega]; exact q2hi
  obtain ⟨M, hM⟩ : ∃ M, M = q1 * 2 ^ (63 - lg) + q2 / 2 ^ (lg - 31) := ⟨_, rfl⟩
  have h44 : (sa.v 44).toNat = M := by
    rw [va, hM, ev_or (ev_shl g40 (ev_sub (ev_lit 63 (by norm_num)) g25 (by omega)) a1) (ev_shr g42 (ev_sub g25 (ev_lit 31 (by norm_num)) (by omega))), or_low a2]
  have hM64 : M < 2 ^ 64 := by rw [← h44]; exact (sa.v 44).isLt
  obtain ⟨st, hst⟩ : ∃ st, st = q2 % 2 ^ (lg - 31) ||| r2 := ⟨_, rfl⟩
  have h45 : (sb.v 45).toNat = st := by
    rw [vb, hst]; exact ev_or (ev_rmask g42a (ev_sub g25a (ev_lit 31 (by norm_num)) (by omega))) g43a
  have g44 : ((v 44).run N sb).toNat = M := by rw [ev_var, ob 44 (by decide), h44]
  have g45 : ((v 45).run N sb).toNat = st := by rw [ev_var, h45]
  have gup := ev_up g44 (ev_lit 11 (by norm_num)) g45 (by norm_num)
  obtain ⟨u, hu⟩ : ∃ u, u = (if M / 2 ^ (11 - 1) % 2 = 1 ∧ (M / 2 ^ 11 % 2 = 1 ∨ M % 2 ^ (11 - 1) ≠ 0 ∨ st ≠ 0) then 1 else 0) := ⟨_, rfl⟩
  have u1 : u ≤ 1 := by rw [hu]; split <;> omega
  have h46 : (sc.v 46).toNat = (lg - 31 + ka - 31) * 2 ^ 52 + M / 2 ^ 11 + u := by
    rw [vc]
    have c1 := ev_sub (ev_add (ev_sub g25b (ev_lit 31 (by norm_num)) (by omega)) g39 (by omega)) (ev_lit 31 (by norm_num)) (by omega)
    have c2 := ev_shl c1 (ev_lit 52 (by norm_num)) (by omega)
    have c3 := ev_add c2 (ev_shr g44 (ev_lit 11 (by norm_num))) (by omega)
    rw [ev_add c3 (gup.trans hu.symm) (by omega)]
  refine ⟨fun w hw => ?_, ?_⟩
  · have hu' : w.natAbs = qa * 2 ^ ka := by rw [hw, mval_of mA (by omega), hqa, hka]
    exact (cutB hu' qa1 qa2 (by omega) (by omega) (by omega) hK hq1 hr1 hq2 hr2 lg1 l2 hM hst hu h46).1
  · exact (cutB (u := ((qa * 2 ^ ka : ℕ) : ℤ)) (Int.natAbs_natCast _) qa1 qa2 (by omega) (by omega) (by omega) hK hq1 hr1 hq2 hr2 lg1 l2 hM hst hu h46).2

/-! ## the third part: fp64 to fp32 -/

theorem stageC_run (N : ℕ) (s : State 64) :
    ∃ s', stageC.run N s = s' ∧ s'.w = s.w ∧ (∀ j, j < 47 ∨ 50 < j → s'.v j = s.v j) ∧
    (704 * 2 ^ 52 ≤ (s.v 46).toNat → (s.v 46).toNat < 1403 * 2 ^ 52 →
      (∀ u : ℤ, u.natAbs = F64.mval (s.v 46).toNat → F32.D.Rounded u (F32.D.pack (decide (u < 0)) (s'.v 50).toNat)) ∧
      (s'.v 50).toNat ≤ 2139095040) := by
  unfold stageC; simp only [sq, run_seq]
  obtain ⟨s1, r1, v1, o1, w1⟩ := One.run_set N 47 (B .or (B .and (v 46) (l (2 ^ 52 - 1))) (l (2 ^ 52))) s
  rw [r1]
  obtain ⟨s2, r2, v2, o2, w2⟩ := One.run_set N 48 (B .sub (B .shr (v 46) (l 52)) (l 1)) s1
  rw [r2]
  obtain ⟨s3, r3, v3, o3, w3⟩ := One.run_set N 49 (.sel (B .lt (v 48) (l 896)) (B .sub (l 925) (v 48)) (l 29)) s2
  rw [r3]
  obtain ⟨s4, r4, v4, o4, w4⟩ := One.run_set N 50 (B .add (B .add (B .shl (B .sub (B .add (v 49) (v 48)) (l 925)) (l 23)) (B .shr (v 47) (v 49))) (up (v 47) (v 49) (l 0))) s3
  rw [r4]
  obtain ⟨s5, r5, v5, o5, w5⟩ := One.run_set N 50 (.sel (B .lt (v 50) (l 2139095040)) (v 50) (l 2139095040)) s4
  refine ⟨s5, r5, by rw [w5, w4, w3, w2, w1], fun j h => by rw [o5 j (by omega), o4 j (by omega), o3 j (by omega), o2 j (by omega), o1 j (by omega)], ?_⟩
  intro hm1 hm2
  have g46 : ((v 46).run N s).toNat = (s.v 46).toNat := rfl
  have g46' : ((v 46).run N s1).toNat = (s.v 46).toNat := by rw [ev_var, o1 46 (by decide)]
  generalize (s.v 46).toNat = mB at *
  have kB1 : 704 ≤ mB / 2 ^ 52 := (Nat.le_div_iff_mul_le (by positivity)).2 hm1
  have kB2 : mB / 2 ^ 52 < 1403 := (Nat.div_lt_iff_lt_mul (by positivity)).2 hm2
  have mlo : mB % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by positivity)
  obtain ⟨qb, hqb⟩ : ∃ qb, qb = mB % 2 ^ 52 + 2 ^ 52 := ⟨_, rfl⟩
  obtain ⟨kb, hkb⟩ : ∃ kb, kb = mB / 2 ^ 52 - 1 := ⟨_, rfl⟩
  have h47 : (s1.v 47).toNat = qb := by rw [v1, ev_or (ev_mask g46 52) (ev_lit (2 ^ 52) (by norm_num)), or_top mlo, hqb]
  have h48 : (s2.v 48).toNat = kb := by
    rw [v2, hkb]; exact ev_sub (ev_shr g46' (ev_lit 52 (by norm_num))) (ev_lit 1 (by norm_num)) (by omega)
  have g48 : ((v 48).run N s2).toNat = kb := by rw [ev_var]; exact h48
  obtain ⟨p, hp⟩ : ∃ p, p = if kb < 896 then 925 - kb else 29 := ⟨_, rfl⟩
  have h49 : (s3.v 49).toNat = p := by
    rw [v3, One.sel_num (ev_lt g48 (ev_lit 896 (by norm_num))) rfl (ev_lit 29 (by norm_num)), hp]
    by_cases hk : kb < 896
    · rw [if_pos (by simp [hk]), if_pos hk]; exact ev_sub (ev_lit 925 (by norm_num)) g48 (by omega)
    · rw [if_neg (by simp [hk]), if_neg hk]
  have hp1 : 925 ≤ p + kb := by rw [hp]; split <;> omega
  have hp2 : p + kb - 925 ≤ 505 := by rw [hp]; split <;> omega
  have hp3 : 29 ≤ p := by rw [hp]; split <;> omega
  have g49 : ((v 49).run N s3).toNat = p := by rw [ev_var]; exact h49
  have g48' : ((v 48).run N s3).toNat = kb := by rw [ev_var, o3 48 (by decide)]; exact h48
  have g47 : ((v 47).run N s3).toNat = qb := by rw [ev_var, o3 47 (by decide), o2 47 (by decide)]; exact h47
  have qb1 : 2 ^ 52 ≤ qb := by omega
  have qb2 : qb < 2 ^ 53 := by omega
  have hd : qb / 2 ^ p ≤ qb := Nat.div_le_self _ _
  have gup := ev_up g47 g49 (ev_lit 0 (by norm_num)) (by omega)
  obtain ⟨u, hu⟩ : ∃ u, u = (if qb / 2 ^ (p - 1) % 2 = 1 ∧ (qb / 2 ^ p % 2 = 1 ∨ qb % 2 ^ (p - 1) ≠ 0 ∨ 0 ≠ 0) then 1 else 0) := ⟨_, rfl⟩
  have u1 : u ≤ 1 := by rw [hu]; split <;> omega
  have h50 : (s4.v 50).toNat = (p + kb - 925) * 2 ^ 23 + qb / 2 ^ p + u := by
    rw [v4]
    have c1 := ev_sub (ev_add g49 g48' (by omega)) (ev_lit 925 (by norm_num)) hp1
    have c2 := ev_shl c1 (ev_lit 23 (by norm_num)) (by omega)
    have c3 := ev_add c2 (ev_shr g47 g49) (by omega)
    rw [ev_add c3 (gup.trans hu.symm) (by omega)]
  have g50 : ((v 50).run N s4).toNat = (p + kb - 925) * 2 ^ 23 + qb / 2 ^ p + u := by rw [ev_var, h50]
  have h50' : (s5.v 50).toNat = min ((p + kb - 925) * 2 ^ 23 + qb / 2 ^ p + u) 2139095040 := by
    rw [v5, One.sel_num (ev_lt g50 (ev_lit 2139095040 (by norm_num))) g50 (ev_lit 2139095040 (by norm_num))]
    by_cases hx : (p + kb - 925) * 2 ^ 23 + qb / 2 ^ p + u < 2139095040
    · rw [if_pos (by rw [decide_eq_true hx]; decide), min_eq_left hx.le]
    · rw [if_neg (by rw [decide_eq_false hx]; decide), min_eq_right (by omega)]
  refine ⟨fun w hw => ?_, by rw [h50']; exact min_le_right _ _⟩
  have hu' : w.natAbs = qb * 2 ^ kb := by rw [hw, mval_of mB (by omega), hqb, hkb]
  rw [h50']; exact cutC hu' qb1 qb2 hp hu

end One.G.MN
