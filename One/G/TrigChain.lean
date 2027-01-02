import One.G.TrigPH

/-!
# The sin/cos program computes `alg`: the blocks joined
-/

set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

namespace One.G.TRP
open One One.F32
open One.G.TR (nstep normA dOf mOf gch)

section
variable (fn : ℕ) (x : BitVec 32)

def qV : ℕ := sel01 (sm x) 0 (sel01 (rbU (U x)) ((kqU (U x) + 1) % 4) (kqU (U x)))
def ngV : ℕ := sel01 (sm x) 0 (rbU (U x))
def f65V : ℕ := sel01 (sm x) 0 (max (max (c1U (U x)) (zz x)) (flP (m0 x)))
def erV : ℕ := erP (sm x) (e1 x) (d0 x) (m0 x)
def f66V : ℕ := if 2 * erV x < 128 then 1 else 0
def RlV : ℕ := sel01 (sm x) (emant x * 2 ^ 40) (RlP (m0 x))
def RuV : ℕ := sel01 (sm x) (emant x * 2 ^ 40) (RuW (m0 x))
def shV : ℕ := (2 * erV x + (2 ^ 64 - 128)) % 2 ^ 64
def cfV : ℕ := (qV x + fn) % 2
def GV : ℕ × ℕ := gch (ZlP (RlV x) (shV x)) (ZuP (RuV x) (shV x)) (cfV fn x)
def m1V : ℕ := sel01 (cfV fn x) (2 ^ 63 - ((GV fn x).2 + 1) / 2 ^ 1) (RlV x - (RlV x * (GV fn x).2 / 2 ^ 64 + 1))
def m2V : ℕ := sel01 (cfV fn x) (2 ^ 63 - (GV fn x).1 / 2 ^ 1) (RuV x - RuV x * (GV fn x).1 / 2 ^ 64)
def ccV : ℕ := sel01 (cfV fn x) 235 (298 - erV x)

def endL : List (ℕ × ℕ) := [(2, F32.expo x), (4, x.toNat / 2 ^ 31), (63, qV x), (64, ngV x), (65, f65V x), (66, f66V x),
  (70, cfV fn x), (95, F32.rz (m1V fn x * 2 ^ ccV fn x)), (115, F32.rz (m2V fn x * 2 ^ ccV fn x))]

end

theorem gch_eq (zl zu cf : ℕ) : gch zl zu cf = ((gi zl zu cf 11).1 - 1, (gi zl zu cf 11).2 + 1) := by
  unfold gch; rw [gi_eleven]

theorem chain (fn : ℕ) (hfn : fn ≤ 1) (x : BitVec 32) (s : S) (h0 : (s.v 0).toNat = x.toNat) :
    KL ((sq [pre, prod, window, quad, rvals, horner fn, ends, round 80 85 95, round 81 105 115]).run 1 s) (endL fn x) := by
  show KL ((round 81 105 115).run 1 ((round 80 85 95).run 1 (ends.run 1 ((horner fn).run 1 (rvals.run 1 (quad.run 1
    (window.run 1 (prod.run 1 (pre.run 1 s))))))))) (endL fn x)
  have k1 := pre_spec s x h0
  generalize pre.run 1 s = s1 at k1 ⊢
  have k2 := prod_spec s1 x (kg (kl_know k1) 5 rfl)
  have f2 := kl_frame' prod k1 rfl
  generalize prod.run 1 s1 = s2 at k2 f2 ⊢
  have k3 := window_spec s2 x (kg (kl_know f2) 9 rfl) (kg (kl_know f2) 10 rfl) k2
  have f3 := kl_frame' window f2 rfl
  generalize window.run 1 s2 = s3 at k3 f3 ⊢
  have hY : TR.Ub x = Yw x % 2 ^ 128 := rfl
  have q0 : KL s3 [(26, U x / 2 ^ 64), (27, U x % 2 ^ 64)] := by
    refine ⟨(kg (kl_know k3) 26 rfl).trans ?_, (kg (kl_know k3) 27 rfl).trans ?_, trivial⟩ <;> simp only [U, hY] <;> omega
  have k4 := quad_spec s3 (U x) (U_lt x) q0
  have f4 := kl_frame' quad f3 rfl
  generalize quad.run 1 s3 = s4 at k4 f4 ⊢
  have K4 := kl_know k4; have F4 := kl_know f4
  unfold quadL at K4; unfold preL at F4
  have k5 := rvals_spec s4 (emant x) (e1 x) (sm x) (kqU (U x)) (rbU (U x)) (c1U (U x)) (zz x) (d0 x) (m0 x) (emant_lt' x)
    (e1_lt x) rfl (by unfold rbU; omega) (by unfold c1U; split <;> omega) le1 (d0_le x) (m0_lt x)
    (by unfold kqU; have := U_lt x; omega)
    ⟨kg F4 5 rfl, kg F4 6 rfl, kg F4 7 rfl, kg K4 28 rfl, kg K4 29 rfl, kg K4 31 rfl, kg K4 34 rfl, kg K4 35 rfl, kg K4 37 rfl, trivial⟩
  have f5 : KL (rvals.run 1 s4) [(2, F32.expo x), (4, x.toNat / 2 ^ 31)] :=
    kl_frame' rvals ⟨kg F4 2 rfl, kg F4 4 rfl, trivial⟩ rfl
  generalize rvals.run 1 s4 = s5 at k5 f5 ⊢
  have K5 := kl_know k5; have F5 := kl_know f5
  unfold rvOut at K5
  have b60 := word_lt (kg K5 60 rfl); have b61 := word_lt (kg K5 61 rfl)
  have hq : qV x < 4 := by unfold qV sel01; split_ifs <;> first | omega | (unfold kqU; have := U_lt x; omega)
  have k6 := horner_spec fn hfn s5 (RlV x) (RuV x) (qV x) (shV x) b60 b61 hq
    ⟨kg K5 60 rfl, kg K5 61 rfl, kg K5 63 rfl, kg K5 67 rfl, trivial⟩
  have f6 : KL ((horner fn).run 1 s5) [(2, F32.expo x), (4, x.toNat / 2 ^ 31), (60, RlV x), (61, RuV x), (62, erV x),
      (63, qV x), (64, ngV x), (65, f65V x), (66, f66V x)] :=
    kl_frame' (horner fn) ⟨kg F5 2 rfl, kg F5 4 rfl, kg K5 60 rfl, kg K5 61 rfl, kg K5 62 rfl, kg K5 63 rfl, kg K5 64 rfl,
      kg K5 65 rfl, kg K5 66 rfl, trivial⟩ rfl
  generalize (horner fn).run 1 s5 = s6 at k6 f6 ⊢
  have K6 := kl_know k6; have F6 := kl_know f6
  unfold hOut at K6
  have bZu := word_lt (kg K6 69 rfl)
  have hcf : (qV x + fn) % 2 ≤ 1 := by omega
  have hG2 : (GV fn x).2 ≤ 2 ^ 63 + 2 := by
    have := gi_step (ZlP (RlV x) (shV x)) (ZuP (RuV x) (shV x)) ((qV x + fn) % 2) 10 (by norm_num) hcf
    rw [show (10 : ℕ) + 1 = 11 from rfl] at this
    unfold GV cfV; rw [gch_eq]; simp only; omega
  have k7 := ends_spec s6 (RlV x) (RuV x) (erV x) (cfV fn x) (GV fn x).1 (GV fn x).2 b60 b61
    (le_trans (erP_le x) (by norm_num)) (word_lt (kg K6 71 rfl)) hG2
    ⟨kg F6 60 rfl, kg F6 61 rfl, kg F6 62 rfl, kg K6 70 rfl, kg K6 71 rfl, kg K6 72 rfl, trivial⟩
  have f7 : KL (ends.run 1 s6) [(2, F32.expo x), (4, x.toNat / 2 ^ 31), (63, qV x), (64, ngV x), (65, f65V x), (66, f66V x),
      (70, cfV fn x)] :=
    kl_frame' ends ⟨kg F6 2 rfl, kg F6 4 rfl, kg F6 63 rfl, kg F6 64 rfl, kg F6 65 rfl, kg F6 66 rfl, kg K6 70 rfl, trivial⟩ rfl
  generalize ends.run 1 s6 = s7 at k7 f7 ⊢
  have K7 := kl_know k7; have F7 := kl_know f7
  unfold eOut at K7
  have hcc1 : 23 ≤ ccV fn x := by have := erP_le x; unfold ccV sel01 erV; split_ifs <;> omega
  have hcc2 : ccV fn x ≤ 400 := by unfold ccV sel01; split_ifs <;> omega
  have k8 := round85_spec s7 (m1V fn x) (ccV fn x) (word_lt (kg K7 80 rfl)) hcc1 hcc2 ⟨kg K7 80 rfl, kg K7 82 rfl, trivial⟩
  have f8 : KL ((round 80 85 95).run 1 s7) [(2, F32.expo x), (4, x.toNat / 2 ^ 31), (63, qV x), (64, ngV x), (65, f65V x),
      (66, f66V x), (70, cfV fn x), (81, m2V fn x), (82, ccV fn x)] :=
    kl_frame' (round 80 85 95) ⟨kg F7 2 rfl, kg F7 4 rfl, kg F7 63 rfl, kg F7 64 rfl, kg F7 65 rfl, kg F7 66 rfl, kg F7 70 rfl,
      kg K7 81 rfl, kg K7 82 rfl, trivial⟩ rfl
  generalize (round 80 85 95).run 1 s7 = s8 at k8 f8 ⊢
  have F8 := kl_know f8
  have k9 := round105_spec s8 (m2V fn x) (ccV fn x) (word_lt (kg F8 81 rfl)) hcc1 hcc2 ⟨kg F8 81 rfl, kg F8 82 rfl, trivial⟩
  have f9 : KL ((round 81 105 115).run 1 s8) [(2, F32.expo x), (4, x.toNat / 2 ^ 31), (63, qV x), (64, ngV x), (65, f65V x),
      (66, f66V x), (70, cfV fn x), (95, F32.rz (m1V fn x * 2 ^ ccV fn x))] := kl_frame' (round 81 105 115) ⟨kg F8 2 rfl, kg F8 4 rfl, kg F8 63 rfl, kg F8 64 rfl, kg F8 65 rfl, kg F8 66 rfl,
      kg F8 70 rfl, kg (kl_know k8) 95 rfl, trivial⟩ rfl
  generalize (round 81 105 115).run 1 s8 = s9 at k9 f9 ⊢
  have F9 := kl_know f9; have K9 := kl_know k9
  exact ⟨kg F9 2 rfl, kg F9 4 rfl, kg F9 63 rfl, kg F9 64 rfl, kg F9 65 rfl, kg F9 66 rfl, kg F9 70 rfl, kg F9 95 rfl,
    kg K9 115 rfl, trivial⟩

end One.G.TRP
