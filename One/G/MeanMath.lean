import One.G.CutG
import One.G.QuotRound
import One.G.Round32D
import One.G.Round64

/-!
# The mean: arithmetic of natural numbers only

Three cuts, each by `One.cut_facts`, each ending in the `rounded_steps` of its format:
* `cutA`: the three highest digits of the exact sum, a window of 64 bits with a sticky word: the exact sum rounded to fp64;
* `cutB`: the quotient by n in two whole-number divisions, a window of 64 bits of it with a sticky word: rounded to fp64 as
  `One.F64.quot_from_sticky` asks (floor of |u| 2^60 / n with one sticky bit, units 2^-1135);
* `cutC`: that fp64 number cut to fp32, subnormal numbers included.
-/

set_option linter.all false
set_option exponentiation.threshold 3000
set_option maxRecDepth 100000

namespace One.G.MN
open One

theorem or_low {a b k : ℕ} (hb : b < 2 ^ k) : a * 2 ^ k ||| b = a * 2 ^ k + b := by
  rw [mul_comm, Nat.two_pow_add_eq_or_of_lt hb]

theorem or_zero_iff (a b : ℕ) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := Nat.or_eq_zero_iff

/-- **the exact sum to fp64.** `D` the size of the sum in units 2^-298; `hi lo lo2` its three highest digits at box `at_`, `r` below;
`lg` the highest bit of `hi`. The window `M`, the sticky word `st2`, the bit `up`, the bits `mA` of the answer. -/
theorem cutA {D hi lo lo2 at_ r st lg M st2 up mA : ℕ}
    (e : D * 2 ^ 64 = (hi * 2 ^ 64 + lo * 2 ^ 32 + lo2) * 2 ^ (32 * at_) + r) (hr : r < 2 ^ (32 * at_)) (hst : st = 0 ↔ r = 0)
    (hlo : lo < 2 ^ 32) (hlo2 : lo2 < 2 ^ 32) (l1 : 2 ^ lg ≤ hi) (l2 : hi < 2 ^ (lg + 1)) (hlg : lg ≤ 31) (hat : at_ ≤ 18)
    (hM : M = hi * 2 ^ (63 - lg) + lo * 2 ^ (31 - lg) + lo2 / 2 ^ (lg + 1)) (hst2 : st2 = st ||| lo2 % 2 ^ (lg + 1))
    (hup : up = if M / 2 ^ (11 - 1) % 2 = 1 ∧ (M / 2 ^ 11 % 2 = 1 ∨ M % 2 ^ (11 - 1) ≠ 0 ∨ st2 ≠ 0) then 1 else 0)
    (hmA : mA = (lg + 32 * at_ + 724) * 2 ^ 52 + M / 2 ^ 11 + up) :
    (∀ z : ℤ, z.natAbs = D * 2 ^ 776 → F64.Rounded z (F64.pack (decide (z < 0)) mA)) ∧ 724 * 2 ^ 52 ≤ mA ∧ mA < 1400 * 2 ^ 52 := by
  set P := 2 ^ (lg + 1) with hP
  have h64 : 2 ^ 64 = 2 ^ (63 - lg) * P := by rw [hP, ← pow_add]; congr 1; omega
  have h32 : 2 ^ 32 = 2 ^ (31 - lg) * P := by rw [hP, ← pow_add]; congr 1; omega
  have hPpos : 0 < P := by positivity
  set t := lo2 % P with ht
  have htP : t < P := Nat.mod_lt _ hPpos
  have hd : lo2 = lo2 / P * P + lo2 % P := (Nat.div_add_mod' lo2 P).symm
  have hV : hi * 2 ^ 64 + lo * 2 ^ 32 + lo2 = M * P + t := by
    rw [hM, h64, h32, ht]; nth_rewrite 1 [hd]; ring
  have M1 : 2 ^ 63 ≤ M := by
    have e63 : 2 ^ 63 = 2 ^ lg * 2 ^ (63 - lg) := by rw [← pow_add, show lg + (63 - lg) = 63 by omega]
    calc 2 ^ 63 = 2 ^ lg * 2 ^ (63 - lg) := e63
      _ ≤ hi * 2 ^ (63 - lg) := Nat.mul_le_mul_right _ l1
      _ ≤ M := by rw [hM, add_assoc]; exact Nat.le_add_right _ _
  have M2 : M < 2 ^ 64 := by
    have a1 : hi * 2 ^ 64 + lo * 2 ^ 32 + lo2 < P * 2 ^ 64 := by
      have b1 : (hi + 1) * 2 ^ 64 ≤ P * 2 ^ 64 := Nat.mul_le_mul_right _ l2
      have b2 : lo * 2 ^ 32 ≤ (2 ^ 32 - 1) * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
      rw [add_mul, one_mul] at b1; norm_num at b2 ⊢; omega
    rw [hV] at a1
    have : M * P < 2 ^ 64 * P := by rw [mul_comm (2 ^ 64)]; omega
    exact Nat.lt_of_mul_lt_mul_right this
  set n := D * 2 ^ 776 with hnD
  set Q := 2 ^ (32 * at_) with hQ
  set a' := lg + 1 + 32 * at_ + 776 with ha'
  set r' := (t * Q + r) * 2 ^ 776 with hr'
  have sn : SeenF 52 n 64 M a' st2 := by
    refine ⟨⟨r', ?_, ?_, ?_⟩, Or.inr (le_trans (by norm_num) M1)⟩
    · have h2a : 2 ^ a' = P * Q * 2 ^ 776 := by rw [ha', hP, hQ, ← pow_add, ← pow_add]
      have e2 : n * 2 ^ 64 = (D * 2 ^ 64) * 2 ^ 776 := by rw [hnD]; ring
      rw [h2a, hr', e2, e, hV]; generalize (2:ℕ) ^ 776 = T; ring
    · have h2a : 2 ^ a' = P * Q * 2 ^ 776 := by rw [ha', hP, hQ, ← pow_add, ← pow_add]
      rw [h2a, hr']; apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
      calc t * Q + r < (t + 1) * Q := by rw [add_mul]; omega
        _ ≤ P * Q := Nat.mul_le_mul_right _ htP
    · rw [hst2, or_zero_iff, hst, hr']
      have hQp : 0 < Q := by positivity
      constructor
      · rintro ⟨h1, h2⟩; rw [h1, h2]; simp
      · intro h; have h' := (Nat.mul_eq_zero.1 h).resolve_right (by positivity)
        have := Nat.eq_zero_of_add_eq_zero h'
        exact ⟨this.2, (Nat.mul_eq_zero.1 this.1).resolve_right hQp.ne'⟩
  have hp : 11 = if 63 + 1 < (1 + 64 - a') + (52 + 1) then 1 + 64 - a' else 63 - 52 := by
    rw [if_neg (by omega)]
  obtain ⟨-, -, k, hk, -, hn1, hn2, hq, hu⟩ := cut_facts (f := 52) (E := 1) (l := 63) (p := 11) (by norm_num) sn (Or.inr M1) M2 hp hup
  have hk' : k = lg + 32 * at_ + 724 := by omega
  have M3 : M / 2 ^ 11 < 2 ^ 53 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_of_lt_of_eq M2 (by norm_num)
  have M4 : 2 ^ 52 ≤ M / 2 ^ 11 := by rw [Nat.le_div_iff_mul_le (by positivity)]; exact le_of_eq_of_le (by norm_num) M1
  have hup1 : up ≤ 1 := by rw [hup]; split <;> omega
  have hk2 : lg + 32 * at_ + 724 ≤ 1331 := by omega
  have inf64 : (9218868437227405312 : ℕ) = 2047 * 2 ^ 52 := by norm_num
  have M3' : M / 2 ^ 11 < 2 * 2 ^ 52 := by rw [← pow_succ']; exact M3
  have hc : (lg + 32 * at_ + 724) * 2 ^ 52 ≤ 1331 * 2 ^ 52 := Nat.mul_le_mul_right _ hk2
  have hc' : 724 * 2 ^ 52 ≤ (lg + 32 * at_ + 724) * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
  have hval : mA < 9218868437227405312 := by rw [hmA, inf64]; linarith
  refine ⟨fun z hz => ?_, ?_, ?_⟩
  · have r := F64.rounded_steps (z := z) (p := k) (up := up) (Nat.zero_le _) (by rw [hz]; exact hn1) (Or.inr (by rw [hz]; exact hn2.resolve_left (by omega)))
      (by rw [hz]; exact hu)
    have e3 : k * 4503599627370496 + M / 2 ^ 11 + up = mA := by rw [hmA, hk']; norm_num
    rwa [hz, hq, Nat.sub_zero, e3, min_eq_left hval.le] at r
  · rw [hmA]; linarith
  · rw [hmA]; linarith

/-- the size of fp64 bits `m` with an exponent field that is not 0 -/
theorem mval_of (m : ℕ) (h : 2 ^ 52 ≤ m) : F64.mval m = (m % 2 ^ 52 + 2 ^ 52) * 2 ^ (m / 2 ^ 52 - 1) := by
  unfold F64.mval; rw [if_neg (by rw [Nat.div_eq_zero_iff_lt (by positivity)]; norm_num at h ⊢; omega)]; norm_num; ring

theorem window2 (q1 q2 a b : ℕ) : q1 * 2 ^ (a + b) + q2 = (q1 * 2 ^ a + q2 / 2 ^ b) * 2 ^ b + q2 % 2 ^ b := by
  have hd := Nat.div_add_mod' q2 (2 ^ b); rw [pow_add]; nth_rewrite 1 [← hd]; ring

theorem natAbs_stickyZ (u : ℤ) (K : ℕ) : (F64.stickyZ u K).natAbs = F64.stickyN u K := by
  unfold F64.stickyZ; generalize F64.stickyN u K = n
  split
  · rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_one, one_mul, Int.natAbs_natCast]
  · rw [Int.natAbs_mul, Int.natAbs_one, one_mul, Int.natAbs_natCast]

theorem ne_zero_of_natAbs {u : ℤ} {a : ℕ} (h : u.natAbs = a) (ha : 0 < a) : u ≠ 0 := by
  intro h0; rw [h0, Int.natAbs_zero] at h; omega

/-- **the quotient to fp64.** `u` with |u| = qa 2^ka (units 2^-1074), `K` numbers; two divisions; `lg` the highest bit of q1;
the window `M`, the sticky word `st`, the bit `up`, the bits `mB` of the answer. -/
theorem cutB {u : ℤ} {K qa ka q1 r1 q2 r2 lg M st up mB : ℕ} (hu : u.natAbs = qa * 2 ^ ka)
    (hqa1 : 2 ^ 52 ≤ qa) (hqa2 : qa < 2 ^ 53) (hka1 : 723 ≤ ka) (hka2 : ka ≤ 1400) (hK1 : 1 ≤ K) (hK2 : K < 2 ^ 20)
    (hq1 : q1 = qa * 2 ^ 10 / K) (hr1 : r1 = qa * 2 ^ 10 % K) (hq2 : q2 = r1 * 2 ^ 32 / K) (hr2 : r2 = r1 * 2 ^ 32 % K)
    (l1 : 2 ^ lg ≤ q1) (l2 : q1 < 2 ^ (lg + 1))
    (hM : M = q1 * 2 ^ (63 - lg) + q2 / 2 ^ (lg - 31)) (hst : st = q2 % 2 ^ (lg - 31) ||| r2)
    (hup : up = if M / 2 ^ (11 - 1) % 2 = 1 ∧ (M / 2 ^ 11 % 2 = 1 ∨ M % 2 ^ (11 - 1) ≠ 0 ∨ st ≠ 0) then 1 else 0)
    (hmB : mB = (lg - 31 + ka - 31) * 2 ^ 52 + M / 2 ^ 11 + up) :
    F64.Q61.Rounded (F64.stickyZ u K) (F64.Q61.pack (decide (u < 0)) mB) ∧ 704 * 2 ^ 52 ≤ mB ∧ mB < 1403 * 2 ^ 52 := by
  have hKp : 0 < K := by omega
  -- the size of q1
  have q1lo : 2 ^ 42 ≤ q1 := by
    rw [hq1, Nat.le_div_iff_mul_le hKp]
    calc 2 ^ 42 * K ≤ 2 ^ 42 * 2 ^ 20 := Nat.mul_le_mul_left _ hK2.le
      _ = 2 ^ 52 * 2 ^ 10 := by norm_num
      _ ≤ qa * 2 ^ 10 := Nat.mul_le_mul_right _ hqa1
  have q1hi : q1 < 2 ^ 63 := by
    rw [hq1]; calc qa * 2 ^ 10 / K ≤ qa * 2 ^ 10 := Nat.div_le_self _ _
      _ < 2 ^ 53 * 2 ^ 10 := Nat.mul_lt_mul_of_pos_right hqa2 (by positivity)
      _ = 2 ^ 63 := by norm_num
  have lg1 : 42 ≤ lg := by
    by_contra h; have : 2 ^ (lg + 1) ≤ 2 ^ 42 := Nat.pow_le_pow_right (by norm_num) (by omega); omega
  have lg2 : lg ≤ 62 := by
    by_contra h; have : 2 ^ 63 ≤ 2 ^ lg := Nat.pow_le_pow_right (by norm_num) (by omega); omega
  have r1K : r1 < K := by rw [hr1]; exact Nat.mod_lt _ hKp
  have r2K : r2 < K := by rw [hr2]; exact Nat.mod_lt _ hKp
  have q2hi : q2 < 2 ^ 32 := by
    rw [hq2, Nat.div_lt_iff_lt_mul hKp]; rw [mul_comm (2 ^ 32)]; exact Nat.mul_lt_mul_of_pos_right r1K (by positivity)
  -- the exact quotient
  set e := ka + 18 with he
  set Q := q1 * 2 ^ 32 + q2 with hQ
  have hdiv : qa * 2 ^ 42 = Q * K + r2 := by
    have a1 := Nat.div_add_mod (qa * 2 ^ 10) K; have a2 := Nat.div_add_mod (r1 * 2 ^ 32) K
    rw [← hq1, ← hr1] at a1; rw [← hq2, ← hr2] at a2
    calc qa * 2 ^ 42 = (qa * 2 ^ 10) * 2 ^ 32 := by ring
      _ = (K * q1 + r1) * 2 ^ 32 := by rw [a1]
      _ = K * q1 * 2 ^ 32 + (K * q2 + r2) := by rw [a2]; ring
      _ = Q * K + r2 := by rw [hQ]; ring
  have hA : u.natAbs * 2 ^ 60 = r2 * 2 ^ e + Q * 2 ^ e * K := by
    rw [hu, he]; calc qa * 2 ^ ka * 2 ^ 60 = qa * 2 ^ 42 * 2 ^ (ka + 18) := by rw [pow_add]; ring
      _ = _ := by rw [hdiv]; ring
  set x := r2 * 2 ^ e with hx
  have hxK : x / K < 2 ^ e := by
    rw [Nat.div_lt_iff_lt_mul hKp, hx, mul_comm (2 ^ e)]; exact Nat.mul_lt_mul_of_pos_right r2K (by positivity)
  set ρ := 2 * (x / K) + (if x % K = 0 then 0 else 1) with hρ
  have hn : F64.stickyN u K = Q * 2 ^ (e + 1) + ρ := by
    unfold F64.stickyN; rw [hA, Nat.add_mul_div_right _ _ hKp, Nat.add_mul_mod_self_right, hρ, pow_succ]; ring
  have hρ1 : ρ < 2 ^ (e + 1) := by rw [hρ, pow_succ]; split <;> omega
  have hρ0 : ρ = 0 ↔ r2 = 0 := by
    rw [hρ]; constructor
    · intro h; by_contra h2
      have hx0 : 0 < x := Nat.mul_pos (Nat.pos_of_ne_zero h2) (by positivity)
      have k1 : x / K = 0 := by split at h <;> omega
      have k2 : x % K = 0 := by split at h <;> omega
      have := Nat.div_add_mod x K; rw [k1, k2] at this; omega
    · intro h; rw [hx, h]; simp
  -- the window
  set s := lg - 31 with hs
  set t := q2 % 2 ^ s with ht
  have htl : t < 2 ^ s := Nat.mod_lt _ (by positivity)
  have hQM : Q = M * 2 ^ s + t := by
    have w := window2 q1 q2 (63 - lg) (lg - 31); rw [show 63 - lg + (lg - 31) = 32 by omega] at w
    rw [hQ, hM, hs, ht]; exact w
  have M1 : 2 ^ 63 ≤ M := by
    have e63 : 2 ^ 63 = 2 ^ lg * 2 ^ (63 - lg) := by rw [← pow_add, show lg + (63 - lg) = 63 by omega]
    calc 2 ^ 63 = 2 ^ lg * 2 ^ (63 - lg) := e63
      _ ≤ q1 * 2 ^ (63 - lg) := Nat.mul_le_mul_right _ l1
      _ ≤ M := by rw [hM]; exact Nat.le_add_right _ _
  have M2 : M < 2 ^ 64 := by
    have a1 : q2 / 2 ^ s < 2 ^ (63 - lg) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact lt_of_lt_of_le q2hi (Nat.pow_le_pow_right (by norm_num) (by omega))
    have a2 : (q1 + 1) * 2 ^ (63 - lg) ≤ 2 ^ (lg + 1) * 2 ^ (63 - lg) := Nat.mul_le_mul_right _ l2
    have a3 : 2 ^ (lg + 1) * 2 ^ (63 - lg) = 2 ^ 64 := by rw [← pow_add, show lg + 1 + (63 - lg) = 64 by omega]
    rw [add_mul, one_mul, a3] at a2; rw [hM]; omega
  set a' := s + (e + 1) with ha'
  set r' := t * 2 ^ (e + 1) + ρ with hr'
  have sn : SeenF 52 (F64.stickyN u K) 0 M a' st := by
    refine ⟨⟨r', ?_, ?_, ?_⟩, Or.inr (le_trans (by norm_num) M1)⟩
    · rw [pow_zero, mul_one, hn, hQM, ha', hr', pow_add]; ring
    · rw [ha', pow_add, hr']
      calc t * 2 ^ (e + 1) + ρ < (t + 1) * 2 ^ (e + 1) := by rw [add_mul]; omega
        _ ≤ 2 ^ s * 2 ^ (e + 1) := Nat.mul_le_mul_right _ htl
    · rw [hst, or_zero_iff, hr', ← hρ0]
      constructor
      · rintro ⟨h1, h2⟩; rw [h1, h2]; simp
      · intro h; have := Nat.eq_zero_of_add_eq_zero h
        exact ⟨(Nat.mul_eq_zero.1 this.1).resolve_right (by positivity), this.2⟩
  have hp : 11 = if 63 + 1 < (61 + 0 - a') + (52 + 1) then 61 + 0 - a' else 63 - 52 := by rw [if_neg (by omega)]
  obtain ⟨-, -, k, hk, hk61, hn1, hn2, hq, hup'⟩ := cut_facts (f := 52) (E := 61) (l := 63) (p := 11) (by norm_num) sn (Or.inr M1) M2 hp hup
  have hk' : k - 61 = lg - 31 + ka - 31 := by omega
  -- the sign and the size of the signed floor
  have hu0 : u ≠ 0 := ne_zero_of_natAbs hu (Nat.mul_pos (lt_of_lt_of_le (by norm_num) hqa1) (by positivity))
  have hpos := F64.stickyN_pos u K hKp hu0
  have hzn : (F64.stickyZ u K).natAbs = F64.stickyN u K := natAbs_stickyZ u K
  have hzs : decide (F64.stickyZ u K < 0) = decide (u < 0) := by
    have hp0 : (0:ℤ) < F64.stickyN u K := by exact_mod_cast hpos
    unfold F64.stickyZ; by_cases h : u < 0
    · rw [if_pos h]; have : (-1:ℤ) * (F64.stickyN u K : ℤ) < 0 := by linarith
      simp only [this, h, decide_true]
    · rw [if_neg h]; have : ¬ (1:ℤ) * (F64.stickyN u K : ℤ) < 0 := by linarith
      simp only [this, h, decide_false]
  have M3 : M / 2 ^ 11 < 2 ^ 53 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_of_lt_of_eq M2 (by norm_num)
  have M4 : 2 ^ 52 ≤ M / 2 ^ 11 := by rw [Nat.le_div_iff_mul_le (by positivity)]; exact le_of_eq_of_le (by norm_num) M1
  have hup1 : up ≤ 1 := by rw [hup]; split <;> omega
  have hf1 : lg - 31 + ka - 31 ≤ 1400 := by omega
  have hf2 : 703 ≤ lg - 31 + ka - 31 := by omega
  have inf64 : (9218868437227405312 : ℕ) = 2047 * 2 ^ 52 := by norm_num
  have M3' : M / 2 ^ 11 < 2 * 2 ^ 52 := by rw [← pow_succ']; exact M3
  set F := lg - 31 + ka - 31 with hF
  have hc : F * 2 ^ 52 ≤ 1400 * 2 ^ 52 := Nat.mul_le_mul_right _ hf1
  have hc' : 703 * 2 ^ 52 ≤ F * 2 ^ 52 := Nat.mul_le_mul_right _ hf2
  have hval : mB < 9218868437227405312 := by rw [hmB, inf64]; linarith
  refine ⟨?_, ?_, ?_⟩
  · have r := F64.Q61.rounded_steps (z := F64.stickyZ u K) (p := k) (up := up) hk61 (by rw [hzn]; exact hn1) (by rw [hzn]; exact hn2) (by rw [hzn]; exact hup')
    have e3 : (k - 61) * 4503599627370496 + M / 2 ^ 11 + up = mB := by rw [hmB, hk']; norm_num
    rwa [hzn, hq, e3, min_eq_left hval.le, hzs] at r
  · rw [hmB]; linarith
  · rw [hmB]; linarith

/-- **fp64 to fp32.** `u` with |u| = qb 2^kb (units 2^-1074); the place `p` of the cut (subnormal numbers below 896); the answer's bits. -/
theorem cutC {u : ℤ} {qb kb p up : ℕ} (hu : u.natAbs = qb * 2 ^ kb) (hqb1 : 2 ^ 52 ≤ qb) (hqb2 : qb < 2 ^ 53)
    (hp : p = if kb < 896 then 925 - kb else 29)
    (hup : up = if qb / 2 ^ (p - 1) % 2 = 1 ∧ (qb / 2 ^ p % 2 = 1 ∨ qb % 2 ^ (p - 1) ≠ 0 ∨ 0 ≠ 0) then 1 else 0) :
    F32.D.Rounded u (F32.D.pack (decide (u < 0)) (min ((p + kb - 925) * 2 ^ 23 + qb / 2 ^ p + up) 2139095040)) := by
  have sn : SeenF 23 (qb * 2 ^ kb) 0 qb kb 0 := ⟨⟨0, by simp, by positivity, by simp⟩, Or.inr (le_trans (by norm_num) hqb1)⟩
  have hp' : p = if 52 + 1 < (925 + 0 - kb) + (23 + 1) then 925 + 0 - kb else 52 - 23 := by
    rw [hp]; by_cases h : kb < 896
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  obtain ⟨-, -, k, hk, hk925, hn1, hn2, hq, hup'⟩ := cut_facts (f := 23) (E := 925) (l := 52) (by norm_num) sn (Or.inr hqb1) hqb2 hp' hup
  have r := F32.D.rounded_steps (z := u) (p := k) (up := up) hk925 (by rw [hu]; exact hn1) (by rw [hu]; exact hn2) (by rw [hu]; exact hup')
  have e3 : (k - 925) * 8388608 = (p + kb - 925) * 2 ^ 23 := by rw [show k - 925 = p + kb - 925 by omega]; norm_num
  rwa [hu, hq, e3] at r

end One.G.MN
