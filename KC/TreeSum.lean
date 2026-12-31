import Mathlib

/-!
# A sum in floating point, added up in any tree

`fl` is the sum as a machine computes it: every addition is rounded, with relative error at most `u`.
`flabs` is the sum of the absolute values, computed in the same tree with the same rounding.
Both are bounded by the depth of the tree (how many additions one term goes through), not by the number of terms.
A chain of additions, one after the other, is a tree too.
-/

namespace KC.TreeSum

inductive T where
  | leaf (x : ℝ) : T
  | node (l r : T) : T

def T.depth : T → ℕ
  | .leaf _ => 0
  | .node l r => max l.depth r.depth + 1

def T.sum : T → ℝ
  | .leaf x => x
  | .node l r => l.sum + r.sum

def T.abs : T → ℝ
  | .leaf x => |x|
  | .node l r => l.abs + r.abs

def T.fl (rnd : ℝ → ℝ) : T → ℝ
  | .leaf x => x
  | .node l r => rnd (l.fl rnd + r.fl rnd)

def T.flabs (rnd : ℝ → ℝ) : T → ℝ
  | .leaf x => |x|
  | .node l r => rnd (l.flabs rnd + r.flabs rnd)

theorem abs_nonneg' (t : T) : 0 ≤ t.abs := by
  induction t with
  | leaf x => exact abs_nonneg x
  | node l r hl hr => exact add_nonneg hl hr

theorem abs_sum_le (t : T) : |t.sum| ≤ t.abs := by
  induction t with
  | leaf x => exact le_refl _
  | node l r hl hr => exact (abs_add_le _ _).trans (add_le_add hl hr)

variable {rnd : ℝ → ℝ} {u : ℝ}

/-- The computed sum is within `(1 + u) ^ depth - 1` times the sum of the absolute values. -/
theorem error_by_exact (hu : 0 ≤ u) (h : ∀ x, |rnd x - x| ≤ u * |x|) (t : T) :
    |t.fl rnd - t.sum| ≤ ((1 + u) ^ t.depth - 1) * t.abs := by
  induction t with
  | leaf x => simp [T.fl, T.sum, T.depth]
  | node l r hl hr =>
    set m := max l.depth r.depth with hm
    have h1 : (1 : ℝ) ≤ 1 + u := by linarith
    have pl : (1 + u) ^ l.depth ≤ (1 + u) ^ m := pow_le_pow_right₀ h1 (le_max_left _ _)
    have pr : (1 + u) ^ r.depth ≤ (1 + u) ^ m := pow_le_pow_right₀ h1 (le_max_right _ _)
    have al := abs_nonneg' l
    have ar := abs_nonneg' r
    have el : |l.fl rnd - l.sum| ≤ ((1 + u) ^ m - 1) * l.abs :=
      hl.trans (mul_le_mul_of_nonneg_right (by linarith) al)
    have er : |r.fl rnd - r.sum| ≤ ((1 + u) ^ m - 1) * r.abs :=
      hr.trans (mul_le_mul_of_nonneg_right (by linarith) ar)
    set E := ((1 + u) ^ m - 1) * (l.abs + r.abs) with hE
    have e2 : |(l.fl rnd + r.fl rnd) - (l.sum + r.sum)| ≤ E := by
      have : (l.fl rnd + r.fl rnd) - (l.sum + r.sum) = (l.fl rnd - l.sum) + (r.fl rnd - r.sum) := by ring
      rw [this, hE, mul_add]
      exact (abs_add_le _ _).trans (add_le_add el er)
    have s2 : |l.sum + r.sum| ≤ l.abs + r.abs :=
      (abs_add_le _ _).trans (add_le_add (abs_sum_le l) (abs_sum_le r))
    have f2 : |l.fl rnd + r.fl rnd| ≤ (l.abs + r.abs) + E := by
      have : l.fl rnd + r.fl rnd = (l.sum + r.sum) + ((l.fl rnd + r.fl rnd) - (l.sum + r.sum)) := by ring
      rw [this]
      exact (abs_add_le _ _).trans (add_le_add s2 e2)
    have g := h (l.fl rnd + r.fl rnd)
    have g2 : u * |l.fl rnd + r.fl rnd| ≤ u * ((l.abs + r.abs) + E) := mul_le_mul_of_nonneg_left f2 hu
    have key : |rnd (l.fl rnd + r.fl rnd) - (l.sum + r.sum)| ≤ u * ((l.abs + r.abs) + E) + E := by
      have : rnd (l.fl rnd + r.fl rnd) - (l.sum + r.sum) =
        (rnd (l.fl rnd + r.fl rnd) - (l.fl rnd + r.fl rnd)) + ((l.fl rnd + r.fl rnd) - (l.sum + r.sum)) := by ring
      rw [this]
      exact (abs_add_le _ _).trans (add_le_add (g.trans g2) e2)
    have fin : u * ((l.abs + r.abs) + E) + E = ((1 + u) ^ (m + 1) - 1) * (l.abs + r.abs) := by
      rw [hE, pow_succ]; ring
    simpa [T.fl, T.sum, T.abs, T.depth, ← hm, fin] using key

/-- The computed sum of the absolute values can be too small, but not below `(1 - u) ^ depth` times the exact one. -/
theorem flabs_ge (hu : 0 ≤ u) (hu1 : u ≤ 1) (h : ∀ x, |rnd x - x| ≤ u * |x|) (t : T) :
    0 ≤ t.flabs rnd ∧ (1 - u) ^ t.depth * t.abs ≤ t.flabs rnd := by
  induction t with
  | leaf x => simp [T.flabs, T.abs, T.depth]
  | node l r hl hr =>
    obtain ⟨l0, hl⟩ := hl
    obtain ⟨r0, hr⟩ := hr
    set m := max l.depth r.depth with hm
    have q0 : 0 ≤ 1 - u := by linarith
    have q1 : 1 - u ≤ 1 := by linarith
    have pl : (1 - u) ^ m ≤ (1 - u) ^ l.depth := pow_le_pow_of_le_one q0 q1 (le_max_left _ _)
    have pr : (1 - u) ^ m ≤ (1 - u) ^ r.depth := pow_le_pow_of_le_one q0 q1 (le_max_right _ _)
    have bl := (mul_le_mul_of_nonneg_right pl (abs_nonneg' l)).trans hl
    have br := (mul_le_mul_of_nonneg_right pr (abs_nonneg' r)).trans hr
    have s0 : 0 ≤ l.flabs rnd + r.flabs rnd := add_nonneg l0 r0
    have g := (abs_le.mp (h (l.flabs rnd + r.flabs rnd))).1
    rw [abs_of_nonneg s0] at g
    have low : (1 - u) * (l.flabs rnd + r.flabs rnd) ≤ rnd (l.flabs rnd + r.flabs rnd) := by linarith
    have mid : (1 - u) * ((1 - u) ^ m * (l.abs + r.abs)) ≤ (1 - u) * (l.flabs rnd + r.flabs rnd) :=
      mul_le_mul_of_nonneg_left (by rw [mul_add]; exact add_le_add bl br) q0
    refine ⟨(mul_nonneg q0 s0).trans low, ?_⟩
    have fin : (1 - u) ^ (m + 1) * (l.abs + r.abs) = (1 - u) * ((1 - u) ^ m * (l.abs + r.abs)) := by
      rw [pow_succ]; ring
    simp only [T.flabs, T.abs, T.depth, ← hm]
    rw [fin]
    exact mid.trans low

theorem pow_up (hu : 0 ≤ u) (d : ℕ) : (1 + u) ^ d * (1 - d * u) ≤ 1 := by
  induction d with
  | zero => simp
  | succ n ih =>
    have p : 0 ≤ (1 + u) ^ n := pow_nonneg (by linarith) n
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : (1 + u) * (1 - (n + 1) * u) ≤ 1 - n * u := by nlinarith [mul_nonneg n0 (mul_nonneg hu hu), mul_nonneg hu hu]
    calc (1 + u) ^ (n + 1) * (1 - ((n + 1 : ℕ) : ℝ) * u)
        = (1 + u) ^ n * ((1 + u) * (1 - (n + 1) * u)) := by push_cast; ring
      _ ≤ (1 + u) ^ n * (1 - n * u) := mul_le_mul_of_nonneg_left this p
      _ ≤ 1 := ih

/-- **The bound the kernel uses.** Only computed numbers on the right: the depth `h` of the tree and the computed sum of the absolute values. -/
theorem error_by_computed (hu : 0 ≤ u) (h : ∀ x, |rnd x - x| ≤ u * |x|) (t : T) (d : ℕ)
    (hd : t.depth ≤ d) (small : (d : ℝ) * u ≤ 1 / 1000) :
    |t.fl rnd - t.sum| ≤ 1.003 * (d * u) * t.flabs rnd := by
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · have : t.depth = 0 := by omega
    cases t with
    | leaf x => simp [T.fl, T.sum, hd0]
    | node l r => simp [T.depth] at this
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
  have hu1 : u ≤ 1 := by nlinarith
  set z := (d : ℝ) * u with hz
  have z0 : 0 ≤ z := mul_nonneg (by linarith) hu
  have a0 := abs_nonneg' t
  have up : (1 + u) ^ t.depth ≤ (1 + u) ^ d := pow_le_pow_right₀ (by linarith) hd
  have dn : (1 - u) ^ d ≤ (1 - u) ^ t.depth := pow_le_pow_of_le_one (by linarith) (by linarith) hd
  have bern : 1 - z ≤ (1 - u) ^ d := by
    have := one_add_mul_le_pow (a := -u) (by linarith) d
    have e : 1 + (d : ℝ) * (-u) = 1 - z := by rw [hz]; ring
    have e2 : (1 + -u) = 1 - u := by ring
    rw [e, e2] at this
    exact this
  have low : (1 - z) * t.abs ≤ t.flabs rnd :=
    (mul_le_mul_of_nonneg_right (bern.trans dn) a0).trans (flabs_ge hu hu1 h t).2
  have hp := pow_up hu d
  rw [← hz] at hp
  have e1 : |t.fl rnd - t.sum| ≤ ((1 + u) ^ d - 1) * t.abs :=
    (error_by_exact hu h t).trans (mul_le_mul_of_nonneg_right (by linarith) a0)
  have c : (1 + u) ^ d - 1 ≤ 1.0011 * z := by
    by_contra hc
    push_neg at hc
    nlinarith
  have e2 : t.abs ≤ 1.0011 * t.flabs rnd := by nlinarith
  calc |t.fl rnd - t.sum| ≤ ((1 + u) ^ d - 1) * t.abs := e1
    _ ≤ 1.0011 * z * t.abs := mul_le_mul_of_nonneg_right c a0
    _ ≤ 1.0011 * z * (1.0011 * t.flabs rnd) := mul_le_mul_of_nonneg_left e2 (by positivity)
    _ ≤ 1.003 * z * t.flabs rnd := by
      have f0 : 0 ≤ z * t.flabs rnd := mul_nonneg z0 (flabs_ge hu hu1 h t).1
      nlinarith

/-- **The decision.** If both ends of an interval that holds the exact sum round to the same number, that number is the exact sum rounded once. -/
theorem decided {β : Type*} [PartialOrder β] (R : ℝ → β) (mono : Monotone R) {S lo hi : ℝ}
    (h1 : lo ≤ S) (h2 : S ≤ hi) (same : R lo = R hi) : R S = R lo :=
  le_antisymm (same ▸ mono h2) (mono h1)

/-- `s - e` and `s + e` are themselves rounded: with one more `u` times `a` of room on each side they still hold the exact sum. -/
theorem ends_hold (hu : 0 ≤ u) (h : ∀ x, |rnd x - x| ≤ u * |x|) {s S e b : ℝ}
    (err : |s - S| ≤ b) (room : b + u * (|s| + e) ≤ e) (e0 : 0 ≤ e) :
    rnd (s - e) ≤ S ∧ S ≤ rnd (s + e) := by
  have g1 := abs_le.mp (h (s - e))
  have g2 := abs_le.mp (h (s + e))
  have b1 : |s - e| ≤ |s| + e := by have := abs_sub s e; rwa [abs_of_nonneg e0] at this
  have b2 : |s + e| ≤ |s| + e := by have := abs_add_le s e; rwa [abs_of_nonneg e0] at this
  have m1 := mul_le_mul_of_nonneg_left b1 hu
  have m2 := mul_le_mul_of_nonneg_left b2 hu
  have q := abs_le.mp err
  constructor <;> linarith [g1.2, g2.1, q.1, q.2]

end KC.TreeSum

#print axioms KC.TreeSum.error_by_computed
#print axioms KC.TreeSum.decided
#print axioms KC.TreeSum.ends_hold
