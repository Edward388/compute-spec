import One.Round
import KC.DotFull

/-!
# From fp64 bits to bf16 bits, in whole numbers, and why two equal ends are enough

`round16` takes the 64 bits of an fp64 number and gives the bf16 number nearest to it, half to even, with whole-number steps only.
The numbers that are rounded to one and the same bf16 number form an interval without gaps (`Near.between`). So if both ends of an interval
that holds the exact sum are rounded to the same number, not 0, that number is the exact sum rounded once (`ends_decide`).
-/

namespace One

set_option maxRecDepth 8000

/-- `V` (in units 2^-133, not negative) is rounded to the size with number `m`: it lies between the middles to both neighbours, on a middle only if `m` is even. -/
structure Near (V : ℝ) (m : ℕ) : Prop where
  low : m = 0 ∨ ((mval (m - 1) : ℝ) + mval m) / 2 < V ∨ ((mval (m - 1) : ℝ) + mval m) / 2 = V ∧ m % 2 = 0
  high : 32640 ≤ m ∨ V < ((mval m : ℝ) + mval (m + 1)) / 2 ∨ V = ((mval m : ℝ) + mval (m + 1)) / 2 ∧ m % 2 = 0

/-- No gaps. -/
theorem Near.between {U V W : ℝ} {m : ℕ} (hU : Near U m) (hW : Near W m) (h1 : U ≤ V) (h2 : V ≤ W) : Near V m := by
  constructor
  · rcases hU.low with h | h | ⟨h, e⟩
    · exact .inl h
    · exact .inr (.inl (by linarith))
    · rcases h1.lt_or_eq with g | g
      · exact .inr (.inl (by linarith))
      · exact .inr (.inr ⟨by linarith, e⟩)
  · rcases hW.high with h | h | ⟨h, e⟩
    · exact .inl h
    · exact .inr (.inl (by linarith))
    · rcases h2.lt_or_eq with g | g
      · exact .inr (.inl (by linarith))
      · exact .inr (.inr ⟨by linarith, e⟩)

theorem mval_lt {a b : ℕ} (h : a < b) : (mval a : ℝ) < mval b := by exact_mod_cast mval_mono h
theorem mval_le {a b : ℕ} (h : a ≤ b) : (mval a : ℝ) ≤ mval b := by exact_mod_cast mval_mono.monotone h

/-- What is `Near` is `Rounded`, the word of the definition. -/
theorem Near.rounded {z : ℤ} {m : ℕ} (hm : m ≤ 32640) (h : Near ((z.natAbs : ℝ) / 2 ^ 133) m) : Rounded z (pack (decide (z < 0)) m) := by
  have c : ∀ a b : ℕ, (((a : ℝ) + b) / 2 < (z.natAbs : ℝ) / 2 ^ 133 ↔ (a + b) * 2 ^ 133 < 2 * z.natAbs) ∧
      ((z.natAbs : ℝ) / 2 ^ 133 < ((a : ℝ) + b) / 2 ↔ 2 * z.natAbs < (a + b) * 2 ^ 133) ∧
      ((z.natAbs : ℝ) / 2 ^ 133 = ((a : ℝ) + b) / 2 ↔ 2 * z.natAbs = (a + b) * 2 ^ 133) := by
    intro a b
    have p : (0:ℝ) < 2 ^ 133 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [lt_div_iff₀ p]
      constructor
      · intro g; have : ((a:ℝ) + b) * 2 ^ 133 < 2 * z.natAbs := by linarith
        exact_mod_cast this
      · intro g; have : ((a:ℝ) + b) * 2 ^ 133 < 2 * z.natAbs := by exact_mod_cast g
        linarith
    · rw [div_lt_iff₀ p]
      constructor
      · intro g; have : 2 * (z.natAbs:ℝ) < ((a:ℝ) + b) * 2 ^ 133 := by linarith
        exact_mod_cast this
      · intro g; have : 2 * (z.natAbs:ℝ) < ((a:ℝ) + b) * 2 ^ 133 := by exact_mod_cast g
        linarith
    · rw [div_eq_iff p.ne']
      constructor
      · intro g; have : 2 * (z.natAbs:ℝ) = ((a:ℝ) + b) * 2 ^ 133 := by linarith
        exact_mod_cast this
      · intro g; have : 2 * (z.natAbs:ℝ) = ((a:ℝ) + b) * 2 ^ 133 := by exact_mod_cast g
        linarith
  have lo : m = 0 ∨ (mval (m - 1) + mval m) * 2 ^ 133 < 2 * z.natAbs ∨ 2 * z.natAbs = (mval (m - 1) + mval m) * 2 ^ 133 ∧ m % 2 = 0 := by
    rcases h.low with g | g | ⟨g, e⟩
    · exact .inl g
    · exact .inr (.inl ((c _ _).1.1 g))
    · exact .inr (.inr ⟨(c _ _).2.2.1 g.symm, e⟩)
  have hi : 32640 ≤ m ∨ 2 * z.natAbs < (mval m + mval (m + 1)) * 2 ^ 133 ∨ 2 * z.natAbs = (mval m + mval (m + 1)) * 2 ^ 133 ∧ m % 2 = 0 := by
    rcases h.high with g | g | ⟨g, e⟩
    · exact .inl g
    · exact .inr (.inl ((c _ _).2.1.1 g))
    · exact .inr (.inr ⟨(c _ _).2.2.1 g, e⟩)
  clear h c
  have s0 := mval_step m
  have mm : min m 32640 = m := by omega
  rcases Nat.lt_or_ge z.natAbs (mval m * 2 ^ 133) with below | above
  · -- the left neighbour is the lower one
    have m1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with g | g
      · subst g; simp [mval] at below
      · exact g
    have s1 := mval_step (m - 1)
    rw [Nat.sub_add_cancel m1] at s1
    have r := rounded_of_picks (z := z) (b := m - 1) (m := m) (by omega) (by rw [Nat.sub_add_cancel m1]; exact below)
      (.inr ⟨by omega, by rw [Nat.sub_add_cancel m1]; omega⟩)
    rwa [mm] at r
  · rcases Nat.lt_or_ge m 32640 with g | g
    · have r := rounded_of_picks (z := z) (b := m) (m := m) above (by omega) (.inl ⟨rfl, by omega⟩)
      rwa [mm] at r
    · have m0 : m = 32640 := by omega
      obtain ⟨h1, h2, h3⟩ := place_ok z.natAbs
      obtain ⟨b0, b1⟩ := bracket h1 h2 h3
      have r := rounded_steps (z := z) h1 h2 h3 rfl
      have hd := Nat.div_add_mod z.natAbs (2 ^ place z.natAbs)
      have hl := Nat.mod_lt z.natAbs (show 0 < 2 ^ place z.natAbs by positivity)
      have up : z.natAbs < mval ((place z.natAbs - 133) * 128 + z.natAbs / 2 ^ place z.natAbs + 1) * 2 ^ 133 := by
        rw [b1, Nat.add_mul, one_mul, Nat.mul_comm]; omega
      have big : 32640 ≤ (place z.natAbs - 133) * 128 + z.natAbs / 2 ^ place z.natAbs := by
        by_contra q
        have := mval_mono.monotone (show (place z.natAbs - 133) * 128 + z.natAbs / 2 ^ place z.natAbs + 1 ≤ 32640 by omega)
        rw [m0] at above
        have := Nat.mul_le_mul_right (2 ^ 133) this
        omega
      rwa [Nat.min_eq_right (by omega), ← m0] at r

/-! ## The bits of an fp64 number -/

def dneg (u : ℕ) : Bool := decide (2 ^ 63 ≤ u)
def dexp (u : ℕ) : ℕ := max (u / 2 ^ 52 % 2 ^ 11) 1
def dman (u : ℕ) : ℕ := u % 2 ^ 52 + if u / 2 ^ 52 % 2 ^ 11 = 0 then 0 else 2 ^ 52

/-- The size of the number with bits `u` in units of 2^-133: `dman * 2^(dexp - 942)`. -/
noncomputable def dsize (u : ℕ) : ℝ := dman u * 2 ^ dexp u / 2 ^ 942
/-- Its value. -/
noncomputable def dval (u : ℕ) : ℝ := (if dneg u then -dsize u else dsize u) * KC.MeanFull.two (-133)

/-- How far the significand is moved to the right. -/
def move (u : ℕ) : ℕ := if 897 ≤ dexp u then 45 else min (942 - dexp u) 63
/-- The number of the size to which `u` is rounded; infinity is number 32640. -/
def index (u : ℕ) : ℕ :=
  let p := move u; let r := dman u % 2 ^ p
  min ((dexp u - 897) * 128 + dman u / 2 ^ p + if 2 ^ p < 2 * r ∨ 2 * r = 2 ^ p ∧ dman u / 2 ^ p % 2 = 1 then 1 else 0) 32640
/-- The bf16 bits. -/
def round16 (u : ℕ) : BitVec 16 := pack (dneg u) (index u)

theorem dman_lt (u : ℕ) : dman u < 2 ^ 53 := by
  have := Nat.mod_lt u (show 0 < 2 ^ 52 by norm_num)
  unfold dman; split <;> omega

theorem Near.cut {V : ℝ} {m : ℕ} (h : Near V m) (g : 32640 < m → (mval (m - 1) : ℝ) ≤ V) : Near V (min m 32640) := by
  rcases Nat.lt_or_ge 32640 m with c | c
  · rw [Nat.min_eq_right c.le]
    refine ⟨.inr (.inl ?_), .inl le_rfl⟩
    have a := mval_lt (show 32640 - 1 < 32640 by norm_num)
    have b := mval_le (show 32640 ≤ m - 1 by omega)
    have := g c
    linarith
  · rwa [Nat.min_eq_left c]

/-- One step of rounding: `M / 2^p` steps of size `2^k`, and what is left over. -/
theorem near_step {M p k : ℕ} (h : k = 0 ∨ 128 ≤ M / 2 ^ p) (h2 : M / 2 ^ p < 256) :
    Near ((M : ℝ) * 2 ^ k / 2 ^ p) (min (k * 128 + M / 2 ^ p + if 2 ^ p < 2 * (M % 2 ^ p) ∨ 2 * (M % 2 ^ p) = 2 ^ p ∧ M / 2 ^ p % 2 = 1 then 1 else 0) 32640) := by
  have hd := Nat.div_add_mod M (2 ^ p)
  have hl := Nat.mod_lt M (show 0 < 2 ^ p by positivity)
  set q := M / 2 ^ p
  set r := M % 2 ^ p
  have P : (0:ℝ) < 2 ^ p := by positivity
  have Q : (0:ℝ) < 2 ^ k := by positivity
  have v0 : (mval (k * 128 + q) : ℝ) = q * 2 ^ k := by rw [mval_split h2.le h]; push_cast; ring
  have v1 : (mval (k * 128 + q + 1) : ℝ) = (q + 1) * 2 ^ k := by rw [Nat.add_assoc, mval_split (by omega) (by omega)]; push_cast; ring
  have V : (M : ℝ) * 2 ^ k / 2 ^ p = q * 2 ^ k + (r / 2 ^ p) * 2 ^ k := by
    have : (M:ℝ) = 2 ^ p * q + r := by exact_mod_cast hd.symm
    rw [this]; field_simp
  have f0 : (0:ℝ) ≤ r / 2 ^ p := by positivity
  have f1 : (r:ℝ) / 2 ^ p < 1 := by rw [div_lt_one P]; exact_mod_cast hl
  have half1 : 2 ^ p < 2 * r → (1:ℝ) / 2 < r / 2 ^ p := fun g => by
    rw [lt_div_iff₀ P]; have : (2:ℝ) ^ p < 2 * r := by exact_mod_cast g
    linarith
  have half2 : 2 * r = 2 ^ p → (r:ℝ) / 2 ^ p = 1 / 2 := fun g => by
    rw [div_eq_iff P.ne']; have : 2 * (r:ℝ) = 2 ^ p := by exact_mod_cast g
    linarith
  have half3 : 2 * r < 2 ^ p → (r:ℝ) / 2 ^ p < 1 / 2 := fun g => by
    rw [div_lt_iff₀ P]; have : 2 * (r:ℝ) < 2 ^ p := by exact_mod_cast g
    linarith
  rw [V]
  generalize (r:ℝ) / 2 ^ p = f at *
  have fk : 0 ≤ f * 2 ^ k := mul_nonneg f0 Q.le
  apply Near.cut
  · split_ifs with c
    · refine ⟨.inr ?_, .inr (.inl ?_)⟩
      · rw [Nat.add_sub_cancel, v0, v1]
        rcases c with c | ⟨c, e⟩
        · left; nlinarith [half1 c]
        · right; exact ⟨by rw [half2 c]; ring, by omega⟩
      · have := mval_lt (Nat.lt_succ_self (k * 128 + q + 1))
        rw [v1] at this ⊢
        nlinarith
    · push Not at c
      rw [Nat.add_zero]
      constructor
      · rcases Nat.eq_zero_or_pos (k * 128 + q) with g | g
        · exact .inl g
        · refine .inr (.inl ?_)
          have := mval_lt (Nat.sub_lt g one_pos)
          rw [v0] at this ⊢
          linarith
      · right
        rw [v0, v1]
        rcases c.1.lt_or_eq with g | g
        · left; nlinarith [half3 g]
        · right; exact ⟨by rw [half2 g]; ring, by have := c.2 g; omega⟩
  · intro g
    have := mval_le (show k * 128 + q + (if 2 ^ p < 2 * r ∨ 2 * r = 2 ^ p ∧ q % 2 = 1 then 1 else 0) - 1 ≤ k * 128 + q by
      split_ifs
      · exact (Nat.add_sub_cancel _ _).le
      · exact Nat.sub_le _ _)
    rw [v0] at this
    linarith

/-- **`round16` rounds to nearest, half to even**, for every finite fp64 number, subnormal ones included. -/
theorem index_near (u : ℕ) : Near (dsize u) (index u) := by
  have hM := dman_lt u
  have E1 : 1 ≤ dexp u := le_max_right _ _
  unfold index move dsize
  rcases Nat.lt_or_ge (dexp u) 897 with h | h
  · simp only [show ¬ 897 ≤ dexp u by omega, if_false]
    rcases Nat.lt_or_ge 63 (942 - dexp u) with g | g
    · -- far below the smallest bf16 number
      have q0 : dman u / 2 ^ 63 = 0 := Nat.div_eq_of_lt (lt_trans hM (by norm_num))
      have r0 : dman u % 2 ^ 63 = dman u := Nat.mod_eq_of_lt (lt_trans hM (by norm_num))
      rw [Nat.min_eq_right g.le, q0, r0, show dexp u - 897 = 0 by omega]
      have no : ¬ (2 ^ 63 < 2 * dman u ∨ 2 * dman u = 2 ^ 63 ∧ 0 % 2 = 1) := by omega
      rw [if_neg no]
      refine ⟨.inl (by norm_num), .inr (.inl ?_)⟩
      have a : (dman u : ℝ) < 2 ^ 53 := by exact_mod_cast hM
      have b : (2:ℝ) ^ dexp u ≤ 2 ^ 878 := pow_le_pow_right₀ (by norm_num) (by omega)
      have m0 : mval 0 = 0 := by decide
      have m1 : mval 1 = 1 := by decide
      norm_num only [Nat.zero_mul, Nat.zero_add, Nat.zero_min, m0, m1]
      rw [div_lt_iff₀ (by positivity)]
      calc (dman u : ℝ) * 2 ^ dexp u ≤ 2 ^ 53 * 2 ^ 878 := mul_le_mul a.le b (by positivity) (by positivity)
        _ = 2 ^ 931 := by rw [← pow_add]
        _ < 2 ^ 941 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
        _ = _ := by
          have h942 : (2:ℝ) ^ 942 = 2 ^ 941 * 2 := pow_succ 2 941
          rw [h942]; generalize (2:ℝ) ^ 941 = c; ring
    · rw [Nat.min_eq_left g]
      have s := near_step (M := dman u) (p := 942 - dexp u) (k := 0) (.inl rfl) (by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        calc dman u < 2 ^ 53 := hM
          _ ≤ 256 * 2 ^ 46 := by norm_num
          _ ≤ 256 * 2 ^ (942 - dexp u) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have e : (dman u : ℝ) * 2 ^ dexp u / 2 ^ 942 = (dman u : ℝ) * 2 ^ 0 / 2 ^ (942 - dexp u) := by
        have : (2:ℝ) ^ 942 = 2 ^ (942 - dexp u) * 2 ^ dexp u := by rw [← pow_add]; congr 1; omega
        rw [this]; field_simp
      rw [e, show dexp u - 897 = 0 by omega]
      exact s
  · simp only [h, if_true]
    have big : 2 ^ 52 ≤ dman u := by
      unfold dexp at h; unfold dman
      rw [if_neg (by omega)]; omega
    have s := near_step (M := dman u) (p := 45) (k := dexp u - 897) (.inr (by omega)) (by omega)
    have e : (dman u : ℝ) * 2 ^ dexp u / 2 ^ 942 = (dman u : ℝ) * 2 ^ (dexp u - 897) / 2 ^ 45 := by
      have a : (2:ℝ) ^ dexp u = 2 ^ (dexp u - 897) * 2 ^ 897 := by rw [← pow_add]; congr 1; omega
      have b : (2:ℝ) ^ 942 = 2 ^ 45 * 2 ^ 897 := by rw [← pow_add]
      rw [a, b]; field_simp
    rw [e]
    exact s

theorem index_le (u : ℕ) : index u ≤ 32640 := Nat.min_le_right _ _

/-- **Equal ends are enough.** `l` and `h` are the bits of two fp64 numbers with the exact sum `z` (in units 2^-266) between them.
If `round16` gives the same bits for both and these are not a zero, they are `z` rounded once. -/
theorem ends_decide {l h : ℕ} {z : ℤ} (h1 : dval l ≤ z * KC.MeanFull.two (-266)) (h2 : z * KC.MeanFull.two (-266) ≤ dval h)
    (same : round16 l = round16 h) (nz : index l ≠ 0) : Rounded z (round16 l) := by
  have il := index_le l
  have ih := index_le h
  have im : index l = index h := by
    have := congrArg mag same
    unfold round16 at this
    rwa [mag_pack _ (by omega), mag_pack _ (by omega)] at this
  have sg : dneg l = dneg h := by
    have := congrArg neg same
    unfold round16 at this
    rwa [neg_pack _ (by omega), neg_pack _ (by omega)] at this
  have nl := index_near l
  have nh := index_near h
  rw [← im] at nh
  have t : (0:ℝ) < KC.MeanFull.two (-133) := KC.MeanFull.two_pos _
  have t2 : KC.MeanFull.two (-266) = KC.MeanFull.two (-133) / 2 ^ 133 := by
    rw [show (-266:ℤ) = -133 + -133 by norm_num, ← KC.MeanFull.two_add]
    have := KC.MeanFull.two_neg 133
    push_cast at this
    rw [show KC.MeanFull.two (-133) * KC.MeanFull.two (-133) = KC.MeanFull.two (-133) * (1 / 2 ^ 133) by rw [← this]]
    ring
  have Z : (z:ℝ) * KC.MeanFull.two (-266) = (z:ℝ) / 2 ^ 133 * KC.MeanFull.two (-133) := by rw [t2]; ring
  rw [Z] at h1 h2
  unfold dval at h1 h2
  have h1 := le_of_mul_le_mul_right h1 t
  have h2 := le_of_mul_le_mul_right h2 t
  have pos : ∀ {V : ℝ}, Near V (index l) → 0 < V := by
    intro V n
    have a := mval_lt (Nat.sub_lt (Nat.pos_of_ne_zero nz) one_pos)
    have b : (0:ℝ) ≤ mval (index l - 1) := Nat.cast_nonneg _
    rcases n.low with g | g | g
    · exact absurd g nz
    · linarith
    · linarith [g.1]
  have p1 := pos nl
  have p2 := pos nh
  have P : (0:ℝ) < 2 ^ 133 := by positivity
  unfold round16
  rw [← sg] at h2
  cases s : dneg l
  · simp only [s, Bool.false_eq_true, if_false] at h1 h2
    have z0 : 0 < (z:ℝ) := by
      have : 0 < (z:ℝ) / 2 ^ 133 := by linarith
      exact (div_pos_iff_of_pos_right P).1 this
    have z1 : 0 < z := by exact_mod_cast z0
    have a : ((z.natAbs : ℕ) : ℝ) = z := by
      have : ((z.natAbs : ℕ) : ℤ) = z := by omega
      rw [← Int.cast_natCast, this]
    have r := (nl.between nh h1 h2)
    rw [← a] at r
    have r := r.rounded il
    rwa [decide_eq_false (by omega)] at r
  · simp only [s, if_true] at h1 h2
    have z0 : (z:ℝ) < 0 := by
      have : (z:ℝ) / 2 ^ 133 < 0 := by linarith
      by_contra q
      have := div_nonneg (not_lt.1 q) P.le
      linarith
    have z1 : z < 0 := by exact_mod_cast z0
    have a : ((z.natAbs : ℕ) : ℝ) = -z := by
      have : ((z.natAbs : ℕ) : ℤ) = -z := by omega
      rw [← Int.cast_natCast, this, Int.cast_neg]
    have r := (nh.between nl (V := -(z:ℝ) / 2 ^ 133) (by rw [neg_div]; linarith) (by rw [neg_div]; linarith))
    rw [← a] at r
    have r := r.rounded il
    rwa [decide_eq_true z1] at r

/-- the rounding tried on a few numbers: 1, the tie above 1 (down to even), a little more, the next tie (up to even), 2^-133, 2^-134 (tie, to 0), a little more, -1, the largest that stays finite, the first that does not -/
example : [0x3ff0000000000000, 0x3ff0100000000000, 0x3ff0100000000001, 0x3ff0300000000000, 0x37a0000000000000, 0x3790000000000000, 0x3790000000000001, 0xbff0000000000000,
    0x47efefffffffffff, 0x47eff00000000000].map (fun u => (round16 u).toNat) = [0x3f80, 0x3f80, 0x3f81, 0x3f82, 1, 0, 1, 0xbf80, 0x7f7f, 0x7f80] := by decide +kernel

end One

#print axioms One.index_near
#print axioms One.ends_decide
