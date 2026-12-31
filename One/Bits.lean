import One.Block
import One.Fast

/-!
# The fast plan on the 64 bits that the chip has, with infinities and NaN

`Fp` says what the chip and the compiler have to do: five operations on 64-bit words. It is a hypothesis of the theorems, not an axiom.
Each rule speaks only about results that are finite. That is enough: the program looks at the exponents of both ends, and if both ends are
finite, then so is everything that went into them (`Fp.add_ok` and the others), so no infinity and no NaN was among the inputs.
-/

namespace One.Bits

open KC.TreeSum KC.MeanFull KC.DotFull One.Block

/-- neither infinite nor NaN: the exponent field is not full -/
def dfin (u : ℕ) : Prop := u / 2 ^ 52 % 2 ^ 11 ≠ 2047

/-- fp64 as IEEE 754 describes it, to nearest. If a result is finite, the operands were, and it is the exact result rounded. -/
structure Fp (r : ℝ → ℝ) where
  round : F64 r
  add : ℕ → ℕ → ℕ
  sub : ℕ → ℕ → ℕ
  mul : ℕ → ℕ → ℕ
  abs : ℕ → ℕ
  /-- a bf16 number taken over to fp64 -/
  up : BitVec 16 → ℕ
  /-- a whole number taken over to fp64 -/
  cvt : ℕ → ℕ
  /-- fused: `a * b + s` and `s - a * b`, rounded once -/
  fma : ℕ → ℕ → ℕ → ℕ
  fnma : ℕ → ℕ → ℕ → ℕ
  add_ok : ∀ a b, dfin (add a b) → dfin a ∧ dfin b ∧ dval (add a b) = r (dval a + dval b)
  sub_ok : ∀ a b, dfin (sub a b) → dfin a ∧ dfin b ∧ dval (sub a b) = r (dval a - dval b)
  mul_ok : ∀ a b, dfin (mul a b) → dfin a ∧ dfin b ∧ dval (mul a b) = r (dval a * dval b)
  abs_ok : ∀ a, dfin (abs a) → dfin a ∧ dval (abs a) = |dval a|
  up_ok : ∀ a, dfin (up a) → Finite a ∧ dval (up a) = val a
  cvt_ok : ∀ k ≤ 2 ^ 53, dval (cvt k) = k
  fma_ok : ∀ a b s, dfin (fma a b s) → dfin a ∧ dfin b ∧ dfin s ∧ dval (fma a b s) = r (dval a * dval b + dval s)
  fnma_ok : ∀ a b s, dfin (fnma a b s) → dfin a ∧ dfin b ∧ dfin s ∧ dval (fnma a b s) = r (dval s - dval a * dval b)
  /-- the results are words of 64 bits -/
  add_lt : ∀ a b, add a b < 2 ^ 64
  sub_lt : ∀ a b, sub a b < 2 ^ 64
  fma_lt : ∀ a b s, fma a b s < 2 ^ 64
  fnma_lt : ∀ a b s, fnma a b s < 2 ^ 64

/-- Where a multiplication is followed by an addition the compiler may have fused the two: in the loop, for each thread and round on its own (a compiler may
unroll and treat the copies differently), and at the two ends. The program does not know; the theorems hold for every choice. -/
structure Fuse where
  sum : ℕ → ℕ → Bool
  lo : Bool
  hi : Bool

variable {r : ℝ → ℝ}

theorem dval_zero : dval 0 = 0 := by
  have : dman 0 = 0 := by decide
  unfold dval dsize; rw [this]; simp

/-! ## One thread's loop -/

/-- `for (k = t; k < n; k += 256) { p = up(x[k]) * up(y[k]); s = s + p; a = a + |p|; }` after `m` rounds, both words -/
def loop (c : Fp r) (f : Fuse) (x y : ℕ → BitVec 16) (n t : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | m + 1 => let q := loop c f x y n t m
      if t + 256 * m < n then
        let p := c.mul (c.up (x (t + 256 * m))) (c.up (y (t + 256 * m)))
        (if f.sum t m then c.fma (c.up (x (t + 256 * m))) (c.up (y (t + 256 * m))) q.1 else c.add q.1 p, c.add q.2 (c.abs p))
      else q

/-- What holds for a pair of words (s, a) that stands for the tree `t`; `φ`: the inputs below it are finite. -/
def Holds (r : ℝ → ℝ) (t : T × Prop) (v : ℕ × ℕ) : Prop :=
  (dfin v.1 → t.2 ∧ dval v.1 = t.1.fl r) ∧ (dfin v.2 → dval v.2 = t.1.flabs r)

/-- the products as real numbers, rounded as the chip does -/
noncomputable def prods (r : ℝ → ℝ) (x y : ℕ → BitVec 16) (i : ℕ) : ℝ := r (val (x i) * val (y i))

theorem loop_holds (c : Fp r) (f : Fuse) (x y : ℕ → BitVec 16) (n t m : ℕ) :
    Holds r (chain (prods r x y) n t m, ∀ j < m, t + 256 * j < n → Finite (x (t + 256 * j)) ∧ Finite (y (t + 256 * j))) (loop c f x y n t m) := by
  induction m with
  | zero =>
    refine ⟨fun _ => ⟨fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩, fun _ => ?_⟩
    · exact dval_zero
    · show dval 0 = |(0:ℝ)|
      rw [dval_zero, abs_zero]
  | succ m ih =>
    unfold Holds at ih ⊢
    obtain ⟨h1, h2⟩ := ih
    simp only [loop, chain_succ]
    by_cases q : t + 256 * m < n
    · simp only [if_pos q]
      constructor
      · intro w
        have key : dfin (loop c f x y n t m).1 ∧ dfin (c.up (x (t + 256 * m))) ∧ dfin (c.up (y (t + 256 * m))) ∧
            dval (if f.sum t m then c.fma (c.up (x (t + 256 * m))) (c.up (y (t + 256 * m))) (loop c f x y n t m).1
              else c.add (loop c f x y n t m).1 (c.mul (c.up (x (t + 256 * m))) (c.up (y (t + 256 * m)))))
              = r (dval (loop c f x y n t m).1 + r (dval (c.up (x (t + 256 * m))) * dval (c.up (y (t + 256 * m))))) := by
          split_ifs at w ⊢
          · obtain ⟨g1, g2, f1, e⟩ := c.fma_ok _ _ _ w
            refine ⟨f1, g1, g2, ?_⟩
            obtain ⟨x1, x2⟩ := c.up_ok _ g1
            obtain ⟨y1, y2⟩ := c.up_ok _ g2
            rw [e, x2, y2, fused_same c.round x1 y1, add_comm]
          · obtain ⟨f1, f2, e⟩ := c.add_ok _ _ w
            obtain ⟨g1, g2, e2⟩ := c.mul_ok _ _ f2
            exact ⟨f1, g1, g2, by rw [e, e2]⟩
        obtain ⟨f1, g1, g2, e⟩ := key
        obtain ⟨x1, x2⟩ := c.up_ok _ g1
        obtain ⟨y1, y2⟩ := c.up_ok _ g2
        obtain ⟨a1, a2⟩ := h1 f1
        refine ⟨fun j hj hn => ?_, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with l | l
          · exact a1 j l hn
          · subst l; exact ⟨x1, y1⟩
        · show dval (if f.sum t m then _ else _) = r (T.fl r _ + prods r x y _)
          rw [e, x2, y2, a2]; rfl
      · intro f
        obtain ⟨f1, f2, e⟩ := c.add_ok _ _ f
        obtain ⟨f3, e3⟩ := c.abs_ok _ f2
        obtain ⟨g1, g2, e2⟩ := c.mul_ok _ _ f3
        show dval (c.add _ _) = r (T.flabs r _ + |prods r x y _|)
        rw [e, e3, e2, (c.up_ok _ g1).2, (c.up_ok _ g2).2, h2 f1]; rfl
    · simp only [if_neg q]
      refine ⟨fun f => ⟨fun j hj hn => ?_, (h1 f).2⟩, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with l | l
      · exact (h1 f).1 j l hn
      · subst l; exact absurd hn q

/-! ## The halvings -/

def join (a b : T × Prop) : T × Prop := (.node a.1 b.1, a.2 ∧ b.2)
def joined : ℕ → (ℕ → T × Prop) → T × Prop
  | 0, f => f 0
  | k + 1, f => joined k fun t => join (f t) (f (t + 2 ^ k))

theorem joined_fst (k : ℕ) (f : ℕ → T × Prop) : (joined k f).1 = rounds k fun t => (f t).1 := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [joined, rounds]; rw [ih]; rfl

theorem joined_snd (k : ℕ) (f : ℕ → T × Prop) (h : (joined k f).2) : ∀ t < 2 ^ k, (f t).2 := by
  induction k generalizing f with
  | zero => intro t ht; have : t = 0 := by simpa using ht
            subst this; exact h
  | succ k ih =>
    have g := ih _ h
    intro t ht
    rw [pow_succ] at ht
    rcases Nat.lt_or_ge t (2 ^ k) with l | l
    · exact (g t l).1
    · have := (g (t - 2 ^ k) (by omega)).2
      rwa [Nat.sub_add_cancel l] at this

/-- both boxes of a round: `S[t] = S[t] + S[t + d]; A[t] = A[t] + A[t + d]` -/
def both (c : Fp r) (u v : ℕ × ℕ) : ℕ × ℕ := (c.add u.1 v.1, c.add u.2 v.2)

theorem Holds.join {c : Fp r} {a b : T × Prop} {u v : ℕ × ℕ} (h : Holds r a u) (g : Holds r b v) : Holds r (join a b) (both c u v) := by
  constructor
  · intro f
    obtain ⟨f1, f2, e⟩ := c.add_ok _ _ f
    refine ⟨⟨(h.1 f1).1, (g.1 f2).1⟩, ?_⟩
    show dval (c.add _ _) = r (T.fl r _ + T.fl r _)
    rw [e, (h.1 f1).2, (g.1 f2).2]
  · intro f
    obtain ⟨f1, f2, e⟩ := c.add_ok _ _ f
    show dval (c.add _ _) = r (T.flabs r _ + T.flabs r _)
    rw [e, h.2 f1, g.2 f2]

theorem halves_holds (c : Fp r) {B k : ℕ} (hB : 2 ^ k ≤ B) {m m' : ℕ → ℕ × ℕ} (h : Halves (both c) B k m m') (f : ℕ → T × Prop)
    (hm : ∀ t < 2 ^ k, Holds r (f t) (m t)) : Holds r (joined k f) (m' 0) := by
  induction k generalizing m f with
  | zero => cases h; exact hm 0 (by norm_num)
  | succ k ih =>
    cases h with
    | next a b =>
      have e : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      refine ih (by omega) b (fun t => Bits.join (f t) (f (t + 2 ^ k))) fun t ht => ?_
      have := a.2.1 t (by omega) t (by simp [half, ht])
      rw [this]
      have q := (hm t (by omega)).join (c := c) (hm (t + 2 ^ k) (by omega))
      simpa [half, ht] using q

/-! ## The two constants, as bits -/

theorem size_scale (m D : ℕ) : (m:ℝ) * 2 ^ D / 2 ^ 942 * two (-133) = m * two ((D:ℤ) - 1075) := by
  have a : (2:ℝ) ^ D = two D := (two_nat D).symm
  have b : (2:ℝ) ^ 942 = two 942 := by exact_mod_cast (two_nat 942).symm
  rw [a, b, div_mul_eq_mul_div, div_eq_iff (two_pos _).ne', mul_assoc, mul_assoc, two_add, two_add, show (D:ℤ) + -133 = (D:ℤ) - 1075 + 942 by ring]

/-- the fp64 number next to 1.01 -/
def K1 : ℕ := 0x3ff028f5c28f5c29
/-- 2^-53 -/
def KU : ℕ := 0x3ca0000000000000

theorem K1_near : Near101 (dval K1) := by
  have h1 : dneg K1 = false := by decide +kernel
  have h2 : dexp K1 = 1023 := by decide +kernel
  have h3 : dman K1 = 4548635623644201 := by decide +kernel
  have e : dval K1 = 4548635623644201 / 2 ^ 52 := by
    unfold dval dsize
    rw [h1, h2, h3]
    simp only [Bool.false_eq_true, if_false]
    rw [size_scale, show ((1023 : ℕ) : ℤ) - 1075 = -((52 : ℕ) : ℤ) by norm_num, two_neg]
    push_cast; ring
  unfold Near101
  rw [e]; constructor <;> norm_num

theorem KU_val : dval KU = two (-53) := by
  have h1 : dneg KU = false := by decide +kernel
  have h2 : dexp KU = 970 := by decide +kernel
  have h3 : dman KU = 2 ^ 52 := by decide +kernel
  unfold dval dsize
  rw [h1, h2, h3]
  simp only [Bool.false_eq_true, if_false]
  rw [size_scale, show ((2 ^ 52 : ℕ) : ℝ) = two 52 by rw [show (52:ℤ) = ((52:ℕ):ℤ) by norm_num, two_nat]; push_cast; ring, two_add]
  norm_num

/-! ## The end of the block -/

/-- `1.01 * (double)(h + 4) * 2^-53`, from left to right; `h + 4 = (n + 255) / 256 + 12` -/
def factor (c : Fp r) (n : ℕ) : ℕ := c.mul (c.mul K1 (c.cvt ((n + 255) / 256 + 12))) KU

/-- `s - factor * a` and `s + factor * a`, each fused or not -/
def low (c : Fp r) (f : Fuse) (n : ℕ) (v : ℕ × ℕ) : ℕ := if f.lo then c.fnma (factor c n) v.2 v.1 else c.sub v.1 (c.mul (factor c n) v.2)
def high (c : Fp r) (f : Fuse) (n : ℕ) (v : ℕ × ℕ) : ℕ := if f.hi then c.fma (factor c n) v.2 v.1 else c.add v.1 (c.mul (factor c n) v.2)

/-- What a finite end says. -/
theorem end_ok (c : Fp r) (n : ℕ) (n2 : n ≤ 2 ^ 40) {g s a l : ℕ} (hg : g = factor c n) {σ : ℝ → ℝ → ℝ}
    (h : dfin l → (dfin g ∧ dfin a ∧ dfin s ∧ dval l = r (σ (dval s) (dval g * dval a))) ∨
      ∃ p, p = c.mul g a ∧ dfin s ∧ dfin p ∧ dval l = r (σ (dval s) (dval p))) (f : dfin l) :
    dfin s ∧ dfin a ∧ ∃ e, Fence r (dval K1) ((n + 255) / 256 + 8) (dval a) e ∧ dval l = r (σ (dval s) e) := by
  have G : dfin g → dval g = coef r (dval K1) ((n + 255) / 256 + 8) := by
    intro fg
    rw [hg] at fg ⊢
    obtain ⟨b4, _, e4⟩ := c.mul_ok _ _ fg
    obtain ⟨_, _, e5⟩ := c.mul_ok _ _ b4
    show dval (c.mul _ _) = _
    rw [e4, e5, c.cvt_ok _ (by omega), KU_val]; rfl
  rcases h f with ⟨fg, fa, fs, e⟩ | ⟨p, hp, fs, fp, e⟩
  · exact ⟨fs, fa, _, .inr rfl, by rw [e, G fg]⟩
  · rw [hp] at fp e
    obtain ⟨fg, fa, e3⟩ := c.mul_ok _ _ fp
    exact ⟨fs, fa, _, .inl rfl, by rw [e, e3, G fg]⟩

/-- **From the bits of the inputs to the answer of the definition.** 256 threads, any order, any inputs, also infinities and NaN, and whichever
multiplications the compiler fuses with the addition that follows. If both ends are finite, are rounded to the same bits, these are not a zero,
and the sum of the absolute values is not 0, those bits are the answer. -/
theorem block_answers (c : Fp r) (f : Fuse) (x y : ℕ → BitVec 16) (n : ℕ) (n2 : n ≤ 2 ^ 40) {m m' m'' : ℕ → ℕ × ℕ}
    (a : After 256 (own fun t => loop c f x y n t ((n + 255) / 256)) m m') (b : Halves (both c) 256 8 m' m'')
    (l h : ℕ) (hl : l = low c f n (m'' 0)) (hh : h = high c f n (m'' 0))
    (fl : dfin l) (fh : dfin h) (a0 : dval (m'' 0).2 ≠ 0) (same : round16 l = round16 h) (nz : index l ≠ 0) :
    Answer (fun k : Fin n => x k) (fun k : Fin n => y k) (round16 l) := by
  have H := halves_holds c (by norm_num) b
    (fun t => (chain (prods r x y) n t ((n + 255) / 256), ∀ j < (n + 255) / 256, t + 256 * j < n → Finite (x (t + 256 * j)) ∧ Finite (y (t + 256 * j))))
    fun t ht => by
      have := a.2.1 t (by norm_num at ht; exact ht) t (by simp [own])
      rw [this]; exact loop_holds c f x y n t _
  have e := joined_fst 8 fun t => (chain (prods r x y) n t ((n + 255) / 256), ∀ j < (n + 255) / 256, t + 256 * j < n → Finite (x (t + 256 * j)) ∧ Finite (y (t + 256 * j)))
  subst hl hh
  obtain ⟨s1, a1, e1, F1, L1⟩ := end_ok c n n2 rfl (σ := fun s e => s - e) (fun fin => by
    unfold low at fin ⊢
    split_ifs at fin ⊢
    · obtain ⟨u, v, w, z⟩ := c.fnma_ok _ _ _ fin; exact .inl ⟨u, v, w, z⟩
    · obtain ⟨u, v, z⟩ := c.sub_ok _ _ fin; exact .inr ⟨_, rfl, u, v, z⟩) fl
  obtain ⟨_, _, e2, F2, L2⟩ := end_ok c n n2 rfl (σ := fun s e => s + e) (fun fin => by
    unfold high at fin ⊢
    split_ifs at fin ⊢
    · obtain ⟨u, v, w, z⟩ := c.fma_ok _ _ _ fin; exact .inl ⟨u, v, w, by rw [z, add_comm]⟩
    · obtain ⟨u, v, z⟩ := c.add_ok _ _ fin; exact .inr ⟨_, rfl, u, v, z⟩) fh
  obtain ⟨φ, S⟩ := H.1 s1
  have A := H.2 a1
  rw [e] at S A
  have fin : ∀ i < n, Finite (x i) ∧ Finite (y i) := fun i hi => by
    have := joined_snd 8 _ φ (i % 256) (by norm_num; exact Nat.mod_lt _ (by norm_num)) (i / 256) (by omega) (by omega)
    rwa [Nat.mod_add_div] at this
  exact fast_right c.round K1_near x y n n2 fin S A F1 F2 L1 L2 a0 same nz

end One.Bits

#print axioms One.Bits.block_answers
