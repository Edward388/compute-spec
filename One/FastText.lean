import One.FastEnd
import One.FastAll
import One.GpuText

/-!
# The letters of the fast kernel, their meaning, and the way to the right matrix

A block of 256 threads computes one place. The control (loops, barriers, who writes which box) is a frame of fixed words with one meaning, `BlockRun`;
every formula in it is a tree that is printed and read back, and the end is a program of the small language, printed as C.
fp64 has the meaning of `Fp`: words, rules for finite results, and a compiler that may fuse a multiplication with the addition that follows.
-/

set_option linter.all false
set_option maxRecDepth 8000

namespace One.FastText
open One One.C One.Bits One.Block One.Gpu

/-! ## Formulas over a fixed table of leaves -/

class Voc (L O : Type) where
  lw : L → Word
  ow : O → Word
  ls : List L
  os : List O
  lr : ∀ a, ls.find? (fun b => decide (lw b = lw a)) = some a ∧ lw a ≠ ['('] ∧ goodB (lw a) = true
  or : ∀ a, os.find? (fun b => decide (ow b = ow a)) = some a ∧ goodB (ow a) = true

inductive Tr (L O : Type)
  | v (a : L)
  | bin (o : O) (a b : Tr L O)
  deriving DecidableEq, Repr

variable {L O : Type} [Voc L O]

def Tr.words : Tr L O → List Word
  | .v a => [Voc.lw O a]
  | .bin o a b => ['('] :: (a.words ++ Voc.ow L o :: (b.words ++ [[')']]))
def Tr.depth : Tr L O → ℕ
  | .v _ => 1
  | .bin _ a b => max a.depth b.depth + 1

def readTr : ℕ → List Word → Option (Tr L O × List Word)
  | 0, _ => none
  | _, [] => none
  | f + 1, w :: r =>
    if w = ['('] then
      (readTr f r).bind fun p =>
        match p.2 with
        | [] => none
        | o :: r => ((Voc.os L : List O).find? (fun b => decide (Voc.ow L b = o))).bind fun o => (readTr f r).bind fun q =>
          match q.2 with
          | [] => none
          | c :: r => if c = [')'] then some (.bin o p.1 q.1, r) else none
    else ((Voc.ls O : List L).find? (fun b => decide (Voc.lw O b = w))).map fun a => (.v a, r)

theorem readTr_words (e : Tr L O) : ∀ f r, e.depth ≤ f → readTr f (e.words ++ r) = some (e, r) := by
  induction e with
  | v a =>
    intro f r h
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [Tr.depth] at h; omega⟩
    simp only [Tr.words, List.cons_append, List.nil_append, readTr, if_neg (Voc.lr (O := O) a).2.1, (Voc.lr (O := O) a).1, Option.map_some]
  | bin o a b ha hb =>
    intro f r h
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [Tr.depth] at h; omega⟩
    simp only [Tr.depth] at h
    simp only [Tr.words, List.cons_append, List.append_assoc, readTr, if_true]
    rw [ha g _ (by omega)]; simp only [Option.bind_some, (Voc.or (L := L) o).1]
    rw [hb g _ (by omega)]; simp only [Option.bind_some, List.cons_append, List.nil_append, if_true]

theorem Tr.depth_le (e : Tr L O) : e.depth ≤ e.words.length := by
  induction e <;> simp only [Tr.depth, Tr.words, List.length_cons, List.length_append, List.length_nil] <;> omega

theorem Tr.good (e : Tr L O) : ∀ w ∈ e.words, Good w := by
  induction e with
  | v a => intro w hw; rw [Tr.words, List.mem_singleton] at hw; subst hw; exact good_of (Voc.lr (O := O) a).2.2
  | bin o a b ha hb =>
    intro w hw
    simp only [Tr.words, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | hw | rfl | hw | rfl
    · exact good_of (by decide)
    · exact ha w hw
    · exact good_of (Voc.or (L := L) o).2
    · exact hb w hw
    · exact good_of (by decide)

/-! ## Whole numbers of 64 bits -/

inductive WL | thread | block | first | rows | cols | n | i | k | h | c2 | c12 | c255 | c256
  deriving DecidableEq, Repr
def WL.word : WL → Word
  | .thread => "t".toList | .block => "(W)blockIdx.x".toList | .first => "first".toList | .rows => "rows".toList | .cols => "cols".toList | .n => "n".toList
  | .i => "i".toList | .k => "k".toList | .h => "h".toList | .c2 => "2".toList | .c12 => "12".toList | .c255 => "255".toList | .c256 => "256".toList
instance : Voc WL Gpu.Op where
  lw := WL.word
  ow := Op.word
  ls := [.thread, .block, .first, .rows, .cols, .n, .i, .k, .h, .c2, .c12, .c255, .c256]
  os := Op.all
  lr := by intro a; cases a <;> decide
  or := by intro a; cases a <;> decide
abbrev WT := Tr WL Gpu.Op

/-- what a thread or a block sees; the numbers stand for themselves -/
def wenv (F b t R C K i k h : ℕ) : WL → BitVec 64 := fun a => BitVec.ofNat 64 (match a with
  | .thread => t | .block => b | .first => F | .rows => R | .cols => C | .n => K | .i => i | .k => k | .h => h | .c2 => 2 | .c12 => 12 | .c255 => 255 | .c256 => 256)

def wrun (e : WL → BitVec 64) : WT → Option (BitVec 64)
  | .v a => some (e a)
  | .bin o a b => (wrun e a).bind fun x => (wrun e b).bind fun y => o.run x y

/-! ## fp64 -/

/-- the 16 digits of a word, so that the constant in the text cannot differ from the one in the theorem -/
def hex (u : ℕ) : List Char := (List.range 16).map fun j => Nat.digitChar (u / 16 ^ (15 - j) % 16)
def fpWord (u : ℕ) : Word := "FP(0x".toList ++ hex u ++ "ull)".toList

inductive DL | c | d | absp | x | y | k1 | ku | m | g | st | sth | at_ | ath
  deriving DecidableEq, Repr
def DL.word : DL → Word
  | .c => "c".toList | .d => "d".toList | .absp => "ABS(p)".toList | .x => "UP(xr[k])".toList | .y => "UP(yr[k])".toList
  | .k1 => fpWord K1 | .ku => fpWord KU | .m => "(double)m".toList | .g => "g".toList
  | .st => "sc[t]".toList | .sth => "sc[t+h]".toList | .at_ => "sd[t]".toList | .ath => "sd[t+h]".toList
inductive DO | add | sub | mul
  deriving DecidableEq, Repr
def DO.word : DO → Word
  | .add => ['+'] | .sub => ['-'] | .mul => ['*']
instance : Voc DL DO where
  lw := DL.word
  ow := DO.word
  ls := [.c, .d, .absp, .x, .y, .k1, .ku, .m, .g, .st, .sth, .at_, .ath]
  os := [.add, .sub, .mul]
  lr := by intro a; cases a <;> decide +kernel
  or := by intro a; cases a <;> decide
abbrev DT := Tr DL DO

example : fpWord K1 = "FP(0x3ff028f5c28f5c29ull)".toList ∧ fpWord KU = "FP(0x3ca0000000000000ull)".toList := by decide +kernel

variable {r : ℝ → ℝ}

/-- `fuse`: has the compiler fused `a + b * c` and `a - b * c`? -/
def drun (ch : Fp r) (fuse : Bool) (e : DL → ℕ) : DT → ℕ
  | .v a => e a
  | .bin .mul a b => ch.mul (drun ch fuse e a) (drun ch fuse e b)
  | .bin .add a (.bin .mul u w) => if fuse then ch.fma (drun ch fuse e u) (drun ch fuse e w) (drun ch fuse e a)
      else ch.add (drun ch fuse e a) (ch.mul (drun ch fuse e u) (drun ch fuse e w))
  | .bin .sub a (.bin .mul u w) => if fuse then ch.fnma (drun ch fuse e u) (drun ch fuse e w) (drun ch fuse e a)
      else ch.sub (drun ch fuse e a) (ch.mul (drun ch fuse e u) (drun ch fuse e w))
  | .bin .add a b => ch.add (drun ch fuse e a) (drun ch fuse e b)
  | .bin .sub a b => ch.sub (drun ch fuse e a) (drun ch fuse e b)

/-- the values of the leaves; what is not visible at a place is 0 there -/
structure Seen where
  c : ℕ := 0
  d : ℕ := 0
  absp : ℕ := 0
  x : ℕ := 0
  y : ℕ := 0
  m : ℕ := 0
  g : ℕ := 0
  st : ℕ := 0
  sth : ℕ := 0
  at_ : ℕ := 0
  ath : ℕ := 0
def Seen.env (s : Seen) : DL → ℕ
  | .c => s.c | .d => s.d | .absp => s.absp | .x => s.x | .y => s.y | .k1 => K1 | .ku => KU | .m => s.m | .g => s.g | .st => s.st | .sth => s.sth | .at_ => s.at_ | .ath => s.ath

/-! ## The kernel -/

structure FKernel where
  place : WT
  bound : WT
  xAt : WT
  yAt : WT
  prod : DT
  sum : DT
  abs : DT
  step : WT
  h0 : ℕ
  jc : DT
  jd : DT
  next : WT
  cnt : WT
  fac : DT
  lo : DT
  hi : DT
  vars : ℕ
  dec : CStm
  deriving DecidableEq, Repr

/-- the loop of thread t: `for (W k = t; k < n; k = step) { p = prod; c = sum; d = abs; }`; `j` counts the rounds; `none`: not at its end within `fuel` rounds -/
def lp (g : FKernel) (ch : Fp r) (fu : Fuse) (x y : ℕ → BitVec 16) (K t : ℕ) : ℕ → ℕ → BitVec 64 → ℕ × ℕ → Option (ℕ × ℕ)
  | 0, _, _, _ => none
  | fuel + 1, j, k, q =>
    if k.toNat < K then
      let X := ch.up (x k.toNat); let Y := ch.up (y k.toNat)
      let p := drun ch false { x := X, y := Y : Seen }.env g.prod
      let c := drun ch (fu.sum t j) { c := q.1, d := q.2, absp := ch.abs p, x := X, y := Y : Seen }.env g.sum
      let d := drun ch false { c := c, d := q.2, absp := ch.abs p, x := X, y := Y : Seen }.env g.abs
      (wrun (wenv 0 0 t 0 0 K 0 k.toNat 0) g.step).bind fun k => lp g ch fu x y K t fuel (j + 1) k (c, d)
    else some q

/-- `sc[t] = jc; sd[t] = jd;` -/
def joins (g : FKernel) (ch : Fp r) (p q : ℕ × ℕ) : ℕ × ℕ :=
  let c := drun ch false { st := p.1, sth := q.1, at_ := p.2, ath := q.2 : Seen }.env g.jc
  (c, drun ch false { st := c, sth := q.1, at_ := p.2, ath := q.2 : Seen }.env g.jd)

/-- `for (W h = h0; h != 0; h = next) { barrier; if (t < h) { sc[t] = jc; sd[t] = jd; } }`, S boxes in each array, B threads -/
inductive Halv (g : FKernel) (ch : Fp r) (B S : ℕ) : BitVec 64 → (ℕ → ℕ × ℕ) → (ℕ → ℕ × ℕ) → Prop
  | done (m) : Halv g ch B S 0 m m
  | next {h h' m m' m''} (h0 : h ≠ 0) (inside : h.toNat + h.toNat ≤ S) (a : After B (half (joins g ch) h.toNat) m m')
      (e : wrun (wenv 0 0 0 0 0 0 0 0 h.toNat) g.next = some h') (b : Halv g ch B S h' m' m'') : Halv g ch B S h m m''

/-- thread 0 at the end: the bound, the two ends, the decision, else the exact function -/
def fend (g : FKernel) (ch : Fp r) (fu : Fuse) (f : CFun) (x y : ℕ → BitVec 16) (K : ℕ) (v : ℕ × ℕ) : Option (BitVec 16) :=
  (wrun (wenv 0 0 0 0 0 K 0 0 0) g.cnt).bind fun m =>
    let G := drun ch false { m := ch.cvt m.toNat : Seen }.env g.fac
    let e := { c := v.1, d := v.2, g := G : Seen }.env
    let l := drun ch fu.lo e g.lo
    let h := drun ch fu.hi e g.hi
    let s : State 64 := ((State.start.setV 0 (BitVec.ofNat 64 l)).setV 1 (BitVec.ofNat 64 h)).setV 2 (BitVec.ofNat 64 v.2)
    if 4 < g.vars then (g.dec.run g.vars 1 s).bind fun s => if s.v 3 ≠ 0 then some ((s.v 4).setWidth 16) else f.answer 64 x y K else none

/-- **The meaning of one block** of B threads, block b of a launch that starts at place F; arrays of sx, sy, sz numbers; S boxes in each shared array.
`w`: what it writes. The relation holds for every order of the threads between two barriers and every start of the boxes; a race has no meaning. -/
def BlockRun (g : FKernel) (ch : Fp r) (f : CFun) (B S : ℕ) (x y : ℕ → BitVec 16) (sx sy sz F b R C K : ℕ) (w : Option (ℕ × BitVec 16)) : Prop :=
  ∃ i m, wrun (wenv F b 0 R C K 0 0 0) g.place = some i ∧ wrun (wenv F b 0 R C K i.toNat 0 0) g.bound = some m ∧
    if i.toNat < m.toNat then
      ∃ a a', wrun (wenv F b 0 R C K i.toNat 0 0) g.xAt = some a ∧ wrun (wenv F b 0 R C K i.toNat 0 0) g.yAt = some a' ∧
        a.toNat + K ≤ sx ∧ a'.toNat + K ≤ sy ∧ i.toNat < sz ∧ B ≤ S ∧
        ∃ (fu : Fuse) (own' : ℕ → ℕ × ℕ) (m0 m1 m2 : ℕ → ℕ × ℕ) (v : BitVec 16),
          (∀ t < B, ∃ fuel, lp g ch fu (fun j => x (a.toNat + j)) (fun j => y (a'.toNat + j)) K t fuel 0 (BitVec.ofNat 64 t) (0, 0) = some (own' t)) ∧
          After B (own own') m0 m1 ∧ Halv g ch B S (BitVec.ofNat 64 g.h0) m1 m2 ∧
          fend g ch fu f (fun j => x (a.toNat + j)) (fun j => y (a'.toNat + j)) K (m2 0) = some v ∧ w = some (i.toNat, v)
    else w = none

/-- the fast kernel -/
def fastK : FKernel where
  place := .bin .add (.v .first) (.v .block)
  bound := .bin .mul (.v .rows) (.v .cols)
  xAt := .bin .mul (.bin .div (.v .i) (.v .cols)) (.v .n)
  yAt := .bin .mul (.bin .mod (.v .i) (.v .cols)) (.v .n)
  prod := .bin .mul (.v .x) (.v .y)
  sum := .bin .add (.v .c) (.bin .mul (.v .x) (.v .y))
  abs := .bin .add (.v .d) (.v .absp)
  step := .bin .add (.v .k) (.v .c256)
  h0 := 128
  jc := .bin .add (.v .st) (.v .sth)
  jd := .bin .add (.v .at_) (.v .ath)
  next := .bin .div (.v .h) (.v .c2)
  cnt := .bin .add (.bin .div (.bin .add (.v .n) (.v .c255)) (.v .c256)) (.v .c12)
  fac := .bin .mul (.bin .mul (.v .k1) (.v .m)) (.v .ku)
  lo := .bin .sub (.v .c) (.bin .mul (.v .g) (.v .d))
  hi := .bin .add (.v .c) (.bin .mul (.v .g) (.v .d))
  vars := endS.vars
  dec := stm 64 1 endS .nil

/-! ## The meaning is the kernel of the theorem -/

theorem loop_rest (ch : Fp r) (fu : Fuse) (x y : ℕ → BitVec 16) (K t j : ℕ) (h : K ≤ t + 256 * j) : ∀ m, loop ch fu x y K t (j + m) = loop ch fu x y K t j
  | 0 => rfl
  | m + 1 => by
    rw [← Nat.add_assoc]
    show (if t + 256 * (j + m) < K then _ else loop ch fu x y K t (j + m)) = _
    rw [if_neg (by omega)]; exact loop_rest ch fu x y K t j h m

theorem lp_loop (ch : Fp r) (fu : Fuse) (x y : ℕ → BitVec 16) (K t : ℕ) (hK : K ≤ 2 ^ 20) (ht : t < 256) :
    ∀ m j, j + m = (K + 255) / 256 → lp fastK ch fu x y K t (m + 1) j (BitVec.ofNat 64 (t + 256 * j)) (loop ch fu x y K t j) = some (loop ch fu x y K t ((K + 255) / 256)) := by
  intro m
  induction m with
  | zero =>
    intro j hj
    have e : (BitVec.ofNat 64 (t + 256 * j)).toNat = t + 256 * j := lit64 _ (by omega)
    rw [lp, e, if_neg (by omega), ← hj]; rfl
  | succ m ih =>
    intro j hj
    have e : (BitVec.ofNat 64 (t + 256 * j)).toNat = t + 256 * j := lit64 _ (by omega)
    rw [lp, e]
    by_cases h : t + 256 * j < K
    · rw [if_pos h]
      have s : wrun (wenv 0 0 t 0 0 K 0 (t + 256 * j) 0) fastK.step = some (BitVec.ofNat 64 (t + 256 * (j + 1))) := by
        show some (BitVec.ofNat 64 (t + 256 * j) + BitVec.ofNat 64 256) = _
        rw [← BitVec.ofNat_add]; congr 2
      simp only [s, Option.bind_some]
      rw [← ih (j + 1) (by omega)]
      congr 1
      show _ = (if t + 256 * j < K then _ else _)
      rw [if_pos h]; rfl
    · rw [if_neg h, ← hj, loop_rest ch fu x y K t j (by omega)]

theorem lp_one (g : FKernel) (ch : Fp r) (fu : Fuse) (x y : ℕ → BitVec 16) (K t : ℕ) : ∀ f f' j k q a b,
    lp g ch fu x y K t f j k q = some a → lp g ch fu x y K t f' j k q = some b → a = b := by
  intro f
  induction f with
  | zero => intro f' j k q a b h; exact absurd h (by simp [lp])
  | succ f ih =>
    intro f' j k q a b h h'
    cases f' with
    | zero => exact absurd h' (by simp [lp])
    | succ f' =>
      rw [lp] at h h'
      by_cases c : k.toNat < K
      · rw [if_pos c] at h h'
        cases s : wrun (wenv 0 0 t 0 0 K 0 k.toNat 0) g.step with
        | none => simp [s] at h
        | some k' => simp only [s, Option.bind_some] at h h'; exact ih _ _ _ _ _ _ h h'
      · rw [if_neg c] at h h'; exact Option.some.inj (h.symm.trans h')

theorem joins_both (ch : Fp r) : joins fastK ch = both ch := rfl

theorem next_half (h : ℕ) (hh : h < 2 ^ 64) : wrun (wenv 0 0 0 0 0 0 0 0 h) fastK.next = some (BitVec.ofNat 64 (h / 2)) := by
  show (if BitVec.ofNat 64 2 = 0 then none else some (BitVec.ofNat 64 h / BitVec.ofNat 64 2)) = _
  rw [if_neg (by decide)]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, lit64 h hh, lit64 2 (by norm_num), lit64 _ (by omega)]

theorem halv_zero {g : FKernel} {ch : Fp r} {B S : ℕ} {m m' : ℕ → ℕ × ℕ} (h : Halv g ch B S 0 m m') : m = m' := by
  generalize e : (0 : BitVec 64) = z at h
  cases h with
  | done => rfl
  | next h0 => exact absurd e.symm h0

/-- the loop of the halvings runs through 2^(k-1), ..., 2, 1 -/
theorem halv_halves (ch : Fp r) : ∀ k ≤ 8, ∀ m m', Halv fastK ch 256 256 (BitVec.ofNat 64 (2 ^ k / 2)) m m' ↔ Halves (both ch) 256 k m m' := by
  intro k
  induction k with
  | zero =>
    intro _ m m'
    constructor
    · intro h; have := halv_zero (show Halv fastK ch 256 256 0 m m' from h); subst this; exact .done m
    · intro h; cases h; exact .done m
  | succ k ih =>
    intro hk m m'
    have p : 2 ^ k ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have p0 : 0 < 2 ^ k := by positivity
    have e : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ]; omega
    have n : (BitVec.ofNat 64 (2 ^ k)).toNat = 2 ^ k := lit64 _ (by omega)
    have z : BitVec.ofNat 64 (2 ^ k) ≠ 0 := by rw [ne_zero_iff, n]; omega
    rw [e]
    constructor
    · intro h
      generalize eh : BitVec.ofNat 64 (2 ^ k) = h1 at h
      cases h with
      | done => exact absurd eh z
      | next _ _ a s b =>
        subst eh
        rw [n] at a s
        rw [next_half _ (by omega)] at s
        have s := Option.some.inj s
        subst s
        exact .next a ((ih (by omega) _ _).1 b)
    · intro h
      cases h with
      | next a b => exact .next z (by rw [n]; omega) (by rw [n]; exact a) (by rw [n]; exact next_half _ (by omega)) ((ih (by omega) _ _).2 b)

theorem both_lt (ch : Fp r) {k : ℕ} {m m' : ℕ → ℕ × ℕ} (h : Halves (both ch) 256 (k + 1) m m') : (m' 0).2 < 2 ^ 64 := by
  induction k generalizing m with
  | zero =>
    cases h with
    | next a b =>
      cases b
      have := a.2.1 0 (by norm_num) 0 (by simp [half])
      rw [this]; simp only [half]; exact ch.add_lt _ _
  | succ k ih => cases h with | next a b => exact ih b

theorem fend_final (ch : Fp r) (fu : Fuse) (x y : ℕ → BitVec 16) (K : ℕ) (hK : K ≤ 2 ^ 20) (v : ℕ × ℕ) (hv : v.2 < 2 ^ 64) :
    fend fastK ch fu theC x y K v = final ch fu x y K v := by
  have c : wrun (wenv 0 0 0 0 0 K 0 0 0) fastK.cnt = some (BitVec.ofNat 64 ((K + 255) / 256 + 12)) := by
    show ((if BitVec.ofNat 64 256 = 0 then none else some ((BitVec.ofNat 64 K + BitVec.ofNat 64 255) / BitVec.ofNat 64 256)) : Option (BitVec 64)).bind
      (fun a => (some (BitVec.ofNat 64 12)).bind fun b => some (a + b)) = _
    rw [if_neg (by decide)]
    simp only [Option.bind_some]; congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_udiv, BitVec.toNat_add, lit64 K (by omega), lit64 255 (by norm_num), lit64 256 (by norm_num), lit64 12 (by norm_num), lit64 _ (by omega)]
    omega
  have ll : low ch fu K v < 2 ^ 64 := by unfold low; split_ifs; exacts [ch.fnma_lt _ _ _, ch.sub_lt _ _]
  have hl : high ch fu K v < 2 ^ 64 := by unfold high; split_ifs; exacts [ch.fma_lt _ _ _, ch.add_lt _ _]
  unfold fend
  rw [c, Option.bind_some, lit64 _ (by omega)]
  show (if 4 < endS.vars then ((stm 64 1 endS .nil).run endS.vars 1 (((State.start.setV 0 (BitVec.ofNat 64 (low ch fu K v))).setV 1 (BitVec.ofNat 64 (high ch fu K v))).setV 2 (BitVec.ofNat 64 v.2))).bind
    (fun s => if s.v 3 ≠ 0 then some ((s.v 4).setWidth 16) else theC.answer 64 x y K) else none) = _
  rw [if_pos (by decide), stm_run (by norm_num) (by norm_num) endS .nil _ le_rfl (by decide)]
  generalize hs : (((State.start.setV 0 (BitVec.ofNat 64 (low ch fu K v))).setV 1 (BitVec.ofNat 64 (high ch fu K v))).setV 2 (BitVec.ofNat 64 v.2) : State 64) = s
  have s0 : (s.v 0).toNat = low ch fu K v := by rw [← hs, setV_ne _ _ (by decide), setV_ne _ _ (by decide), setV_same, lit64 _ ll]
  have s1 : (s.v 1).toNat = high ch fu K v := by rw [← hs, setV_ne _ _ (by decide), setV_same, lit64 _ hl]
  have s2 : (s.v 2).toNat = v.2 := by rw [← hs, setV_same, lit64 _ hv]
  obtain ⟨a, b⟩ := endS_right 1 s
  rw [s0, s1, s2] at a; rw [s0] at b
  show (if (endS.run 1 s).v 3 ≠ 0 then some (((endS.run 1 s).v 4).setWidth 16) else theC.answer 64 x y K) = _
  unfold final
  by_cases h : enough (low ch fu K v) (high ch fu K v) v.2
  · rw [if_pos (a.2 h), if_pos h, b]
  · rw [if_neg fun q => h (a.1 q), if_neg h]

/-- **One block.** For its own place p = F + b it writes a value that `Ran` allows, or nothing if p is past the end. -/
theorem block_run (ch : Fp r) (x y : ℕ → BitVec 16) (F b R C K : ℕ) (hK : K ≤ 2 ^ 20) (hP : F + b < 2 ^ 64)
    (hRC : R * C < 2 ^ 64) (hR : R * K < 2 ^ 64) (hC : C * K < 2 ^ 64) (hR' : R < 2 ^ 64) (hC' : C < 2 ^ 64) (w : Option (ℕ × BitVec 16)) :
    BlockRun fastK ch theC 256 256 x y (R * K) (C * K) (R * C) F b R C K w ↔
      if F + b < R * C then ∃ v, w = some (F + b, v) ∧ Ran ch (fun j => x ((F + b) / C * K + j)) (fun j => y ((F + b) % C * K + j)) K v else w = none := by
  set p := F + b with hp
  have tp : (BitVec.ofNat 64 p).toNat = p := lit64 _ hP
  have e1 : wrun (wenv F b 0 R C K 0 0 0) fastK.place = some (BitVec.ofNat 64 p) := by
    show some (BitVec.ofNat 64 F + BitVec.ofNat 64 b) = _; rw [← BitVec.ofNat_add]
  have e2 : wrun (wenv F b 0 R C K p 0 0) fastK.bound = some (BitVec.ofNat 64 (R * C)) := by
    show some (BitVec.ofNat 64 R * BitVec.ofNat 64 C) = _; rw [← BitVec.ofNat_mul]
  have tRC : (BitVec.ofNat 64 (R * C)).toNat = R * C := lit64 _ hRC
  have start : BlockRun fastK ch theC 256 256 x y (R * K) (C * K) (R * C) F b R C K w ↔
      if p < R * C then ∃ a a', wrun (wenv F b 0 R C K p 0 0) fastK.xAt = some a ∧ wrun (wenv F b 0 R C K p 0 0) fastK.yAt = some a' ∧
        a.toNat + K ≤ R * K ∧ a'.toNat + K ≤ C * K ∧ p < R * C ∧ 256 ≤ 256 ∧
        ∃ (fu : Fuse) (own' : ℕ → ℕ × ℕ) (m0 m1 m2 : ℕ → ℕ × ℕ) (v : BitVec 16),
          (∀ t < 256, ∃ fuel, lp fastK ch fu (fun j => x (a.toNat + j)) (fun j => y (a'.toNat + j)) K t fuel 0 (BitVec.ofNat 64 t) (0, 0) = some (own' t)) ∧
          After 256 (own own') m0 m1 ∧ Halv fastK ch 256 256 (BitVec.ofNat 64 fastK.h0) m1 m2 ∧
          fend fastK ch fu theC (fun j => x (a.toNat + j)) (fun j => y (a'.toNat + j)) K (m2 0) = some v ∧ w = some (p, v) else w = none := by
    unfold BlockRun
    constructor
    · rintro ⟨i, m, h1, h2, h3⟩
      rw [e1] at h1; have h1 := Option.some.inj h1; subst h1
      rw [tp] at h2 h3
      rw [e2] at h2; have h2 := Option.some.inj h2; subst h2
      rwa [tRC] at h3
    · intro h
      refine ⟨_, _, e1, by rw [tp]; exact e2, ?_⟩
      rw [tp, tRC]; exact h
  rw [start]
  by_cases h : p < R * C
  swap
  · rw [if_neg h, if_neg h]
  rw [if_pos h, if_pos h]
  have c0 : 0 < C := by rcases Nat.eq_zero_or_pos C with c | c
                        · subst c; simp at h
                        · exact c
  have tC : (BitVec.ofNat 64 C).toNat = C := lit64 _ hC'
  have tK : (BitVec.ofNat 64 K).toNat = K := lit64 _ (by omega)
  have cn : BitVec.ofNat 64 C ≠ 0 := by rw [ne_zero_iff, tC]; omega
  have q1 : p / C < R := by rw [Nat.div_lt_iff_lt_mul c0]; exact h
  have q2 : p % C < C := Nat.mod_lt _ c0
  have m1 : p / C * K + K ≤ R * K := by have := Nat.mul_le_mul_right K (Nat.succ_le_of_lt q1); rw [Nat.succ_mul] at this; exact this
  have m2 : p % C * K + K ≤ C * K := by have := Nat.mul_le_mul_right K (Nat.succ_le_of_lt q2); rw [Nat.succ_mul] at this; exact this
  have e3 : wrun (wenv F b 0 R C K p 0 0) fastK.xAt = some (BitVec.ofNat 64 (p / C * K)) := by
    show ((if BitVec.ofNat 64 C = 0 then none else some (BitVec.ofNat 64 p / BitVec.ofNat 64 C)) : Option (BitVec 64)).bind (fun a => (some (BitVec.ofNat 64 K)).bind fun b => some (a * b)) = _
    rw [if_neg cn]; simp only [Option.bind_some]; congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_udiv, tp, tC, tK, lit64 _ (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  have e4 : wrun (wenv F b 0 R C K p 0 0) fastK.yAt = some (BitVec.ofNat 64 (p % C * K)) := by
    show ((if BitVec.ofNat 64 C = 0 then none else some (BitVec.ofNat 64 p % BitVec.ofNat 64 C)) : Option (BitVec 64)).bind (fun a => (some (BitVec.ofNat 64 K)).bind fun b => some (a * b)) = _
    rw [if_neg cn]; simp only [Option.bind_some]; congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_umod, tp, tC, tK, lit64 _ (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  have t3 : (BitVec.ofNat 64 (p / C * K)).toNat = p / C * K := lit64 _ (by omega)
  have t4 : (BitVec.ofNat 64 (p % C * K)).toNat = p % C * K := lit64 _ (by omega)
  have H := halv_halves ch 8 le_rfl
  constructor
  · rintro ⟨a, a', h1, h2, _, _, _, _, fu, o, m0, mm, m3, v, l, af, hv, fe, hw⟩
    rw [e3] at h1; have h1 := Option.some.inj h1; subst h1
    rw [e4] at h2; have h2 := Option.some.inj h2; subst h2
    simp only [t3, t4] at l fe
    have hv' := (H _ _).1 hv
    rw [fend_final ch fu _ _ K hK _ (both_lt ch hv')] at fe
    refine ⟨v, hw, fu, m0, mm, m3, ?_, hv', fe⟩
    refine ⟨own_apart _ _, fun t ht i hi => ?_, fun i hi => af.2.2 i hi⟩
    obtain ⟨fuel, hf⟩ := l t ht
    have := lp_one fastK ch fu _ _ K t _ _ _ _ _ _ _ hf (lp_loop ch fu (fun j => x (p / C * K + j)) (fun j => y (p % C * K + j)) K t hK ht _ 0 (Nat.zero_add _))
    rw [af.2.1 t ht i hi]; exact this
  · rintro ⟨v, hw, fu, m0, mm, m3, af, hv, fe⟩
    refine ⟨_, _, e3, e4, by rw [t3]; exact m1, by rw [t4]; exact m2, h, le_rfl, fu, _, m0, mm, m3, v, ?_, af, (H _ _).2 hv, ?_, hw⟩
    · intro t ht
      simp only [t3, t4]
      exact ⟨_, lp_loop ch fu (fun j => x (p / C * K + j)) (fun j => y (p % C * K + j)) K t hK ht _ 0 (Nat.zero_add _)⟩
    · simp only [t3, t4]
      rw [fend_final ch fu _ _ K hK _ (both_lt ch hv)]; exact fe

end One.FastText

#print axioms One.FastText.block_run
