import One.GpuText

/-!
# GPU files for every printed program: two kernel shapes, any types of the arrays

`GpuText` prints the kernel of the matrix product for 16-bit arrays. Here the same frame is printed with the types that each
printed program takes (`uint16_t` or `uint32_t` for the inputs, and for the answers), and with one of two kernels:

* `theKernel` (the dot shape): `z [ i ] = answer ( x + ( i / cols ) * n , y + ( i % cols ) * n , n )`
* `rowsKernel` (the rows shape): `z [ i ] = answer ( x + i * n , y + i * n , n )`; with `cols = 1` and `n = 1` it is one number
  at a time, with `n = K` one row of K numbers at a time.

Proved: the letters read back to the same kernel tree and the same numbers of the launch loop (`readGpuT_letters`), and for both
kernels, whatever the order of the threads, every place below `rows * cols` is written exactly once, by exactly one thread of one
launch, with the answer of the C function at its own offsets, no place past the end is touched, and no launch has 2^32 threads or
more (`rows_right`, `dot_right`). The answer of the C function at each place is a hypothesis (`hf`): it is whatever the proofs
of the printed C file say of the same tree.
-/

set_option linter.all false
set_option maxRecDepth 8000

namespace One.Gpu
open One One.C

/-! ## Types of the arrays -/

inductive T | u16 | u32
  deriving DecidableEq, Repr

def T.s : T → String | .u16 => "uint16_t" | .u32 => "uint32_t"
def T.sym : T → Sym | .u16 => .u16 | .u32 => .u32
def T.bits : T → ℕ | .u16 => 16 | .u32 => 32

def frame1T (a b : T) : List Word := (["extern", "\"C\"", "__global__", "void", "cells", "(", "const", a.s, "*restrict", "x", ",", "const", a.s, "*restrict", "y", ",",
  b.s, "*restrict", "z", ",", "W", "rows", ",", "W", "cols", ",", "W", "n", ",", "W", "first", ")", "{", "W", "i", "="] : List String).map String.toList
def frame5T (a b : T) : List Word := ([",", "n", ")", ";", "}", "}",
  "extern", "\"C\"", "int", "start_all", "(", "const", a.s, "*x", ",", "const", a.s, "*y", ",", b.s, "*z", ",", "W", "rows", ",", "W", "cols", ",", "W", "n", ")", "{",
  "for", "(", "W", "first", "=", "0", ";", "first", "<", "rows", "*", "cols", ";", "first", "+="] : List String).map String.toList

theorem frame_u16 : frame1T .u16 .u16 = frame1 ∧ frame5T .u16 .u16 = frame5 := ⟨rfl, rfl⟩

/-- a kernel file: the types of the inputs and of the answers, the kernel and the numbers of the loop -/
structure GpuFileT where
  a : T
  b : T
  g : GpuFile
  deriving DecidableEq, Repr

def GpuFileT.words (h : GpuFileT) : List Word :=
  frame1T h.a h.b ++ (h.g.k.place.words ++ (frame2 ++ (h.g.k.bound.words ++ (frame3 ++ (h.g.k.xAt.words ++ (frame4 ++ (h.g.k.yAt.words ++ (frame5T h.a h.b ++ number h.g.step ::
    (frame6 ++ number h.g.B :: (frame7 ++ number h.g.B' :: (frame8 ++ number h.g.G :: (frame9 ++ number h.g.G' :: (frame10 ++ number h.g.B'' :: frame11)))))))))))))

/-- the reader knows the two types, as `readBackT` does; it demands exactly the fixed words and reads the rest -/
def readWordsT (a b : T) (f : ℕ) (l : List Word) : Option GpuFileT :=
  (skip (frame1T a b) l).bind fun l => (readEx f l).bind fun p => (skip frame2 p.2).bind fun l => (readEx f l).bind fun q => (skip frame3 q.2).bind fun l => (readEx f l).bind fun c =>
  (skip frame4 c.2).bind fun l => (readEx f l).bind fun d => (skip (frame5T a b) d.2).bind fun l => (readNumber l).bind fun s => (skip frame6 s.2).bind fun l => (readNumber l).bind fun n1 =>
  (skip frame7 n1.2).bind fun l => (readNumber l).bind fun n2 => (skip frame8 n2.2).bind fun l => (readNumber l).bind fun n3 => (skip frame9 n3.2).bind fun l => (readNumber l).bind fun n4 =>
  (skip frame10 n4.2).bind fun l => (readNumber l).bind fun n5 => if n5.2 = frame11 then some ⟨a, b, ⟨⟨p.1, q.1, c.1, d.1⟩, s.1, n1.1, n2.1, n3.1, n4.1, n5.1⟩⟩ else none

theorem readWordsT_words (h : GpuFileT) (f : ℕ) (hf : h.words.length ≤ f) : readWordsT h.a h.b f h.words = some h := by
  have h1 := h.g.k.place.depth_le; have h2 := h.g.k.bound.depth_le; have h3 := h.g.k.xAt.depth_le; have h4 := h.g.k.yAt.depth_le
  have hl : h.g.k.place.words.length + h.g.k.bound.words.length + h.g.k.xAt.words.length + h.g.k.yAt.words.length ≤ h.words.length := by
    simp only [GpuFileT.words, List.length_append, List.length_cons]; omega
  unfold readWordsT GpuFileT.words
  rw [skip_append, Option.bind_some, readEx_words _ f _ (by omega), Option.bind_some, skip_append, Option.bind_some, readEx_words _ f _ (by omega), Option.bind_some,
    skip_append, Option.bind_some, readEx_words _ f _ (by omega), Option.bind_some, skip_append, Option.bind_some, readEx_words _ f _ (by omega), Option.bind_some,
    skip_append, Option.bind_some, readNumber_cons, Option.bind_some, skip_append, Option.bind_some, readNumber_cons, Option.bind_some,
    skip_append, Option.bind_some, readNumber_cons, Option.bind_some, skip_append, Option.bind_some, readNumber_cons, Option.bind_some,
    skip_append, Option.bind_some, readNumber_cons, Option.bind_some, skip_append, Option.bind_some, readNumber_cons, Option.bind_some, if_pos rfl]

theorem framesT_good (a b : T) : ∀ l ∈ [frame1T a b, frame2, frame3, frame4, frame5T a b, frame6, frame7, frame8, frame9, frame10, frame11], ∀ w ∈ l, Good w := by
  have h : ∀ a b : T, ([frame1T a b, frame2, frame3, frame4, frame5T a b, frame6, frame7, frame8, frame9, frame10, frame11].all fun l => l.all goodB) = true := by
    intro a b; cases a <;> cases b <;> decide +kernel
  intro l hl w hw
  exact good_of (List.all_eq_true.1 (List.all_eq_true.1 (h a b) l hl) w hw)

theorem GpuFileT.good (F : GpuFileT) : ∀ w ∈ F.words, Good w := by
  have f := framesT_good F.a F.b
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at f
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := f
  intro w hw
  simp only [GpuFileT.words, List.mem_append, List.mem_cons] at hw
  rcases hw with h | h | h | h | h | h | h | h | h | rfl | h | rfl | h | rfl | h | rfl | h | rfl | h | rfl | h
  exacts [f1 w h, F.g.k.place.good w h, f2 w h, F.g.k.bound.good w h, f3 w h, F.g.k.xAt.good w h, f4 w h, F.g.k.yAt.good w h, f5 w h, number_good _, f6 w h, number_good _, f7 w h, number_good _,
    f8 w h, number_good _, f9 w h, number_good _, f10 w h, number_good _, f11 w h]

/-- **the text of the kernel and of the loop that starts it** -/
def GpuFileT.letters (h : GpuFileT) : List Char := text h.words

/-- **a text read as a kernel and its loop, for the two types** -/
def readGpuT (a b : T) (l : List Char) : Option GpuFileT := let w := words [] l; readWordsT a b w.length w

/-- **Printing loses nothing.** -/
theorem readGpuT_letters (h : GpuFileT) : readGpuT h.a h.b h.letters = some h := by
  unfold readGpuT GpuFileT.letters
  rw [words_text _ h.good]; exact readWordsT_words h _ le_rfl

/-! ## The second kernel -/

/-- one place at a time: z [ i ] = answer ( x + i * n , y + i * n , n ) -/
def rowsKernel : Kernel where
  place := .bin .add (.v .first) (.bin .add (.bin .mul (.v .block) (.v .size)) (.v .thread))
  bound := .bin .mul (.v .rows) (.v .cols)
  xAt := .bin .mul (.v .i) (.v .n)
  yAt := .bin .mul (.v .i) (.v .n)

/-- the file for a chip card, a kernel and two types -/
def gpuFileT (a b : T) (k : Kernel) (c : Card) : GpuFileT := ⟨a, b, ⟨k, c.G * c.B, c.B, c.B, c.G, c.G, c.B⟩⟩

/-! ## Meaning, with any widths of the inputs (I) and of the answers (O) -/

/-- What one thread does, as `Kernel.run`, with the C function's meaning for I-bit inputs and O-bit answers. -/
def Kernel.runW (k : Kernel) (f : CFun) (I O : ℕ) (x y : ℕ → BitVec I) (sx sy sz : ℕ) (e : Env) : Option (Option (ℕ × BitVec O)) :=
  (k.place.run e).bind fun i =>
    let e := Function.update e .i i
    (k.bound.run e).bind fun m =>
      if i.toNat < m.toNat then
        (k.xAt.run e).bind fun a => (k.yAt.run e).bind fun b =>
          if a.toNat + (e .n).toNat ≤ sx ∧ b.toNat + (e .n).toNat ≤ sy ∧ i.toNat < sz then
            (f.answerW 64 I O (fun j => x (a.toNat + j)) (fun j => y (b.toNat + j)) (e .n).toNat).map fun r => some (i.toNat, r)
          else none
      else some none

/-- the memory after the threads of a list have written, one after another -/
def writesW {α : Type} (w : List (Option (ℕ × α))) (z : ℕ → α) : ℕ → α :=
  w.foldl (fun z a => match a with | none => z | some (p, r) => Function.update z p r) z

theorem writesW_value {α : Type} (V : ℕ → α) (N : ℕ) (L : List ℕ) : ∀ z : ℕ → α, ∀ q,
    writesW (L.map fun p => if p < N then some (p, V p) else none) z q = if q ∈ L ∧ q < N then V q else z q := by
  induction L with
  | nil => intro z q; simp [writesW]
  | cons a L ih =>
    intro z q
    have s : writesW ((a :: L).map fun p => if p < N then some (p, V p) else none) z q
        = writesW (L.map fun p => if p < N then some (p, V p) else none) (if a < N then Function.update z a (V a) else z) q := by
      unfold writesW; rw [List.map_cons, List.foldl_cons]; split_ifs <;> rfl
    rw [s, ih]
    by_cases h1 : q ∈ L ∧ q < N
    · rw [if_pos h1, if_pos ⟨List.mem_cons_of_mem _ h1.1, h1.2⟩]
    · rw [if_neg h1]
      by_cases ha : a < N
      · rw [if_pos ha]
        by_cases hq : q = a
        · subst hq; simp [ha]
        · rw [Function.update_of_ne hq, if_neg]; rintro ⟨m, l⟩; rcases List.mem_cons.1 m with r | r; exacts [hq r, h1 ⟨r, l⟩]
      · rw [if_neg ha, if_neg]; rintro ⟨m, l⟩; rcases List.mem_cons.1 m with r | r; exacts [ha (r ▸ l), h1 ⟨r, l⟩]

/-- **All threads, in any order.** If each thread of the plan writes the value of its own place (or nothing past the end),
then after all of them, in any order, every place below N holds its value and nothing else is touched. -/
theorem any_order {O : Type} (c : Card) (N : ℕ) (run : Id → Option (Option (ℕ × O))) (V : ℕ → O)
    (one : ∀ q : Id, q.l ∈ plan c N → q.b < q.l.blocks → q.t < c.B → run q = some (if q.place c < N then some (q.place c, V (q.place c)) else none))
    (z : ℕ → O) (order : List Id) (ho : Complete c N order) :
    ∃ w, order.mapM run = some w ∧ (∀ p, p < N → writesW w z p = V p) ∧ ∀ p, N ≤ p → writesW w z p = z p := by
  have all : ∀ L : List Id, (∀ q ∈ L, q ∈ order) → L.mapM run = some ((L.map (Id.place c)).map fun p => if p < N then some (p, V p) else none) := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons a L ih =>
      intro h
      obtain ⟨h1, h2, h3⟩ := (ho a).1 (h a List.mem_cons_self)
      rw [List.mapM_cons, one a h1 h2 h3, ih fun q hq => h q (List.mem_cons_of_mem _ hq)]; rfl
  refine ⟨_, all order fun _ h => h, ?_, ?_⟩
  · intro p hp
    obtain ⟨l, hl, b, hb, t, ht, e⟩ := plan_reaches c N p hp
    rw [writesW_value, if_pos ⟨List.mem_map.2 ⟨⟨l, b, t⟩, (ho _).2 ⟨hl, hb, ht⟩, e⟩, hp⟩]
  · intro p hp
    rw [writesW_value, if_neg (by omega)]

/-- **One thread of the rows kernel**: it always has a meaning, and writes the answer of its own place or nothing past the end. -/
theorem rows_thread (f : CFun) (I O : ℕ) (x y : ℕ → BitVec I) (V : ℕ → BitVec O) (F b B t N K : ℕ)
    (hf : ∀ p < N, f.answerW 64 I O (fun j => x (p * K + j)) (fun j => y (p * K + j)) K = some (V p))
    (hP : F + (b * B + t) < 2 ^ 64) (hb : b < 2 ^ 64) (hB : B < 2 ^ 64) (hN : N < 2 ^ 64) (hK : K < 2 ^ 64) (hNK : N * K < 2 ^ 64) :
    rowsKernel.runW f I O x y (N * K) (N * K) N (env F b B t N 1 K) =
      some (if F + (b * B + t) < N then some (F + (b * B + t), V (F + (b * B + t))) else none) := by
  set p := F + (b * B + t) with hp
  have hF : F < 2 ^ 64 := by omega
  have ht : t < 2 ^ 64 := by omega
  have e1 : BitVec.ofNat 64 F + (BitVec.ofNat 64 b * BitVec.ofNat 64 B + BitVec.ofNat 64 t) = BitVec.ofNat 64 p := by
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  have tp : (BitVec.ofNat 64 p).toNat = p := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hP]
  have tK : (BitVec.ofNat 64 K).toNat = K := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hK]
  have tN : (BitVec.ofNat 64 N * BitVec.ofNat 64 1).toNat = N := by rw [← BitVec.ofNat_mul, Nat.mul_one, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]
  simp only [Kernel.runW, rowsKernel, Ex.run, Op.run, env, Option.bind_some, Function.update, e1]
  simp only [reduceCtorEq, dite_false, dite_true, eq_rec_constant, Option.bind_some, tp, tN, tK]
  by_cases h : p < N
  · have m1 : p * K + K ≤ N * K := by have := Nat.mul_le_mul_right K (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at this; exact this
    have t1 : (BitVec.ofNat 64 p * BitVec.ofNat 64 K).toNat = p * K := by
      rw [← BitVec.ofNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [if_pos h, Option.bind_some, t1]
    rw [if_pos ⟨m1, m1, h⟩, hf p h]; rfl
  · simp only [if_neg h]

/-- **One thread of the dot kernel**, for any widths: as `thread_right`, with the answer of the C function as a hypothesis. -/
theorem dot_thread (f : CFun) (I O : ℕ) (x y : ℕ → BitVec I) (V : ℕ → BitVec O) (F b B t R C K : ℕ)
    (hf : ∀ p < R * C, f.answerW 64 I O (fun j => x (p / C * K + j)) (fun j => y (p % C * K + j)) K = some (V p))
    (hP : F + (b * B + t) < 2 ^ 64) (hb : b < 2 ^ 64) (hB : B < 2 ^ 64) (hK : K < 2 ^ 64)
    (hRC : R * C < 2 ^ 64) (hR : R * K < 2 ^ 64) (hC : C * K < 2 ^ 64) (hR' : R < 2 ^ 64) (hC' : C < 2 ^ 64) :
    theKernel.runW f I O x y (R * K) (C * K) (R * C) (env F b B t R C K) =
      some (if F + (b * B + t) < R * C then some (F + (b * B + t), V (F + (b * B + t))) else none) := by
  set p := F + (b * B + t) with hp
  have hF : F < 2 ^ 64 := by omega
  have ht : t < 2 ^ 64 := by omega
  have e1 : BitVec.ofNat 64 F + (BitVec.ofNat 64 b * BitVec.ofNat 64 B + BitVec.ofNat 64 t) = BitVec.ofNat 64 p := by
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  have tp : (BitVec.ofNat 64 p).toNat = p := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hP]
  have tC : (BitVec.ofNat 64 C).toNat = C := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hC']
  have tK : (BitVec.ofNat 64 K).toNat = K := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hK]
  have tRC : (BitVec.ofNat 64 R * BitVec.ofNat 64 C).toNat = R * C := by rw [← BitVec.ofNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRC]
  simp only [Kernel.runW, theKernel, Ex.run, Op.run, env, Option.bind_some, Function.update, e1]
  simp only [reduceCtorEq, dite_false, dite_true, eq_rec_constant, Option.bind_some, tp, tRC, tK]
  by_cases h : p < R * C
  · have c0 : 0 < C := by rcases Nat.eq_zero_or_pos C with c | c; · subst c; simp at h
                          · exact c
    have cn : BitVec.ofNat 64 C ≠ 0 := by intro q; have := congrArg BitVec.toNat q; rw [tC] at this; simp at this; omega
    have q1 : p / C < R := by rw [Nat.div_lt_iff_lt_mul c0]; exact h
    have q2 : p % C < C := Nat.mod_lt _ c0
    have m1 : p / C * K + K ≤ R * K := by have := Nat.mul_le_mul_right K (Nat.succ_le_of_lt q1); rw [Nat.succ_mul] at this; exact this
    have m2 : p % C * K + K ≤ C * K := by have := Nat.mul_le_mul_right K (Nat.succ_le_of_lt q2); rw [Nat.succ_mul] at this; exact this
    have t1 : (BitVec.ofNat 64 p / BitVec.ofNat 64 C * BitVec.ofNat 64 K).toNat = p / C * K := by
      rw [BitVec.toNat_mul, BitVec.toNat_udiv, tp, tC, tK, Nat.mod_eq_of_lt (by omega)]
    have t2 : (BitVec.ofNat 64 p % BitVec.ofNat 64 C * BitVec.ofNat 64 K).toNat = p % C * K := by
      rw [BitVec.toNat_mul, BitVec.toNat_umod, tp, tC, tK, Nat.mod_eq_of_lt (by omega)]
    simp only [if_pos h, if_neg cn, Option.bind_some, t1, t2]
    rw [if_pos ⟨m1, m2, h⟩, hf p h]; rfl
  · simp only [if_neg h]

/-- the numbers a thread of a launch of the plan sees stay within 64 bits -/
theorem thread_small (c : Card) (N : ℕ) (hN : N < 2 ^ 63) (q : Id) (h1 : q.l ∈ plan c N) (h2 : q.b < q.l.blocks) (h3 : q.t < c.B) :
    q.l.first + (q.b * c.B + q.t) < 2 ^ 64 ∧ q.b < 2 ^ 64 ∧ c.B < 2 ^ 64 := by
  obtain ⟨s1, s2⟩ := plan_small c N hN _ h1
  have hG := c.hG
  have hBB : c.B < 2 ^ 32 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hG) c.small
  have h4 : q.b * c.B + c.B ≤ q.l.blocks * c.B := by have := Nat.mul_le_mul_right c.B (Nat.succ_le_of_lt h2); rw [Nat.succ_mul] at this; exact this
  have h5 : q.b ≤ q.b * c.B := Nat.le_mul_of_pos_right _ c.hB
  exact ⟨by omega, by omega, by omega⟩

/-- **The rows kernel gives the right array.** N places, K numbers each (x and y: N rows of K). In every order of the threads of
the plan: each has a meaning; afterwards place p < N holds the answer of the C function on row p of x and row p of y; nothing
past the end is touched. -/
theorem rows_kernel_right (c : Card) (f : CFun) (I O : ℕ) (x y : ℕ → BitVec I) (V : ℕ → BitVec O) (z : ℕ → BitVec O) (N K : ℕ)
    (hf : ∀ p < N, f.answerW 64 I O (fun j => x (p * K + j)) (fun j => y (p * K + j)) K = some (V p))
    (hN : N < 2 ^ 63) (hK : K < 2 ^ 64) (hNK : N * K < 2 ^ 64) (order : List Id) (ho : Complete c N order) :
    ∃ w, order.mapM (fun q => rowsKernel.runW f I O x y (N * K) (N * K) N (env q.l.first q.b c.B q.t N 1 K)) = some w ∧
      (∀ p, p < N → writesW w z p = V p) ∧ ∀ p, N ≤ p → writesW w z p = z p :=
  any_order c N _ V (fun q h1 h2 h3 => by
    obtain ⟨a1, a2, a3⟩ := thread_small c N hN q h1 h2 h3
    exact rows_thread f I O x y V _ _ _ _ N K hf a1 a2 a3 (by omega) hK hNK) z order ho

/-- **The dot kernel gives the right matrix**, for any widths (as `kernel_right`). -/
theorem dot_kernel_right (c : Card) (f : CFun) (I O : ℕ) (x y : ℕ → BitVec I) (V : ℕ → BitVec O) (z : ℕ → BitVec O) (R C K : ℕ)
    (hf : ∀ p < R * C, f.answerW 64 I O (fun j => x (p / C * K + j)) (fun j => y (p % C * K + j)) K = some (V p))
    (hRC : R * C < 2 ^ 63) (hK : K < 2 ^ 64) (hR : R * K < 2 ^ 64) (hC : C * K < 2 ^ 64) (hR' : R < 2 ^ 64) (hC' : C < 2 ^ 64)
    (order : List Id) (ho : Complete c (R * C) order) :
    ∃ w, order.mapM (fun q => theKernel.runW f I O x y (R * K) (C * K) (R * C) (env q.l.first q.b c.B q.t R C K)) = some w ∧
      (∀ p, p < R * C → writesW w z p = V p) ∧ ∀ p, R * C ≤ p → writesW w z p = z p :=
  any_order c (R * C) _ V (fun q h1 h2 h3 => by
    obtain ⟨a1, a2, a3⟩ := thread_small c (R * C) hRC q h1 h2 h3
    exact dot_thread f I O x y V _ _ _ _ R C K hf a1 a2 a3 hK (by omega) hR hC hR' hC') z order ho

/-- **From the letters to the right array, for one printed GPU file.** Whoever reads the two texts (the C function with types
a b, and the kernel file) gets back the function f (the same tree as the printed .c file) and the file with the kernel k; the loop
starts the launches of the plan, each below 2^32 threads; every place below N belongs to exactly one thread. What every place
holds afterwards: `rows_kernel_right` or `dot_kernel_right` with this f. -/
theorem file_letters (a b : T) (f : CFun) (k : Kernel) (N : ℕ) (hN : N < 2 ^ 63) :
    readBackT a.sym b.sym (lettersT a.sym b.sym f) = some f ∧ readGpuT a b (gpuFileT a b k card).letters = some (gpuFileT a b k card) ∧
      ∃ launches, (∃ fuel, starts card (BitVec.ofNat 64 N) fuel 0 = some launches) ∧ (∀ l ∈ launches, l.blocks * card.B < 2 ^ 32) ∧
        ∀ p < N, ∃! q : Id, (q.l ∈ launches ∧ q.b < q.l.blocks ∧ q.t < card.B) ∧ q.place card = p :=
  ⟨readBack_lettersT _ _ f, readGpuT_letters (gpuFileT a b k card), plan card N, starts_plan card N hN, fun l hl => (plan_small card N hN l hl).1, fun p hp => plan_once card N p hp⟩

end One.Gpu
