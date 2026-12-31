import One.Gpu

/-!
# The letters of the kernel and of the launch loop, and reading them back

Words stand between white space, as in `CText`. The fixed words of the frame are written once, here; the reader demands exactly these and reads the
expressions and the numbers between them. `readFile_letters`: reading the text of a GPU file gives back the function, the kernel and the chip card's two numbers.
-/

set_option linter.all false
set_option maxRecDepth 8000

namespace One.Gpu
open One One.C

abbrev Word := List Char

/-! ## Words of the frame -/

def frame1 : List Word := (["extern", "\"C\"", "__global__", "void", "cells", "(", "const", "uint16_t", "*restrict", "x", ",", "const", "uint16_t", "*restrict", "y", ",", "uint16_t", "*restrict", "z", ",",
  "W", "rows", ",", "W", "cols", ",", "W", "n", ",", "W", "first", ")", "{", "W", "i", "="] : List String).map String.toList
def frame2 : List Word := ([";", "if", "(", "i", "<"] : List String).map String.toList
def frame3 : List Word := ([")", "{", "z", "[", "i", "]", "=", "answer", "(", "x", "+"] : List String).map String.toList
def frame4 : List Word := ([",", "y", "+"] : List String).map String.toList
def frame5 : List Word := ([",", "n", ")", ";", "}", "}",
  "extern", "\"C\"", "int", "start_all", "(", "const", "uint16_t", "*x", ",", "const", "uint16_t", "*y", ",", "uint16_t", "*z", ",", "W", "rows", ",", "W", "cols", ",", "W", "n", ")", "{",
  "for", "(", "W", "first", "=", "0", ";", "first", "<", "rows", "*", "cols", ";", "first", "+="] : List String).map String.toList
def frame6 : List Word := ([")", "{", "W", "left", "=", "rows", "*", "cols", "-", "first", ";", "W", "blocks", "=", "left", "/"] : List String).map String.toList
def frame7 : List Word := (["+", "(", "left", "%"] : List String).map String.toList
def frame8 : List Word := (["!=", "0", "?", "1", ":", "0", ")", ";", "START", "(", "(", "blocks", "<"] : List String).map String.toList
def frame9 : List Word := (["?", "blocks", ":"] : List String).map String.toList
def frame10 : List Word := ([")", ","] : List String).map String.toList
def frame11 : List Word := ([",", "x", ",", "y", ",", "z", ",", "rows", ",", "cols", ",", "n", ",", "first", ")", ";", "}", "return", "FINISH", ";", "}"] : List String).map String.toList

def number (n : ℕ) : Word := (Tok.num n).text

/-! ## Expressions -/

def Var.word : Var → Word
  | .first => "first".toList | .block => "(W)blockIdx.x".toList | .size => "(W)blockDim.x".toList | .thread => "(W)threadIdx.x".toList
  | .rows => "rows".toList | .cols => "cols".toList | .n => "n".toList | .i => "i".toList
def Var.all : List Var := [.first, .block, .size, .thread, .rows, .cols, .n, .i]
def Op.word : Op → Word
  | .add => ['+'] | .mul => ['*'] | .div => ['/'] | .mod => ['%']
def Op.all : List Op := [.add, .mul, .div, .mod]

theorem var_read : ∀ a : Var, Var.all.find? (fun b => b.word = a.word) = some a ∧ a.word ≠ ['('] := by intro a; cases a <;> decide
theorem op_read : ∀ a : Op, Op.all.find? (fun b => b.word = a.word) = some a := by intro a; cases a <;> decide

def Ex.words : Ex → List Word
  | .v a => [a.word]
  | .bin o a b => ['('] :: (a.words ++ o.word :: (b.words ++ [[')']]))
def Ex.depth : Ex → ℕ
  | .v _ => 1
  | .bin _ a b => max a.depth b.depth + 1

def readEx : ℕ → List Word → Option (Ex × List Word)
  | 0, _ => none
  | _, [] => none
  | f + 1, w :: r =>
    if w = ['('] then
      (readEx f r).bind fun p =>
        match p.2 with
        | [] => none
        | o :: r => (Op.all.find? (fun b => b.word = o)).bind fun o => (readEx f r).bind fun q =>
          match q.2 with
          | [] => none
          | c :: r => if c = [')'] then some (.bin o p.1 q.1, r) else none
    else (Var.all.find? (fun b => b.word = w)).map fun a => (.v a, r)

theorem readEx_words (e : Ex) : ∀ f r, e.depth ≤ f → readEx f (e.words ++ r) = some (e, r) := by
  induction e with
  | v a =>
    intro f r h
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [Ex.depth] at h; omega⟩
    simp only [Ex.words, List.cons_append, List.nil_append, readEx, if_neg (var_read a).2, (var_read a).1, Option.map_some]
  | bin o a b ha hb =>
    intro f r h
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [Ex.depth] at h; omega⟩
    simp only [Ex.depth] at h
    simp only [Ex.words, List.cons_append, List.append_assoc, readEx, if_true]
    rw [ha g _ (by omega)]; simp only [Option.bind_some, op_read o]
    rw [hb g _ (by omega)]; simp only [Option.bind_some, List.cons_append, List.nil_append, if_true]

theorem Ex.depth_le (e : Ex) : e.depth ≤ e.words.length := by
  induction e <;> simp only [Ex.depth, Ex.words, List.length_cons, List.length_append, List.length_nil] <;> omega

/-! ## Kernel and loop -/

/-- the kernel, and the numbers of the loop as they stand in the text -/
structure GpuFile where
  k : Kernel
  step : ℕ
  B : ℕ
  B' : ℕ
  G : ℕ
  G' : ℕ
  B'' : ℕ
  deriving DecidableEq, Repr

def GpuFile.words (g : GpuFile) : List Word :=
  frame1 ++ (g.k.place.words ++ (frame2 ++ (g.k.bound.words ++ (frame3 ++ (g.k.xAt.words ++ (frame4 ++ (g.k.yAt.words ++ (frame5 ++ number g.step :: (frame6 ++ number g.B ::
    (frame7 ++ number g.B' :: (frame8 ++ number g.G :: (frame9 ++ number g.G' :: (frame10 ++ number g.B'' :: frame11)))))))))))))

/-- exactly the words `p` have to come next -/
def skip : List Word → List Word → Option (List Word)
  | [], r => some r
  | _ :: _, [] => none
  | a :: p, b :: r => if a = b then skip p r else none

theorem skip_append (p r : List Word) : skip p (p ++ r) = some r := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [List.cons_append, skip, if_true, ih]

def readNumber : List Word → Option (ℕ × List Word)
  | [] => none
  | w :: r => match readWord w with
    | some (.num n) => some (n, r)
    | _ => none

theorem readNumber_cons (n : ℕ) (r : List Word) : readNumber (number n :: r) = some (n, r) := by
  simp only [readNumber, number, readWord_text]

def readWords (f : ℕ) (l : List Word) : Option GpuFile :=
  (skip frame1 l).bind fun l => (readEx f l).bind fun a => (skip frame2 a.2).bind fun l => (readEx f l).bind fun b => (skip frame3 b.2).bind fun l => (readEx f l).bind fun c =>
  (skip frame4 c.2).bind fun l => (readEx f l).bind fun d => (skip frame5 d.2).bind fun l => (readNumber l).bind fun s => (skip frame6 s.2).bind fun l => (readNumber l).bind fun n1 =>
  (skip frame7 n1.2).bind fun l => (readNumber l).bind fun n2 => (skip frame8 n2.2).bind fun l => (readNumber l).bind fun n3 => (skip frame9 n3.2).bind fun l => (readNumber l).bind fun n4 =>
  (skip frame10 n4.2).bind fun l => (readNumber l).bind fun n5 => if n5.2 = frame11 then some ⟨⟨a.1, b.1, c.1, d.1⟩, s.1, n1.1, n2.1, n3.1, n4.1, n5.1⟩ else none

theorem readWords_words (g : GpuFile) (f : ℕ) (h : g.words.length ≤ f) : readWords f g.words = some g := by
  have h1 := g.k.place.depth_le; have h2 := g.k.bound.depth_le; have h3 := g.k.xAt.depth_le; have h4 := g.k.yAt.depth_le
  have hl : g.k.place.words.length + g.k.bound.words.length + g.k.xAt.words.length + g.k.yAt.words.length ≤ g.words.length := by
    simp only [GpuFile.words, List.length_append, List.length_cons]; omega
  unfold readWords GpuFile.words
  rw [skip_append, Option.bind_some, readEx_words _ f _ (by omega), Option.bind_some, skip_append, Option.bind_some, readEx_words _ f _ (by omega), Option.bind_some,
    skip_append, Option.bind_some, readEx_words _ f _ (by omega), Option.bind_some, skip_append, Option.bind_some, readEx_words _ f _ (by omega), Option.bind_some,
    skip_append, Option.bind_some, readNumber_cons, Option.bind_some, skip_append, Option.bind_some, readNumber_cons, Option.bind_some,
    skip_append, Option.bind_some, readNumber_cons, Option.bind_some, skip_append, Option.bind_some, readNumber_cons, Option.bind_some,
    skip_append, Option.bind_some, readNumber_cons, Option.bind_some, skip_append, Option.bind_some, readNumber_cons, Option.bind_some, if_pos rfl]

/-! ## Letters -/

def Good (w : Word) : Prop := w ≠ [] ∧ ∀ c ∈ w, white c = false
def goodB (w : Word) : Bool := match w with | [] => false | w => w.all fun c => !white c
theorem good_of {w : Word} (h : goodB w = true) : Good w := by
  cases w with
  | nil => simp [goodB] at h
  | cons a r => exact ⟨by simp, by simpa [goodB] using h⟩

/-- a new line after `;` `{` `}`, else a blank -/
def text : List Word → List Char
  | [] => []
  | w :: r => w ++ (if w = [';'] ∨ w = ['{'] ∨ w = ['}'] then '\n' else ' ') :: text r

theorem words_text (l : List Word) (h : ∀ w ∈ l, Good w) : words [] (text l) = l := by
  induction l with
  | nil => rfl
  | cons w r ih =>
    have g := h w List.mem_cons_self
    have hw : white (if w = [';'] ∨ w = ['{'] ∨ w = ['}'] then '\n' else ' ') = true := by split_ifs <;> decide
    rw [text, words_word _ _ g.2, List.append_nil, words, hw, if_pos rfl, if_neg (by simpa using g.1), List.reverse_reverse, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem Ex.good (e : Ex) : ∀ w ∈ e.words, Good w := by
  induction e with
  | v a => intro w hw; rw [Ex.words, List.mem_singleton] at hw; subst hw; cases a <;> exact good_of (by decide)
  | bin o a b ha hb =>
    intro w hw
    simp only [Ex.words, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | hw | rfl | hw | rfl
    · exact good_of (by decide)
    · exact ha w hw
    · cases o <;> exact good_of (by decide)
    · exact hb w hw
    · exact good_of (by decide)

theorem frames_good : ∀ l ∈ [frame1, frame2, frame3, frame4, frame5, frame6, frame7, frame8, frame9, frame10, frame11], ∀ w ∈ l, Good w := by
  have h : ([frame1, frame2, frame3, frame4, frame5, frame6, frame7, frame8, frame9, frame10, frame11].all fun l => l.all goodB) = true := by decide +kernel
  intro l hl w hw
  exact good_of (List.all_eq_true.1 (List.all_eq_true.1 h l hl) w hw)

theorem number_good (n : ℕ) : Good (number n) := text_ok (.num n)

theorem GpuFile.good (g : GpuFile) : ∀ w ∈ g.words, Good w := by
  have f := frames_good
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at f
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := f
  intro w hw
  simp only [GpuFile.words, List.mem_append, List.mem_cons] at hw
  rcases hw with h | h | h | h | h | h | h | h | h | rfl | h | rfl | h | rfl | h | rfl | h | rfl | h | rfl | h
  exacts [f1 w h, g.k.place.good w h, f2 w h, g.k.bound.good w h, f3 w h, g.k.xAt.good w h, f4 w h, g.k.yAt.good w h, f5 w h, number_good _, f6 w h, number_good _, f7 w h, number_good _,
    f8 w h, number_good _, f9 w h, number_good _, f10 w h, number_good _, f11 w h]

/-- **the text of the kernel and of the loop that starts it** -/
def GpuFile.letters (g : GpuFile) : List Char := text g.words

/-- **a text read as a kernel and its loop** -/
def readGpu (l : List Char) : Option GpuFile := let w := words [] l; readWords w.length w

/-- **Printing loses nothing.** -/
theorem readGpu_letters (g : GpuFile) : readGpu g.letters = some g := by
  unfold readGpu GpuFile.letters
  rw [words_text _ g.good]; exact readWords_words g _ le_rfl

/-- the file for a chip card -/
def gpuFile (c : Card) : GpuFile := ⟨theKernel, c.G * c.B, c.B, c.B, c.G, c.G, c.B⟩

/-- 128 threads in a block and 2^24 - 1 blocks: less than 2^31 threads, for CUDA and HIP alike -/
def card : Card := ⟨128, 2 ^ 24 - 1, by norm_num, by norm_num, by norm_num⟩

/-- **From the letters to the right matrix.** Whoever reads the two texts gets a function f and a file g; the loop of g starts launches that each stay below
2^32 threads; every place belongs to exactly one thread; and in every order of the threads the matrix that is written is right. -/
theorem gpu_letters_right (x y z : ℕ → BitVec 16) (R C K : ℕ) (hK : K ≤ 2 ^ 20) (hRC : R * C < 2 ^ 63) (hR : R * K < 2 ^ 64) (hC : C * K < 2 ^ 64)
    (hR' : R < 2 ^ 64) (hC' : C < 2 ^ 64) :
    ∃ f g, readBack (letters theC) = some f ∧ readGpu (gpuFile card).letters = some g ∧ g = gpuFile card ∧
      ∃ launches, (∃ fuel, starts card (BitVec.ofNat 64 (R * C)) fuel 0 = some launches) ∧ (∀ l ∈ launches, l.blocks * g.B < 2 ^ 32) ∧
        (∀ p < R * C, ∃! q : Id, (q.l ∈ launches ∧ q.b < q.l.blocks ∧ q.t < g.B) ∧ q.place card = p) ∧
        ∀ order : List Id, (∀ q : Id, q ∈ order ↔ q.l ∈ launches ∧ q.b < q.l.blocks ∧ q.t < g.B) →
          ∃ w, order.mapM (fun q => g.k.run f x y (R * K) (C * K) (R * C) (env q.l.first q.b g.B q.t R C K)) = some w ∧
            (∀ p, p < R * C → Right x y C K p (writes w z p)) ∧ ∀ p, R * C ≤ p → writes w z p = z p :=
  ⟨theC, gpuFile card, readBack_letters theC, readGpu_letters _, rfl, plan card (R * C), starts_plan card _ hRC, fun l hl => (plan_small card _ hRC l hl).1,
    fun p hp => plan_once card _ p hp, fun order ho => kernel_right card x y z R C K hK hRC hR hC hR' hC' order ho⟩

end One.Gpu
