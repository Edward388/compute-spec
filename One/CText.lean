import One.C

/-!
# The letters of the C function, and reading them back

`letters f` is the text that is written to the file. `readBack` turns a text into the tree again, or into nothing.
Theorem `readBack_letters`: for every function, whatever the white space, reading gives back exactly the tree that was printed.
The idea "print, read back, prove that nothing was lost" is that of lean-native (MIT) and Sparkle (Apache-2.0); no code of theirs is used here:
words are separated by white space, which makes the proof short.
-/

set_option linter.all false
set_option maxRecDepth 8000

namespace One.C

/-! ## Words -/

/-- the fixed words -/
inductive Sym
  | lp | rp | lb | rb | lc | rc | semi | comma | asg | quest | colon
  | plus | minus | times | and | or | xor | shl | shr | lt | eq | ne | inc
  | zeros | kif | kfor | kret | w | v | x | y | j | k | n | W | u16 | const | ptr | name | u32 | div | mod
  deriving DecidableEq, Repr

def Sym.text : Sym → String
  | .lp => "(" | .rp => ")" | .lb => "[" | .rb => "]" | .lc => "{" | .rc => "}" | .semi => ";" | .comma => "," | .asg => "=" | .quest => "?" | .colon => ":"
  | .plus => "+" | .minus => "-" | .times => "*" | .and => "&" | .or => "|" | .xor => "^" | .shl => "<<" | .shr => ">>" | .lt => "<" | .eq => "==" | .ne => "!=" | .inc => "++"
  | .zeros => "{0}" | .kif => "if" | .kfor => "for" | .kret => "return" | .w => "w" | .v => "v" | .x => "x" | .y => "y" | .j => "j" | .k => "k" | .n => "n" | .W => "W"
  | .u16 => "uint16_t" | .const => "const" | .ptr => "*restrict" | .name => "answer" | .u32 => "uint32_t" | .div => "/" | .mod => "%"

def Sym.all : List Sym := [.lp, .rp, .lb, .rb, .lc, .rc, .semi, .comma, .asg, .quest, .colon, .plus, .minus, .times, .and, .or, .xor, .shl, .shr, .lt, .eq, .ne, .inc,
  .zeros, .kif, .kfor, .kret, .w, .v, .x, .y, .j, .k, .n, .W, .u16, .const, .ptr, .name, .u32, .div, .mod]

inductive Tok
  | sym (s : Sym)
  | num (n : ℕ)            -- a constant: 12ull
  | var (n : ℕ)            -- v[12]
  deriving DecidableEq, Repr

def digit (n : ℕ) : Char := Char.ofNat (48 + n)
def isDig (c : Char) : Bool := 48 ≤ c.toNat && c.toNat < 58

/-- decimal, highest digit first, no leading zero -/
def dec (n : ℕ) : List Char := if h : n < 10 then [digit n] else dec (n / 10) ++ [digit (n % 10)]
decreasing_by omega

def undec (l : List Char) : ℕ := l.foldl (fun a c => 10 * a + (c.toNat - 48)) 0

def Tok.text : Tok → List Char
  | .sym s => s.text.toList
  | .num n => dec n ++ ['u', 'l', 'l']
  | .var n => 'v' :: '[' :: (dec n ++ [']'])

/-- one word; the text must be exactly the one that is printed for it -/
def readWord (l : List Char) : Option Tok :=
  match Sym.all.find? (fun s => s.text.toList = l) with
  | some s => some (.sym s)
  | none =>
    let n := undec (l.filter isDig)
    if (Tok.num n).text = l then some (.num n) else if (Tok.var n).text = l then some (.var n) else none

theorem digit_dig : ∀ n, n < 10 → isDig (digit n) = true ∧ (digit n).toNat - 48 = n := by decide

theorem dec_dig (n : ℕ) : ∀ c ∈ dec n, isDig c = true := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    unfold dec; split
    · intro c hc; simp only [List.mem_singleton] at hc; subst hc; exact (digit_dig n ‹_›).1
    · intro c hc; simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact ih _ (by omega) c hc
      · exact (digit_dig _ (by omega)).1

theorem undec_dec (n : ℕ) : undec (dec n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    unfold dec; split
    · simp [undec, (digit_dig n ‹_›).2]
    · have := ih (n / 10) (by omega)
      unfold undec at *
      rw [List.foldl_append, this]; simp only [List.foldl_cons, List.foldl_nil, (digit_dig (n % 10) (by omega)).2]; omega

theorem dec_head (n : ℕ) : ∃ c l, dec n = c :: l ∧ isDig c = true := by
  have h := dec_dig n
  cases hd : dec n with
  | nil => unfold dec at hd; split at hd <;> simp at hd
  | cons c l => exact ⟨c, l, rfl, h c (by simp [hd])⟩

theorem filter_dec (n : ℕ) : (dec n).filter isDig = dec n := List.filter_eq_self.2 (dec_dig n)

theorem sym_read : ∀ s : Sym, Sym.all.find? (fun t => t.text.toList = s.text.toList) = some s := by intro s; cases s <;> decide

/-- no fixed word begins with a digit, or with `v[` -/
theorem sym_head : ∀ s ∈ Sym.all, (∀ c, s.text.toList.head? = some c → isDig c = false) ∧ s.text.toList.take 2 ≠ ['v', '['] := by
  have : ∀ s ∈ Sym.all, ((s.text.toList.head?.map isDig) = some false) ∧ s.text.toList.take 2 ≠ ['v', '['] := by decide
  intro s hs; refine ⟨fun c hc => ?_, (this s hs).2⟩
  have := (this s hs).1; rw [hc] at this; simpa using this

theorem readWord_text (t : Tok) : readWord t.text = some t := by
  cases t with
  | sym s =>
    have h : Sym.all.find? (fun t => t.text.toList = (Tok.sym s).text) = some s := sym_read s
    unfold readWord; rw [h]
  | num n =>
    obtain ⟨c, l, hd, hc⟩ := dec_head n
    have h : Sym.all.find? (fun s => s.text.toList = (Tok.num n).text) = none := by
      rw [List.find?_eq_none]; intro s hs he
      have he := of_decide_eq_true he
      have := (sym_head s hs).1 c (by rw [he]; simp [Tok.text, hd])
      rw [hc] at this; cases this
    unfold readWord; rw [h]; simp only
    have : undec ((Tok.num n).text.filter isDig) = n := by
      simp only [Tok.text, List.filter_append, filter_dec]
      rw [show (['u', 'l', 'l'] : List Char).filter isDig = [] by decide, List.append_nil, undec_dec]
    rw [this, if_pos rfl]
  | var n =>
    have h : Sym.all.find? (fun s => s.text.toList = (Tok.var n).text) = none := by
      rw [List.find?_eq_none]; intro s hs he
      have he := of_decide_eq_true he
      exact (sym_head s hs).2 (by rw [he]; simp [Tok.text])
    unfold readWord; rw [h]; simp only
    have : undec ((Tok.var n).text.filter isDig) = n := by
      have e : (Tok.var n).text.filter isDig = dec n := by
        show List.filter isDig ('v' :: '[' :: (dec n ++ [']'])) = _
        rw [List.filter_cons_of_neg (by decide), List.filter_cons_of_neg (by decide), List.filter_append, filter_dec, show ([']'] : List Char).filter isDig = [] by decide, List.append_nil]
      rw [e, undec_dec]
    rw [this, if_neg, if_pos rfl]
    obtain ⟨c, l, hd, hc⟩ := dec_head n
    simp only [Tok.text, hd, List.cons_append]; intro he
    have := (List.cons.inj he).1; subst this; revert hc; decide

/-! ## White space -/

def white (c : Char) : Bool := c = ' ' || c = '\n'

/-- cut at white space; `cur` is the word being read, backwards -/
def words (cur : List Char) : List Char → List (List Char)
  | [] => if cur = [] then [] else [cur.reverse]
  | c :: cs => if white c then (if cur = [] then words [] cs else cur.reverse :: words [] cs) else words (c :: cur) cs

theorem words_word (t rest : List Char) (h : ∀ c ∈ t, white c = false) : ∀ cur, words cur (t ++ rest) = words (t.reverse ++ cur) rest := by
  induction t with
  | nil => intro cur; rfl
  | cons c t ih =>
    intro cur; simp only [List.cons_append, words, h c (by simp), Bool.false_eq_true, if_false]
    rw [ih (fun c hc => h c (by simp [hc]))]; simp

theorem words_white (s rest : List Char) (h : ∀ c ∈ s, white c = true) : words [] (s ++ rest) = words [] rest := by
  induction s with
  | nil => rfl
  | cons c s ih => simp only [List.cons_append, words, h c (by simp), if_true]; exact ih (fun c hc => h c (by simp [hc]))

theorem not_white_digit {c : Char} (h : isDig c = true) : white c = false := by
  by_cases h1 : c = ' '
  · rw [h1] at h; exact absurd h (by decide)
  · by_cases h2 : c = '\n'
    · rw [h2] at h; exact absurd h (by decide)
    · unfold white; rw [decide_eq_false h1, decide_eq_false h2]; rfl

theorem text_ok (t : Tok) : t.text ≠ [] ∧ ∀ c ∈ t.text, white c = false := by
  cases t with
  | sym s =>
    have : ∀ s ∈ Sym.all, s.text.toList ≠ [] ∧ s.text.toList.all (fun c => !white c) = true := by decide
    have hs : s ∈ Sym.all := List.mem_of_find?_eq_some (sym_read s)
    refine ⟨(this s hs).1, fun c hc => ?_⟩
    have := List.all_eq_true.1 (this s hs).2 c hc
    simpa using this
  | num n =>
    obtain ⟨c, l, hd, hc⟩ := dec_head n
    refine ⟨by simp [Tok.text, hd], fun c hc => ?_⟩
    simp only [Tok.text, List.mem_append] at hc
    rcases hc with hc | hc
    · exact not_white_digit (dec_dig n c hc)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> decide
  | var n =>
    refine ⟨by simp [Tok.text], fun c hc => ?_⟩
    simp only [Tok.text, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | hc | rfl
    · decide
    · decide
    · exact not_white_digit (dec_dig n c hc)
    · decide

/-- words with white space after each: the space is chosen by `sp`, and always begins with a blank or a new line -/
def spread {σ : Type} (sp : σ → Tok → σ × Bool × ℕ) (a : σ) : List Tok → List Char
  | [] => []
  | t :: ts => let r := sp a t; t.text ++ ((if r.2.1 then '\n' else ' ') :: List.replicate r.2.2 ' ') ++ spread sp r.1 ts

def readTokens (l : List Char) : Option (List Tok) := (words [] l).mapM readWord

theorem readTokens_spread {σ : Type} (sp : σ → Tok → σ × Bool × ℕ) (ts : List Tok) : ∀ a, readTokens (spread sp a ts) = some ts := by
  induction ts with
  | nil => intro a; rfl
  | cons t ts ih =>
    intro a
    have h := text_ok t
    have e : words [] (spread sp a (t :: ts)) = t.text :: words [] (spread sp (sp a t).1 ts) := by
      simp only [spread, List.append_assoc]
      rw [words_word _ _ h.2, List.append_nil, List.cons_append, words]
      have hw : white (if (sp a t).2.1 then '\n' else ' ') = true := by split <;> decide
      rw [hw, if_pos rfl, if_neg (by simpa using h.1), List.reverse_reverse, words_white]
      intro c hc; rw [List.eq_of_mem_replicate hc]; decide
    unfold readTokens at *; rw [e]; simp [List.mapM_cons, readWord_text, ih]

/-! ## Trees -/

def COp.sym : COp → Sym
  | .add => .plus | .sub => .minus | .mul => .times | .shl => .shl | .shr => .shr | .and => .and | .or => .or | .xor => .xor | .div => .div | .mod => .mod
def Rel.sym : Rel → Sym
  | .lt => .lt | .eq => .eq | .ne => .ne

def Sym.op : Sym → Option COp
  | .plus => some .add | .minus => some .sub | .times => some .mul | .shl => some .shl | .shr => some .shr | .and => some .and | .or => some .or | .xor => some .xor
  | .div => some .div | .mod => some .mod | _ => none
def Sym.rel : Sym → Option Rel
  | .lt => some .lt | .eq => some .eq | .ne => some .ne | _ => none

open Tok in
def CExp.toks : CExp → List Tok
  | .var i => [Tok.var i]
  | .lit n => [Tok.num n]
  | .idx a => sym .w :: sym .lb :: (a.toks ++ [sym .rb])
  | .bin o a b => sym .lp :: (a.toks ++ sym o.sym :: (b.toks ++ [sym .rp]))
  | .ite r a b t f => sym .lp :: (a.toks ++ sym r.sym :: (b.toks ++ sym .quest :: (t.toks ++ sym .colon :: (f.toks ++ [sym .rp]))))

open Tok in
def CStm.toks : CStm → List Tok
  | .nil => []
  | .set i e k => var i :: sym .asg :: (e.toks ++ sym .semi :: k.toks)
  | .put a e k => sym .w :: sym .lb :: (a.toks ++ sym .rb :: sym .asg :: (e.toks ++ sym .semi :: k.toks))
  | .iflt a b t k => sym .kif :: sym .lp :: (a.toks ++ sym .lt :: (b.toks ++ sym .rp :: sym .lc :: (t.toks ++ sym .rc :: k.toks)))
  | .loop i n b k => sym .kfor :: sym .lp :: sym .W :: sym .j :: sym .asg :: num 0 :: sym .semi :: sym .j :: sym .lt :: num n :: sym .semi :: sym .j :: sym .inc :: sym .rp :: sym .lc ::
      var i :: sym .asg :: sym .j :: sym .semi :: (b.toks ++ sym .rc :: k.toks)

/-- take the fixed words `p` away from the front -/
def eat : List Tok → List Tok → Option (List Tok)
  | [], l => some l
  | p :: ps, c :: cs => if p = c then eat ps cs else none
  | _ :: _, [] => none

@[simp] theorem eat_append (p l : List Tok) : eat p (p ++ l) = some l := by induction p <;> simp_all [eat]
theorem eat_one (p : Tok) (l : List Tok) : eat [p] (p :: l) = some l := by simp [eat]

open Tok in
def pExp : ℕ → List Tok → Option (CExp × List Tok)
  | 0, _ => none
  | _ + 1, var i :: r => some (.var i, r)
  | _ + 1, num n :: r => some (.lit n, r)
  | f + 1, sym .w :: sym .lb :: r => (pExp f r).bind fun (a, r) => (eat [sym .rb] r).bind fun r => some (.idx a, r)
  | f + 1, sym .lp :: r => (pExp f r).bind fun (a, r) =>
    match r with
    | sym s :: r =>
      match s.op with
      | some o => (pExp f r).bind fun (b, r) => (eat [sym .rp] r).bind fun r => some (.bin o a b, r)
      | none =>
        match s.rel with
        | some q => (pExp f r).bind fun (b, r) => (eat [sym .quest] r).bind fun r => (pExp f r).bind fun (t, r) => (eat [sym .colon] r).bind fun r =>
            (pExp f r).bind fun (e, r) => (eat [sym .rp] r).bind fun r => some (.ite q a b t e, r)
        | none => none
    | _ => none
  | _ + 1, _ => none

def CExp.depth : CExp → ℕ
  | .var _ => 1
  | .lit _ => 1
  | .idx a => a.depth + 1
  | .bin _ a b => max a.depth b.depth + 1
  | .ite _ a b t f => max (max a.depth b.depth) (max t.depth f.depth) + 1

theorem op_sym (o : COp) : o.sym.op = some o := by cases o <;> rfl
theorem rel_sym (r : Rel) : r.sym.op = none ∧ r.sym.rel = some r := by cases r <;> exact ⟨rfl, rfl⟩

theorem pExp_toks (e : CExp) : ∀ (f : ℕ) (r : List Tok), e.depth ≤ f → pExp f (e.toks ++ r) = some (e, r) := by
  induction e with
  | var i => intro f r h; obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [CExp.depth] at h; omega⟩; rfl
  | lit i => intro f r h; obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [CExp.depth] at h; omega⟩; rfl
  | idx a ha =>
    intro f r h; simp only [CExp.depth] at h
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [CExp.toks, List.cons_append, List.append_assoc, List.nil_append, pExp]
    rw [ha f _ (by omega)]; simp [eat]
  | bin o a b ha hb =>
    intro f r h; simp only [CExp.depth] at h
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [CExp.toks, List.cons_append, List.append_assoc, List.nil_append, pExp]
    rw [ha f _ (by omega)]; simp only [Option.bind_some, op_sym]
    rw [hb f _ (by omega)]; simp [eat]
  | ite q a b t e ha hb ht he =>
    intro f r h; simp only [CExp.depth] at h
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [CExp.toks, List.cons_append, List.append_assoc, List.nil_append, pExp]
    rw [ha f _ (by omega)]; simp only [Option.bind_some, (rel_sym q).1, (rel_sym q).2]
    rw [hb f _ (by omega)]; simp only [Option.bind_some, eat_one]
    rw [ht f _ (by omega)]; simp only [Option.bind_some, eat_one]
    rw [he f _ (by omega)]; simp [eat]

open Tok in
/-- a block, up to a word that begins no statement -/
def pStm : ℕ → List Tok → Option (CStm × List Tok)
  | 0, _ => none
  | f + 1, var i :: r => (eat [sym .asg] r).bind fun r => (pExp f r).bind fun (e, r) => (eat [sym .semi] r).bind fun r => (pStm f r).bind fun (k, r) => some (.set i e k, r)
  | f + 1, sym .w :: r => (eat [sym .lb] r).bind fun r => (pExp f r).bind fun (a, r) => (eat [sym .rb, sym .asg] r).bind fun r => (pExp f r).bind fun (e, r) =>
      (eat [sym .semi] r).bind fun r => (pStm f r).bind fun (k, r) => some (.put a e k, r)
  | f + 1, sym .kif :: r => (eat [sym .lp] r).bind fun r => (pExp f r).bind fun (a, r) => (eat [sym .lt] r).bind fun r => (pExp f r).bind fun (b, r) =>
      (eat [sym .rp, sym .lc] r).bind fun r => (pStm f r).bind fun (t, r) => (eat [sym .rc] r).bind fun r => (pStm f r).bind fun (k, r) => some (.iflt a b t k, r)
  | f + 1, sym .kfor :: r => (eat [sym .lp, sym .W, sym .j, sym .asg, num 0, sym .semi, sym .j, sym .lt] r).bind fun r =>
      match r with
      | num n :: r => (eat [sym .semi, sym .j, sym .inc, sym .rp, sym .lc] r).bind fun r =>
        match r with
        | var i :: r => (eat [sym .asg, sym .j, sym .semi] r).bind fun r => (pStm f r).bind fun (b, r) => (eat [sym .rc] r).bind fun r => (pStm f r).bind fun (k, r) => some (.loop i n b k, r)
        | _ => none
      | _ => none
  | _ + 1, r => some (.nil, r)

def CStm.depth : CStm → ℕ
  | .nil => 1
  | .set _ e k => max e.depth k.depth + 1
  | .put a e k => max a.depth (max e.depth k.depth) + 1
  | .iflt a b t k => max (max a.depth b.depth) (max t.depth k.depth) + 1
  | .loop _ _ b k => max b.depth k.depth + 1

/-- what may stand after a block -/
def Ends (r : List Tok) : Prop := ∃ s t, r = Tok.sym s :: t ∧ (s = .rc ∨ s = .kret)

theorem pStm_toks (c : CStm) : ∀ (f : ℕ) (r : List Tok), c.depth ≤ f → Ends r → pStm f (c.toks ++ r) = some (c, r) := by
  induction c with
  | nil =>
    intro f r h hr; obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [CStm.depth] at h; omega⟩
    obtain ⟨s, t, rfl, rfl | rfl⟩ := hr <;> rfl
  | set i e k hk =>
    intro f r h hr; simp only [CStm.depth] at h
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [CStm.toks, List.cons_append, List.append_assoc, pStm, eat_one, Option.bind_some]
    rw [pExp_toks e f _ (by omega)]; simp only [Option.bind_some, eat_one]
    rw [hk f _ (by omega) hr]; rfl
  | put a e k hk =>
    intro f r h hr; simp only [CStm.depth] at h
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [CStm.toks, List.cons_append, List.append_assoc, pStm, eat_one, Option.bind_some]
    rw [pExp_toks a f _ (by omega)]; simp only [Option.bind_some, eat, if_true]
    rw [pExp_toks e f _ (by omega)]; simp only [Option.bind_some, eat, if_true]
    rw [hk f _ (by omega) hr]; rfl
  | iflt a b t k ht hk =>
    intro f r h hr; simp only [CStm.depth] at h
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [CStm.toks, List.cons_append, List.append_assoc, pStm, eat_one, Option.bind_some]
    rw [pExp_toks a f _ (by omega)]; simp only [Option.bind_some, eat, if_true]
    rw [pExp_toks b f _ (by omega)]; simp only [Option.bind_some, eat, if_true]
    rw [ht f _ (by omega) ⟨_, _, rfl, Or.inl rfl⟩]; simp only [Option.bind_some, eat, if_true]
    rw [hk f _ (by omega) hr]; rfl
  | loop i n b k hb hk =>
    intro f r h hr; simp only [CStm.depth] at h
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [CStm.toks, List.cons_append, List.append_assoc, pStm, eat, if_true, Option.bind_some]
    rw [hb f _ (by omega) ⟨_, _, rfl, Or.inl rfl⟩]; simp only [Option.bind_some, eat, if_true]
    rw [hk f _ (by omega) hr]; rfl

/-! ## The whole function -/

open Tok in
/-- `uint16_t answer ( const uint16_t *restrict x , const uint16_t *restrict y , W n ) { W w [` -/
def head : List Tok := [sym .u16, sym .name, sym .lp, sym .const, sym .u16, sym .ptr, sym .x, sym .comma, sym .const, sym .u16, sym .ptr, sym .y, sym .comma, sym .W, sym .n, sym .rp, sym .lc, sym .W, sym .w, sym .lb]
open Tok in
/-- `] = {0} ; W v [` -/
def head2 : List Tok := [sym .rb, sym .asg, sym .zeros, sym .semi, sym .W, sym .v, sym .lb]
open Tok in
/-- `] = {0} ; for ( W k = 0 ; k < n ; k ++ ) { v[0] = x [ k ] ; v[1] = y [ k ] ;` -/
def head3 : List Tok := [sym .rb, sym .asg, sym .zeros, sym .semi, sym .kfor, sym .lp, sym .W, sym .k, sym .asg, num 0, sym .semi, sym .k, sym .lt, sym .n, sym .semi, sym .k, sym .inc, sym .rp, sym .lc,
  var 0, sym .asg, sym .x, sym .lb, sym .k, sym .rb, sym .semi, var 1, sym .asg, sym .y, sym .lb, sym .k, sym .rb, sym .semi]

open Tok in
def CFun.toks (f : CFun) : List Tok :=
  head ++ num f.boxes :: (head2 ++ num f.vars :: (head3 ++ (f.body.toks ++ sym .rc :: (f.fin.toks ++ sym .kret :: sym .lp :: sym .u16 :: sym .rp :: (f.res.toks ++ [sym .semi, sym .rc])))))

open Tok in
def pFun (f : ℕ) (l : List Tok) : Option CFun :=
  (eat head l).bind fun r =>
  match r with
  | num boxes :: r => (eat head2 r).bind fun r =>
    match r with
    | num vars :: r => (eat head3 r).bind fun r => (pStm f r).bind fun (body, r) => (eat [sym .rc] r).bind fun r => (pStm f r).bind fun (fin, r) =>
        (eat [sym .kret, sym .lp, sym .u16, sym .rp] r).bind fun r => (pExp f r).bind fun (res, r) => if r = [sym .semi, sym .rc] then some ⟨vars, boxes, body, fin, res⟩ else none
    | _ => none
  | _ => none

def CFun.depth (f : CFun) : ℕ := max f.body.depth (max f.fin.depth f.res.depth)

theorem pFun_toks (f : CFun) (g : ℕ) (h : f.depth ≤ g) : pFun g f.toks = some f := by
  unfold CFun.depth at h
  unfold pFun CFun.toks
  rw [eat_append]; simp only [Option.bind_some]
  rw [eat_append]; simp only [Option.bind_some]
  rw [eat_append]; simp only [Option.bind_some]
  rw [pStm_toks _ g _ (by omega) ⟨_, _, rfl, Or.inl rfl⟩]; simp only [Option.bind_some, eat, if_true]
  rw [pStm_toks _ g _ (by omega) ⟨_, _, rfl, Or.inr rfl⟩]; simp only [Option.bind_some, eat, if_true]
  rw [pExp_toks _ g _ (by omega)]; simp

/-! ## Depth is at most the number of words, so the reader needs no hint -/

theorem CExp.depth_le (e : CExp) : e.depth ≤ e.toks.length := by
  induction e <;> simp only [CExp.depth, CExp.toks, List.length_cons, List.length_append, List.length_nil] <;> omega
theorem CStm.depth_le (c : CStm) : c.depth ≤ c.toks.length + 1 := by
  induction c with
  | nil => simp [CStm.depth, CStm.toks]
  | set i e k hk => have := e.depth_le; simp only [CStm.depth, CStm.toks, List.length_cons, List.length_append]; omega
  | put a e k hk => have := e.depth_le; have := a.depth_le; simp only [CStm.depth, CStm.toks, List.length_cons, List.length_append]; omega
  | iflt a b t k ht hk => have := a.depth_le; have := b.depth_le; simp only [CStm.depth, CStm.toks, List.length_cons, List.length_append]; omega
  | loop i n b k hb hk => simp only [CStm.depth, CStm.toks, List.length_cons, List.length_append]; omega
theorem CFun.depth_le (f : CFun) : f.depth ≤ f.toks.length := by
  have := f.body.depth_le; have := f.fin.depth_le; have := f.res.depth_le
  simp only [CFun.depth, CFun.toks, List.length_cons, List.length_append]; omega

/-- layout: a new line after `;` `{` `}` (not inside round brackets), two blanks for each open `{` -/
def layout (a : ℕ × ℕ) (t : Tok) : (ℕ × ℕ) × Bool × ℕ :=
  match t with
  | .sym .lp => ((a.1 + 1, a.2), false, 0)
  | .sym .rp => ((a.1 - 1, a.2), false, 0)
  | .sym .lc => ((a.1, a.2 + 1), true, 2 * (a.2 + 1))
  | .sym .rc => ((a.1, a.2 - 1), true, 2 * (a.2 - 1))
  | .sym .semi => (a, a.1 = 0, if a.1 = 0 then 2 * a.2 else 0)
  | _ => (a, false, 0)

/-- **the text of the function** -/
def letters (f : CFun) : List Char := spread layout (0, 0) f.toks

/-- **a text read as a function** -/
def readBack (l : List Char) : Option CFun := (readTokens l).bind fun ts => pFun ts.length ts

/-- **Printing loses nothing**: for every function, reading its text gives the function. -/
theorem readBack_letters (f : CFun) : readBack (letters f) = some f := by
  unfold readBack letters
  rw [readTokens_spread]; exact pFun_toks f _ f.depth_le

/-! ## Other widths: the type words of the inputs (`ti`) and of the answer (`tr`) -/

open Tok in
def headT (ti tr : Sym) : List Tok := [sym tr, sym .name, sym .lp, sym .const, sym ti, sym .ptr, sym .x, sym .comma, sym .const, sym ti, sym .ptr, sym .y, sym .comma, sym .W, sym .n, sym .rp, sym .lc, sym .W, sym .w, sym .lb]

open Tok in
def CFun.toksT (ti tr : Sym) (f : CFun) : List Tok :=
  headT ti tr ++ num f.boxes :: (head2 ++ num f.vars :: (head3 ++ (f.body.toks ++ sym .rc :: (f.fin.toks ++ sym .kret :: sym .lp :: sym tr :: sym .rp :: (f.res.toks ++ [sym .semi, sym .rc])))))

open Tok in
def pFunT (ti tr : Sym) (f : ℕ) (l : List Tok) : Option CFun :=
  (eat (headT ti tr) l).bind fun r =>
  match r with
  | num boxes :: r => (eat head2 r).bind fun r =>
    match r with
    | num vars :: r => (eat head3 r).bind fun r => (pStm f r).bind fun (body, r) => (eat [sym .rc] r).bind fun r => (pStm f r).bind fun (fin, r) =>
        (eat [sym .kret, sym .lp, sym tr, sym .rp] r).bind fun r => (pExp f r).bind fun (res, r) => if r = [sym .semi, sym .rc] then some ⟨vars, boxes, body, fin, res⟩ else none
    | _ => none
  | _ => none

theorem pFunT_toks (ti tr : Sym) (f : CFun) (g : ℕ) (h : f.depth ≤ g) : pFunT ti tr g (f.toksT ti tr) = some f := by
  unfold CFun.depth at h
  unfold pFunT CFun.toksT
  rw [eat_append]; simp only [Option.bind_some]
  rw [eat_append]; simp only [Option.bind_some]
  rw [eat_append]; simp only [Option.bind_some]
  rw [pStm_toks _ g _ (by omega) ⟨_, _, rfl, Or.inl rfl⟩]; simp only [Option.bind_some, eat, if_true]
  rw [pStm_toks _ g _ (by omega) ⟨_, _, rfl, Or.inr rfl⟩]; simp only [Option.bind_some, eat, if_true]
  rw [pExp_toks _ g _ (by omega)]; simp

theorem CFun.depth_leT (ti tr : Sym) (f : CFun) : f.depth ≤ (f.toksT ti tr).length := by
  have := f.body.depth_le; have := f.fin.depth_le; have := f.res.depth_le
  simp only [CFun.depth, CFun.toksT, List.length_cons, List.length_append]; omega

/-- **the text of the function**, with the type words `ti` and `tr` -/
def lettersT (ti tr : Sym) (f : CFun) : List Char := spread layout (0, 0) (f.toksT ti tr)

/-- **a text read as a function** -/
def readBackT (ti tr : Sym) (l : List Char) : Option CFun := (readTokens l).bind fun ts => pFunT ti tr ts.length ts

/-- **Printing loses nothing**, for any type words. -/
theorem readBack_lettersT (ti tr : Sym) (f : CFun) : readBackT ti tr (lettersT ti tr f) = some f := by
  unfold readBackT lettersT
  rw [readTokens_spread]; exact pFunT_toks ti tr f _ (f.depth_leT ti tr)

/-- with `uint16_t` for both, the old text -/
theorem letters_u16 (f : CFun) : lettersT .u16 .u16 f = letters f := rfl

end One.C
