import One.FastText

/-!
# The text of the fast kernel, reading it back, and the theorem from the letters to the matrix
-/

set_option linter.all false
set_option maxRecDepth 8000

namespace One.FastText
open One One.C One.Bits One.Block One.Gpu

/-! ## A text is a row of fixed words with places to fill in -/

inductive Slot | fix (l : List Word) | w | d | num | stm
inductive Val | w (e : WT) | d (e : DT) | num (n : ℕ) | stm (c : CStm)

def Val.words : Val → List Word
  | .w e => e.words
  | .d e => e.words
  | .num n => [number n]
  | .stm c => c.toks.map Tok.text

def print : List Slot → List Val → List Word
  | [], _ => []
  | .fix l :: s, v => l ++ print s v
  | _ :: s, a :: v => a.words ++ print s v
  | _ :: _, [] => []

def closing : Word := (Tok.sym .rc).text

/-- each value is of the kind of its place, and after a piece of C comes a `}` -/
def Fits : List Slot → List Val → Prop
  | [], [] => True
  | .fix _ :: s, v => Fits s v
  | .w :: s, .w _ :: v => Fits s v
  | .d :: s, .d _ :: v => Fits s v
  | .num :: s, .num _ :: v => Fits s v
  | .stm :: .fix l :: s, .stm _ :: v => (∃ r, l = closing :: r) ∧ Fits (.fix l :: s) v
  | _, _ => False

/-- the words that belong to C, as far as they go -/
def front : List Word → List Tok
  | [] => []
  | w :: r => match readWord w with
    | some t => t :: front r
    | none => []

theorem front_toks (l : List Tok) (r : List Word) : front (l.map Tok.text ++ r) = l ++ front r := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.cons_append, front, readWord_text, ih]

def readStm (l : List Word) : Option (CStm × List Word) :=
  let t := front l
  (pStm t.length t).bind fun p => (skip (p.1.toks.map Tok.text) l).map fun r => (p.1, r)

theorem readStm_words (c : CStm) (r : List Word) : readStm (c.toks.map Tok.text ++ closing :: r) = some (c, closing :: r) := by
  have e : front (c.toks.map Tok.text ++ closing :: r) = c.toks ++ Tok.sym .rc :: front r := by
    rw [front_toks]; congr 1
  have d := c.depth_le
  unfold readStm
  simp only [e]
  rw [pStm_toks c _ _ (by rw [List.length_append, List.length_cons]; omega) ⟨_, _, rfl, .inl rfl⟩]
  simp only [Option.bind_some, skip_append, Option.map_some]

def readSlots (f : ℕ) : List Slot → List Word → Option (List Val)
  | [], [] => some []
  | [], _ :: _ => none
  | .fix p :: s, l => (skip p l).bind fun l => readSlots f s l
  | .w :: s, l => (readTr f l).bind fun a => (readSlots f s a.2).map fun v => .w a.1 :: v
  | .d :: s, l => (readTr f l).bind fun a => (readSlots f s a.2).map fun v => .d a.1 :: v
  | .num :: s, l => (readNumber l).bind fun a => (readSlots f s a.2).map fun v => .num a.1 :: v
  | .stm :: s, l => (readStm l).bind fun a => (readSlots f s a.2).map fun v => .stm a.1 :: v

theorem readSlots_print (f : ℕ) : ∀ (s : List Slot) (v : List Val), Fits s v → (print s v).length ≤ f → readSlots f s (print s v) = some v := by
  intro s
  induction s with
  | nil => intro v h _; cases v with
    | nil => rfl
    | cons => exact h.elim
  | cons a s ih =>
    intro v h hl
    cases a with
    | fix p =>
      simp only [print, List.length_append] at hl
      simp only [print, readSlots, skip_append, Option.bind_some]; exact ih v h (by omega)
    | w =>
      cases v with
      | nil => exact h.elim
      | cons b v =>
        cases b with
        | w e =>
          have := e.depth_le
          simp only [print, Val.words, List.length_append] at hl
          simp only [print, Val.words, readSlots]
          rw [readTr_words e f _ (by omega), Option.bind_some, ih v h (by omega)]; rfl
        | d => exact h.elim
        | num => exact h.elim
        | stm => exact h.elim
    | d =>
      cases v with
      | nil => exact h.elim
      | cons b v =>
        cases b with
        | d e =>
          have := e.depth_le
          simp only [print, Val.words, List.length_append] at hl
          simp only [print, Val.words, readSlots]
          rw [readTr_words e f _ (by omega), Option.bind_some, ih v h (by omega)]; rfl
        | w => exact h.elim
        | num => exact h.elim
        | stm => exact h.elim
    | num =>
      cases v with
      | nil => exact h.elim
      | cons b v =>
        cases b with
        | num n =>
          simp only [print, Val.words, List.length_append] at hl
          simp only [print, Val.words, readSlots, List.cons_append, List.nil_append]
          rw [readNumber_cons, Option.bind_some, ih v h (by omega)]; rfl
        | w => exact h.elim
        | d => exact h.elim
        | stm => exact h.elim
    | stm =>
      cases v with
      | nil => cases s with
        | nil => exact h.elim
        | cons q s => cases q <;> exact h.elim
      | cons b v =>
        cases s with
        | nil => cases b <;> exact h.elim
        | cons q s =>
          cases q with
          | fix l =>
            cases b with
            | stm c =>
              obtain ⟨⟨r, hr⟩, h⟩ := h
              have i := ih v h (by simp only [print, List.length_append] at hl ⊢; omega)
              subst hr
              show (readStm (c.toks.map Tok.text ++ (closing :: r ++ print s v))).bind _ = _
              rw [List.cons_append, readStm_words, Option.bind_some]
              have i' : readSlots f (.fix (closing :: r) :: s) (closing :: (r ++ print s v)) = some v := i
              simp only [i']; rfl
            | w => exact h.elim
            | d => exact h.elim
            | num => exact h.elim
          | w => cases b <;> exact h.elim
          | d => cases b <;> exact h.elim
          | num => cases b <;> exact h.elim
          | stm => cases b <;> exact h.elim

/-! ## The file -/

def ws (s : String) : List Word := words [] s.toList

def frame : List Slot := [
  .fix (ws "extern \"C\" __global__ void cells ( const uint16_t *restrict x , const uint16_t *restrict y , uint16_t *restrict z , W rows , W cols , W n , W first ) { __shared__ double sc ["), .num,
  .fix (ws "] , sd ["), .num,
  .fix (ws "] ; W t = (W)threadIdx.x ; W i ="), .w,
  .fix (ws "; if ( i <"), .w,
  .fix (ws ") { const uint16_t *restrict xr = x +"), .w,
  .fix (ws "; const uint16_t *restrict yr = y +"), .w,
  .fix (ws "; double c = 0.0 , d = 0.0 ; for ( W k = t ; k < n ; k ="), .w,
  .fix (ws ") { double p ="), .d,
  .fix (ws "; c ="), .d,
  .fix (ws "; d ="), .d,
  .fix (ws "; } sc[t] = c ; sd[t] = d ; for ( W h ="), .num,
  .fix (ws "; h != 0 ; h ="), .w,
  .fix (ws ") { SYNC ; if ( t < h ) { sc[t] ="), .d,
  .fix (ws "; sd[t] ="), .d,
  .fix (ws "; } } if ( t == 0 ) { W m ="), .w,
  .fix (ws "; double g ="), .d,
  .fix (ws "; c = sc[t] ; d = sd[t] ; double lo ="), .d,
  .fix (ws "; double hi ="), .d,
  .fix (ws "; W w[1] = {0} ; W v["), .num,
  .fix (ws "] = {0} ; v[0] = BITS(lo) ; v[1] = BITS(hi) ; v[2] = BITS(d) ; {"), .stm,
  .fix (closing :: ws "z[i] = v[3] != 0 ? (uint16_t)v[4] : answer ( xr , yr , n ) ; } } } extern \"C\" int start_all ( const uint16_t *x , const uint16_t *y , uint16_t *z , W rows , W cols , W n ) { for ( W first = 0 ; first < rows * cols ; first +="), .num,
  .fix frame6, .num, .fix frame7, .num, .fix frame8, .num, .fix frame9, .num, .fix frame10, .num, .fix frame11]

/-- the kernel; S, S': boxes in the two shared arrays; T: threads in a block; the numbers of the loop as they stand in the text -/
structure FastFile where
  k : FKernel
  S : ℕ
  S' : ℕ
  step : ℕ
  B : ℕ
  B' : ℕ
  G : ℕ
  G' : ℕ
  T : ℕ
  deriving DecidableEq, Repr

def FastFile.vals (g : FastFile) : List Val := [.num g.S, .num g.S', .w g.k.place, .w g.k.bound, .w g.k.xAt, .w g.k.yAt, .w g.k.step, .d g.k.prod, .d g.k.sum, .d g.k.abs,
  .num g.k.h0, .w g.k.next, .d g.k.jc, .d g.k.jd, .w g.k.cnt, .d g.k.fac, .d g.k.lo, .d g.k.hi, .num g.k.vars, .stm g.k.dec, .num g.step, .num g.B, .num g.B', .num g.G, .num g.G', .num g.T]

def ofVals : List Val → Option FastFile
  | [.num S, .num S', .w place, .w bound, .w xAt, .w yAt, .w step, .d prod, .d sum, .d abs, .num h0, .w next, .d jc, .d jd, .w cnt, .d fac, .d lo, .d hi, .num vars, .stm dec,
      .num st, .num B, .num B', .num G, .num G', .num T] =>
    some ⟨⟨place, bound, xAt, yAt, prod, sum, abs, step, h0, jc, jd, next, cnt, fac, lo, hi, vars, dec⟩, S, S', st, B, B', G, G', T⟩
  | _ => none

/-- **the text of the fast kernel and of the loop that starts it** -/
def FastFile.letters (g : FastFile) : List Char := text (print frame g.vals)
/-- **a text read as a fast kernel and its loop** -/
def readFast (l : List Char) : Option FastFile := let w := words [] l; (readSlots w.length frame w).bind ofVals

def slotGood : Slot → Bool
  | .fix l => l.all goodB
  | _ => true
theorem frame_good : frame.all slotGood = true := by decide +kernel

theorem Val.good (v : Val) : ∀ w ∈ v.words, Good w := by
  cases v with
  | w e => exact e.good
  | d e => exact e.good
  | num n => intro w hw; rw [Val.words, List.mem_singleton] at hw; subst hw; exact number_good n
  | stm c => intro w hw; obtain ⟨t, _, rfl⟩ := List.mem_map.1 hw; exact text_ok t

theorem print_good : ∀ (s : List Slot), s.all slotGood = true → ∀ v, ∀ w ∈ print s v, Good w := by
  intro s
  induction s with
  | nil => intro _ v w hw; exact absurd hw List.not_mem_nil
  | cons a s ih =>
    intro h v w hw
    rw [List.all_cons, Bool.and_eq_true] at h
    cases a with
    | fix l =>
      rcases List.mem_append.1 hw with q | q
      · exact good_of (List.all_eq_true.1 h.1 w q)
      · exact ih h.2 v w q
    | _ =>
      cases v with
      | nil => exact absurd hw List.not_mem_nil
      | cons b v =>
        rcases List.mem_append.1 hw with q | q
        · exact b.good w q
        · exact ih h.2 v w q

/-- **Printing loses nothing.** -/
theorem readFast_letters (g : FastFile) : readFast g.letters = some g := by
  have fit : Fits frame g.vals := ⟨⟨_, rfl⟩, trivial⟩
  unfold readFast FastFile.letters
  rw [words_text _ (print_good _ frame_good _)]
  simp only [readSlots_print _ frame g.vals fit le_rfl, Option.bind_some]; rfl

/-! ## From the letters to the matrix -/

/-- 2^23 - 1 blocks of 256 threads in one launch: less than 2^31 threads. One place for each block, so the plan counts blocks: B = 1. -/
def cardF : Card := ⟨1, 2 ^ 23 - 1, by norm_num, by norm_num, by norm_num⟩
def fastFile (c : Card) : FastFile := ⟨fastK, 256, 256, c.G * c.B, c.B, c.B, c.G, c.G, 256⟩

/-- **From the letters of the fast kernel to the right matrix.** `x`: R rows of K numbers, `y`: C columns of K numbers; any inputs. A chip with fp64 that
keeps the rules `Fp`; any fusing of multiplications with the additions after them. Whoever reads the two texts gets a function f and a file g; the loop of g
starts launches of less than 2^32 threads each; every place belongs to exactly one block; every block has a result; and whatever the blocks write, in every
order of the blocks and of the threads between two barriers, every place holds the exact sum of its products rounded once, and nothing past the end is touched. -/
theorem fast_letters_right {r : ℝ → ℝ} (ch : Fp r) (x y z : ℕ → BitVec 16) (R C K : ℕ) (hK : K ≤ 2 ^ 20) (hRC : R * C < 2 ^ 63) (hR : R * K < 2 ^ 64) (hC : C * K < 2 ^ 64)
    (hR' : R < 2 ^ 64) (hC' : C < 2 ^ 64) :
    ∃ f g, readBack (letters theC) = some f ∧ readFast (fastFile cardF).letters = some g ∧ g = fastFile cardF ∧
      ∃ launches, (∃ fuel, starts cardF (BitVec.ofNat 64 (R * C)) fuel 0 = some launches) ∧ (∀ l ∈ launches, l.blocks * g.T < 2 ^ 32) ∧
        (∀ p < R * C, ∃! q : Launch × ℕ, (q.1 ∈ launches ∧ q.2 < q.1.blocks) ∧ q.1.first + q.2 = p) ∧
        ∀ order : List (Launch × ℕ), (∀ q, q ∈ order ↔ q.1 ∈ launches ∧ q.2 < q.1.blocks) →
          (∀ q ∈ order, ∃ w, BlockRun g.k ch f g.T (min g.S g.S') x y (R * K) (C * K) (R * C) q.1.first q.2 R C K w) ∧
          ∀ w : Launch × ℕ → Option (ℕ × BitVec 16), (∀ q ∈ order, BlockRun g.k ch f g.T (min g.S g.S') x y (R * K) (C * K) (R * C) q.1.first q.2 R C K (w q)) →
            (∀ p, p < R * C → Right x y C K p (writes (order.map w) z p)) ∧ ∀ p, R * C ≤ p → writes (order.map w) z p = z p := by
  refine ⟨theC, fastFile cardF, readBack_letters theC, readFast_letters _, rfl, plan cardF (R * C), starts_plan cardF _ hRC, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hl
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (min_le_left _ _)) (by norm_num [cardF, fastFile])
  · intro p hp
    obtain ⟨q, ⟨⟨h1, h2, h3⟩, h4⟩, u⟩ := plan_once cardF (R * C) p hp
    have b1 : cardF.B = 1 := rfl
    rw [b1] at h3
    unfold Id.place at h4; rw [b1] at h4
    refine ⟨(q.l, q.b), ⟨⟨h1, h2⟩, by show q.l.first + q.b = p; omega⟩, ?_⟩
    rintro ⟨l, b⟩ ⟨⟨g1, g2⟩, g3⟩
    have := u ⟨l, b, 0⟩ ⟨⟨g1, g2, by rw [b1]; norm_num⟩, by unfold Id.place; rw [b1]; show l.first + (b * 1 + 0) = p; have : l.first + b = p := g3; omega⟩
    rw [← this]
  · intro order ho
    have inside : ∀ q ∈ order, q.1.first + q.2 < R * C ∧ q.1.first + q.2 < 2 ^ 64 := by
      intro q hq
      obtain ⟨h1, h2⟩ := (ho q).1 hq
      have s := (plan_small cardF (R * C) hRC _ h1).2
      obtain ⟨j, hj, e⟩ := List.mem_map.1 h1
      have b1 : cardF.B = 1 := rfl
      have h3 : q.1.blocks ≤ (R * C - j * (cardF.G * cardF.B) + cardF.B - 1) / cardF.B := by rw [← e]; exact min_le_right _ _
      have h4 : q.1.first = j * (cardF.G * cardF.B) := by rw [← e]
      rw [b1] at s h3
      rw [Nat.div_one, Nat.add_sub_cancel, ← b1, ← h4] at h3
      constructor <;> omega
    have run : ∀ q ∈ order, ∀ w, BlockRun fastK ch theC 256 256 x y (R * K) (C * K) (R * C) q.1.first q.2 R C K w ↔
        ∃ v, w = some (q.1.first + q.2, v) ∧ Ran ch (fun j => x ((q.1.first + q.2) / C * K + j)) (fun j => y ((q.1.first + q.2) % C * K + j)) K v := by
      intro q hq w
      rw [block_run ch x y _ _ R C K hK (inside q hq).2 (by omega) hR hC hR' hC' w, if_pos (inside q hq).1]
    constructor
    · intro q hq
      obtain ⟨v, hv⟩ := ran_exists ch ⟨fun _ _ => false, false, false⟩ (fun j => x ((q.1.first + q.2) / C * K + j)) (fun j => y ((q.1.first + q.2) % C * K + j)) K hK
      exact ⟨_, (run q hq _).2 ⟨v, rfl, hv⟩⟩
    · intro w hw
      have hv : ∀ q, ∃ v, q ∈ order → w q = some (q.1.first + q.2, v) ∧ Ran ch (fun j => x ((q.1.first + q.2) / C * K + j)) (fun j => y ((q.1.first + q.2) % C * K + j)) K v := by
        intro q
        by_cases h : q ∈ order
        · obtain ⟨v, hv⟩ := (run q h _).1 (hw q h); exact ⟨v, fun _ => hv⟩
        · exact ⟨0, fun q => absurd q h⟩
      choose v hv using hv
      have e : order.map w = (order.map fun q => (q.1.first + q.2, v q)).map some := by
        rw [List.map_map]; exact List.map_congr_left fun q hq => (hv q hq).1
      rw [e]
      exact (fast_all ch cardF rfl (by norm_num [cardF]) x y z R C K hK order ho v fun q hq => (hv q hq).2).2

end One.FastText

#print axioms One.FastText.readFast_letters
#print axioms One.FastText.fast_letters_right
