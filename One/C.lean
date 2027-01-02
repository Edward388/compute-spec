import One.Core

/-!
# The part of C that is printed, its meaning, and the translation into it

All words are unsigned with `W` bits (`uint64_t` for W = 64). The meaning is an `Option`:
`none` where C gives no meaning (a shift by `W` or more, a place outside an array, a constant that does not fit).
The translation puts a guard before each of these, and the theorem at the end says that `none` never comes out.
-/

set_option linter.all false

namespace One.C

inductive COp | add | sub | mul | shl | shr | and | or | xor | div | mod
  deriving DecidableEq, Repr
inductive Rel | lt | eq | ne
  deriving DecidableEq, Repr

inductive CExp
  | var (i : ℕ)                          -- v[i]
  | lit (n : ℕ)
  | idx (a : CExp)                       -- w[a]
  | bin (o : COp) (a b : CExp)           -- (a + b)
  | ite (r : Rel) (a b t f : CExp)       -- (a < b ? t : f); only the chosen side is computed
  deriving DecidableEq, Repr

/-- a block: each statement with what follows it -/
inductive CStm
  | nil
  | set (i : ℕ) (e : CExp) (next : CStm)             -- v[i] = e;
  | put (a e : CExp) (next : CStm)                   -- w[a] = e;
  | iflt (a b : CExp) (body next : CStm)             -- if (a < b) { body }
  | loop (i n : ℕ) (body next : CStm)                -- for (W j = 0; j < n; j++) { v[i] = j; body }
  deriving DecidableEq, Repr

/-- The function: `v` and `w` start with zeros; for k = 0 .. n-1: v[0] = x[k]; v[1] = y[k]; body. Then fin; return the low 16 bits of res. -/
structure CFun where
  vars : ℕ
  boxes : ℕ
  body : CStm
  fin : CStm
  res : CExp
  deriving DecidableEq, Repr

variable {W : ℕ}

def COp.run (o : COp) (a b : BitVec W) : Option (BitVec W) :=
  match o with
  | .add => some (a + b)
  | .sub => some (a - b)
  | .mul => some (a * b)
  | .shl => if b.toNat < W then some (a <<< b.toNat) else none
  | .shr => if b.toNat < W then some (a >>> b.toNat) else none
  | .and => some (a &&& b)
  | .or => some (a ||| b)
  | .xor => some (a ^^^ b)
  | .div => if b = 0 then none else some (a / b)
  | .mod => if b = 0 then none else some (a % b)

def Rel.run (r : Rel) (a b : BitVec W) : Bool :=
  match r with
  | .lt => decide (a.toNat < b.toNat)
  | .eq => decide (a = b)
  | .ne => decide (a ≠ b)

/-- `V` variables and `N` boxes are declared -/
def CExp.run (V N : ℕ) (s : State W) : CExp → Option (BitVec W)
  | .var i => if i < V then some (s.v i) else none
  | .lit n => if n < 2 ^ W then some (BitVec.ofNat W n) else none
  | .idx a => (a.run V N s).bind fun x => if x.toNat < N then some (s.w x.toNat) else none
  | .bin o a b => (a.run V N s).bind fun x => (b.run V N s).bind fun y => o.run x y
  | .ite r a b t f => (a.run V N s).bind fun x => (b.run V N s).bind fun y => if r.run x y then t.run V N s else f.run V N s

/-- `f` for 0 .. n-1 in turn, as long as there is a meaning -/
def timesO {α : Type*} : ℕ → (ℕ → α → Option α) → α → Option α
  | 0, _, a => some a
  | n + 1, f, a => (timesO n f a).bind (f n)

def CStm.run (V N : ℕ) : CStm → State W → Option (State W)
  | .nil, s => some s
  | .set i e k, s => (e.run V N s).bind fun x => if i < V then k.run V N (s.setV i x) else none
  | .put a e k, s => (a.run V N s).bind fun p => (e.run V N s).bind fun x => if p.toNat < N then k.run V N (s.setW p.toNat x) else none
  | .iflt a b t k, s => (a.run V N s).bind fun x => (b.run V N s).bind fun y => (if x.toNat < y.toNat then t.run V N s else some s).bind fun s => k.run V N s
  | .loop i n b k, s => if n < 2 ^ W ∧ i < V then (timesO n (fun j s => b.run V N (s.setV i (BitVec.ofNat W j))) s).bind fun s => k.run V N s else none

/-- what the function returns for arrays x, y of (at least) K stored numbers -/
def CFun.answer (W : ℕ) (f : CFun) (x y : ℕ → BitVec 16) (K : ℕ) : Option (BitVec 16) :=
  if 1 < f.vars ∧ 0 < f.boxes ∧ K < 2 ^ W then
    (timesO K (fun k (s : State W) => f.body.run f.vars f.boxes ((s.setV 0 ((x k).setWidth W)).setV 1 ((y k).setWidth W))) State.start).bind fun s =>
      (f.fin.run f.vars f.boxes s).bind fun s => (f.res.run f.vars f.boxes s).map fun r => r.setWidth 16
  else none

/-- the same for inputs of `I` bits and an answer of `O` bits -/
def CFun.answerW (W I O : ℕ) (f : CFun) (x y : ℕ → BitVec I) (K : ℕ) : Option (BitVec O) :=
  if 1 < f.vars ∧ 0 < f.boxes ∧ K < 2 ^ W then
    (timesO K (fun k (s : State W) => f.body.run f.vars f.boxes ((s.setV 0 ((x k).setWidth W)).setV 1 ((y k).setWidth W))) State.start).bind fun s =>
      (f.fin.run f.vars f.boxes s).bind fun s => (f.res.run f.vars f.boxes s).map fun r => r.setWidth O
  else none

/-! ## The translation -/

/-- a shift: plain when the distance is a constant that is small enough, else with a guard -/
def shift (W : ℕ) (o : COp) (a b : CExp) : CExp :=
  match b with
  | .lit n => if n < W then .bin o a (.lit n) else .lit 0
  | b => .ite .lt b (.lit W) (.bin o a b) (.lit 0)

/-- reading a box: the same -/
def read (N : ℕ) (a : CExp) : CExp :=
  match a with
  | .lit n => if n < N then .idx (.lit n) else .lit 0
  | a => .ite .lt a (.lit N) (.idx a) (.lit 0)

def exp (W N : ℕ) : Exp → CExp
  | .var i => .var i
  | .lit n => .lit (n % 2 ^ W)
  | .sel c a b => .ite .ne (exp W N c) (.lit 0) (exp W N a) (exp W N b)
  | .box a => read N (exp W N a)
  | .bin o a b =>
    match o with
    | .add => .bin .add (exp W N a) (exp W N b)
    | .sub => .bin .sub (exp W N a) (exp W N b)
    | .mul => .bin .mul (exp W N a) (exp W N b)
    | .and => .bin .and (exp W N a) (exp W N b)
    | .or => .bin .or (exp W N a) (exp W N b)
    | .xor => .bin .xor (exp W N a) (exp W N b)
    | .shl => shift W .shl (exp W N a) (exp W N b)
    | .shr => shift W .shr (exp W N a) (exp W N b)
    | .lt => .ite .lt (exp W N a) (exp W N b) (.lit 1) (.lit 0)
    | .eq => .ite .eq (exp W N a) (exp W N b) (.lit 1) (.lit 0)
    | .div => .ite .ne (exp W N b) (.lit 0) (.bin .div (exp W N a) (exp W N b)) (.lit 0)
    | .mod => .ite .ne (exp W N b) (.lit 0) (.bin .mod (exp W N a) (exp W N b)) (exp W N a)

/-- statement `s`, then `k` -/
def stm (W N : ℕ) : Stm → CStm → CStm
  | .skip, k => k
  | .set i e, k => .set i (exp W N e) k
  | .put a e, k => .iflt (exp W N a) (.lit N) (.put (exp W N a) (exp W N e) .nil) k
  | .seq a b, k => stm W N a (stm W N b k)
  | .loop i n b, k => .loop i n (stm W N b .nil) k

end One.C
namespace One

/-- one more than the largest number of a variable -/
def Exp.vars : Exp → ℕ
  | .var i => i + 1
  | .lit _ => 0
  | .bin _ a b => max a.vars b.vars
  | .sel c a b => max c.vars (max a.vars b.vars)
  | .box a => a.vars

def Stm.vars : Stm → ℕ
  | .skip => 0
  | .set i e => max (i + 1) e.vars
  | .put a e => max a.vars e.vars
  | .seq a b => max a.vars b.vars
  | .loop i _ b => max (i + 1) b.vars

def Prog.vars (p : Prog) : ℕ := max 2 (max p.body.vars (max p.fin.vars p.res.vars))

/-- every loop has a number of rounds that fits into a word -/
def Stm.fits (W : ℕ) : Stm → Bool
  | .seq a b => a.fits W && b.fits W
  | .loop _ n b => decide (n < 2 ^ W) && b.fits W
  | _ => true

/-- what is asked of a program: checked before anything is printed -/
def Prog.fits (W : ℕ) (p : Prog) : Bool := decide (0 < p.boxes) && decide (p.boxes < 2 ^ W) && p.body.fits W && p.fin.fits W

end One
namespace One.C
variable {W : ℕ}

def ofProg (W : ℕ) (p : Prog) : CFun := ⟨p.vars, p.boxes, stm W p.boxes p.body .nil, stm W p.boxes p.fin .nil, exp W p.boxes p.res⟩

/-! ## The theorem of the translation -/

variable {V N : ℕ} {s : State W}

theorem lit_run {n : ℕ} (h : n < 2 ^ W) : (CExp.lit n).run V N s = some (BitVec.ofNat W n) := by simp [CExp.run, h]

theorem lt_pow (W : ℕ) : W < 2 ^ W := Nat.lt_two_pow_self

theorem shift_run {o : COp} {f : BitVec W → ℕ → BitVec W} (ho : ∀ a b : BitVec W, o.run a b = if b.toNat < W then some (f a b.toNat) else none)
    (hf : ∀ a n, W ≤ n → f a n = 0#W) {a b : CExp} {x y : BitVec W} (ha : a.run V N s = some x) (hb : b.run V N s = some y) :
    (shift W o a b).run V N s = some (f x y.toNat) := by
  have hW := lt_pow W
  have gen : (CExp.ite .lt b (.lit W) (.bin o a b) (.lit 0)).run V N s = some (f x y.toNat) := by
    simp only [CExp.run, ha, hb, hW, if_true, Option.bind_some, Rel.run, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW, ho]
    by_cases h : y.toNat < W
    · simp [h]
    · simp [h, hf x _ (not_lt.1 h)]
  unfold shift; split
  · rename_i n
    have hn : n < 2 ^ W ∧ BitVec.ofNat W n = y := by
      simp only [CExp.run] at hb; split at hb
      · exact ⟨‹_›, Option.some.inj hb⟩
      · cases hb
    have ht : y.toNat = n := by rw [← hn.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn.1]
    split
    · simp only [CExp.run, ha, hn.1, if_true, Option.bind_some, ho, hn.2, ht, *]
    · rw [ht, hf x n (by omega)]; simp [CExp.run]
  · exact gen

theorem read_run (hN : N < 2 ^ W) {a : CExp} {x : BitVec W} (ha : a.run V N s = some x) :
    (read N a).run V N s = some (if x.toNat < N then s.w x.toNat else 0) := by
  have gen : (CExp.ite .lt a (.lit N) (.idx a) (.lit 0)).run V N s = some (if x.toNat < N then s.w x.toNat else 0) := by
    simp only [CExp.run, ha, hN, if_true, Option.bind_some, Rel.run, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]
    by_cases h : x.toNat < N <;> simp [h]
  unfold read; split
  · rename_i n
    have hn : n < 2 ^ W ∧ BitVec.ofNat W n = x := by
      simp only [CExp.run] at ha; split at ha
      · exact ⟨‹_›, Option.some.inj ha⟩
      · cases ha
    have ht : x.toNat = n := by rw [← hn.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn.1]
    split
    · simp [CExp.run, hn.1, hn.2, ht, *]
    · simp [CExp.run, ht, *]
  · exact gen

/-- **Expressions**: the printed one has a meaning, and it is the same. -/
theorem exp_run (h0 : 0 < N) (hN : N < 2 ^ W) (e : Exp) (hV : e.vars ≤ V) : (exp W N e).run V N s = some (e.run N s) := by
  have one : (1 : ℕ) < 2 ^ W := by omega
  induction e with
  | var i => simp only [Exp.vars] at hV; simp [exp, CExp.run, Exp.run, show i < V by omega]
  | lit n => simp only [exp]; rw [lit_run (Nat.mod_lt _ (by positivity))]; simp [Exp.run]; apply BitVec.eq_of_toNat_eq; simp
  | sel c a b hc ha hb =>
    simp only [Exp.vars, max_le_iff] at hV
    simp only [exp, CExp.run, hc hV.1, ha hV.2.1, hb hV.2.2, Option.bind_some, Exp.run, Rel.run, show 0 < 2 ^ W by positivity, if_true]
    by_cases h : c.run N s = 0#W <;> simp [h]
  | box a ha => simp only [exp]; rw [read_run hN (ha hV)]; rfl
  | bin o a b ha hb =>
    simp only [Exp.vars, max_le_iff] at hV
    have h1 := ha hV.1; have h2 := hb hV.2
    have bitlit : ∀ c : Bool, (if c then (CExp.lit 1).run V N s else (CExp.lit 0).run V N s) = some (bit W c) := by
      intro c
      cases c <;> simp [CExp.run, bit, one]
    cases o
    case shl => exact shift_run (o := .shl) (f := fun a n => a <<< n) (fun _ _ => rfl) (fun a n h => BitVec.shiftLeft_eq_zero h) h1 h2
    case shr => exact shift_run (o := .shr) (f := fun a n => a >>> n) (fun _ _ => rfl) (fun a n h => BitVec.ushiftRight_eq_zero h) h1 h2
    case lt =>
      show ((exp W N a).run V N s).bind _ = _
      rw [h1, Option.bind_some, h2, Option.bind_some]; exact bitlit _
    case eq =>
      show ((exp W N a).run V N s).bind _ = _
      rw [h1, Option.bind_some, h2, Option.bind_some]; exact bitlit _
    case div =>
      show ((exp W N b).run V N s).bind _ = _
      rw [h2, Option.bind_some]
      simp only [CExp.run, show (0 : ℕ) < 2 ^ W by positivity, if_true, Option.bind_some, Rel.run, h1, h2, COp.run, Exp.run, Op.run]
      by_cases h : b.run N s = 0#W
      · simp [h]
      · simp [h]
    case mod =>
      show ((exp W N b).run V N s).bind _ = _
      rw [h2, Option.bind_some]
      simp only [CExp.run, show (0 : ℕ) < 2 ^ W by positivity, if_true, Option.bind_some, Rel.run, h1, h2, COp.run, Exp.run, Op.run]
      by_cases h : b.run N s = 0#W
      · simp [h]
      · simp [h]
    all_goals simp only [exp, CExp.run, h1, h2, Option.bind_some, COp.run]; rfl

theorem timesO_some {α : Type*} {f : ℕ → α → Option α} {g : ℕ → α → α} : ∀ n (a : α), (∀ k, k < n → ∀ a, f k a = some (g k a)) → timesO n f a = some (times n g a)
  | 0, _, _ => rfl
  | n + 1, a, h => by
    rw [timesO, timesO_some n a (fun k hk => h k (by omega)), Option.bind_some, h n (by omega)]; rfl

/-- **Statements** -/
theorem stm_run (h0 : 0 < N) (hN : N < 2 ^ W) (t : Stm) : ∀ (k : CStm) (s : State W), t.vars ≤ V → t.fits W = true → (stm W N t k).run V N s = k.run V N (t.run N s) := by
  induction t with
  | skip => intros; rfl
  | set i e =>
    intro k s hV _
    simp only [Stm.vars, max_le_iff] at hV
    simp [stm, CStm.run, exp_run h0 hN e hV.2, show i < V by omega, Stm.run]
  | put a e =>
    intro k s hV _
    simp only [Stm.vars, max_le_iff] at hV
    simp only [stm, CStm.run, exp_run h0 hN a hV.1, exp_run h0 hN e hV.2, lit_run hN, Option.bind_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN, Stm.run]
    by_cases h : (a.run N s).toNat < N <;> simp [h]
  | seq a b ha hb =>
    intro k s hV hf
    simp only [Stm.vars, max_le_iff] at hV; simp only [Stm.fits, Bool.and_eq_true] at hf
    simp only [stm]; rw [ha _ _ hV.1 hf.1, hb _ _ hV.2 hf.2]; rfl
  | loop i n b hb =>
    intro k s hV hf
    simp only [Stm.vars, max_le_iff] at hV; simp only [Stm.fits, Bool.and_eq_true, decide_eq_true_eq] at hf
    simp only [stm, CStm.run]
    rw [if_pos ⟨hf.1, by omega⟩, timesO_some (g := fun j s => b.run N (s.setV i (BitVec.ofNat W j))) n s (fun j _ s => by rw [hb _ _ hV.2 hf.2]; rfl)]
    rfl

/-- **For every program of the small language**: the C function has a meaning for all inputs (no shift too far, nothing outside an array),
and it returns the answer of the program. -/
theorem ofProg_right (p : Prog) (hp : p.fits W = true) (x y : ℕ → BitVec 16) (K : ℕ) (hK : K < 2 ^ W) :
    (ofProg W p).answer W x y K = some (p.answer W x y K) := by
  simp only [Prog.fits, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨h0, hN⟩, hb⟩, hf⟩ := hp
  have v1 : p.body.vars ≤ p.vars := by unfold Prog.vars; omega
  have v2 : p.fin.vars ≤ p.vars := by unfold Prog.vars; omega
  have v3 : p.res.vars ≤ p.vars := by unfold Prog.vars; omega
  have v0 : 1 < p.vars := by unfold Prog.vars; omega
  unfold CFun.answer ofProg
  rw [if_pos ⟨v0, h0, hK⟩, timesO_some (g := fun k s => p.step (x k) (y k) s) K _ (fun k _ s => by rw [stm_run h0 hN _ _ _ v1 hb]; rfl)]
  simp only [Option.bind_some]
  rw [stm_run h0 hN _ _ _ v2 hf]
  simp only [CStm.run, Option.bind_some]
  rw [exp_run h0 hN _ v3]; rfl

/-- **The same for inputs of `I` bits and an answer of `O` bits.** -/
theorem ofProg_rightW (p : Prog) (hp : p.fits W = true) (I O : ℕ) (x y : ℕ → BitVec I) (K : ℕ) (hK : K < 2 ^ W) :
    (ofProg W p).answerW W I O x y K = some (p.answerW W O x y K) := by
  simp only [Prog.fits, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨h0, hN⟩, hb⟩, hf⟩ := hp
  have v1 : p.body.vars ≤ p.vars := by unfold Prog.vars; omega
  have v2 : p.fin.vars ≤ p.vars := by unfold Prog.vars; omega
  have v3 : p.res.vars ≤ p.vars := by unfold Prog.vars; omega
  have v0 : 1 < p.vars := by unfold Prog.vars; omega
  unfold CFun.answerW ofProg
  rw [if_pos ⟨v0, h0, hK⟩, timesO_some (g := fun k s => p.stepW (x k) (y k) s) K _ (fun k _ s => by rw [stm_run h0 hN _ _ _ v1 hb]; rfl)]
  simp only [Option.bind_some]
  rw [stm_run h0 hN _ _ _ v2 hf]
  simp only [CStm.run, Option.bind_some]
  rw [exp_run h0 hN _ v3]; rfl

end One.C
