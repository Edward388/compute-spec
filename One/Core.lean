import One.Spec

/-!
# Core: the small language

One width `W` for all words, no floating point. Every operation has a meaning for every input:
a shift by `W` or more gives 0, a box that does not exist reads as 0 and is not written.
So no program of this language can read or write outside its arrays.
-/

namespace One

inductive Op | add | sub | mul | shl | shr | and | or | xor | lt | eq | div | mod
  deriving DecidableEq, Repr

inductive Exp
  | var (i : ℕ)                      -- v_i; v_0 and v_1 are the two operands of this step
  | lit (n : ℕ)
  | bin (o : Op) (a b : Exp)
  | sel (c a b : Exp)                -- c ≠ 0 ? a : b
  | box (a : Exp)                    -- w[a]
  deriving DecidableEq, Repr

inductive Stm
  | skip
  | set (i : ℕ) (e : Exp)            -- v_i = e
  | put (a e : Exp)                  -- w[a] = e
  | seq (s t : Stm)
  | loop (i n : ℕ) (s : Stm)         -- for v_i = 0 .. n-1
  deriving DecidableEq, Repr

/-- A program: `body` once for each pair of operands, then `fin`; the answer is the low 16 bits of `res`.
All variables and boxes start at 0. -/
structure Prog where
  boxes : ℕ
  body : Stm
  fin : Stm
  res : Exp
  deriving DecidableEq, Repr

structure State (W : ℕ) where
  v : ℕ → BitVec W
  w : ℕ → BitVec W

variable {W : ℕ}

def bit (W : ℕ) (b : Bool) : BitVec W := BitVec.ofNat W b.toNat

def Op.run (o : Op) (a b : BitVec W) : BitVec W :=
  match o with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .shl => a <<< b.toNat
  | .shr => a >>> b.toNat
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .lt => bit W (decide (a.toNat < b.toNat))
  | .eq => bit W (decide (a = b))
  | .div => a / b                  -- x / 0 = 0
  | .mod => a % b                  -- x % 0 = x

def Exp.run (N : ℕ) (s : State W) : Exp → BitVec W
  | .var i => s.v i
  | .lit n => BitVec.ofNat W n
  | .bin o a b => o.run (a.run N s) (b.run N s)
  | .sel c a b => if c.run N s ≠ 0 then a.run N s else b.run N s
  | .box a => if (a.run N s).toNat < N then s.w (a.run N s).toNat else 0

def State.setV (s : State W) (i : ℕ) (x : BitVec W) : State W := { s with v := Function.update s.v i x }
def State.setW (s : State W) (i : ℕ) (x : BitVec W) : State W := { s with w := Function.update s.w i x }

/-- `f` for 0, 1, .., n-1 in turn -/
def times {α : Type*} (n : ℕ) (f : ℕ → α → α) (a : α) : α := n.rec a (fun k r => f k r)

@[simp] theorem times_zero {α : Type*} (f : ℕ → α → α) (a : α) : times 0 f a = a := rfl
@[simp] theorem times_succ {α : Type*} (n : ℕ) (f : ℕ → α → α) (a : α) : times (n + 1) f a = f n (times n f a) := rfl

def Stm.run (N : ℕ) : Stm → State W → State W
  | .skip, s => s
  | .set i e, s => s.setV i (e.run N s)
  | .put a e, s => if (a.run N s).toNat < N then s.setW (a.run N s).toNat (e.run N s) else s
  | .seq a b, s => b.run N (a.run N s)
  | .loop i n b, s => times n (fun k s => b.run N (s.setV i (BitVec.ofNat W k))) s

def State.start : State W := ⟨fun _ => 0, fun _ => 0⟩

/-- one step: the operands into v_0 and v_1, then the body -/
def Prog.step (p : Prog) (a b : BitVec 16) (s : State W) : State W :=
  p.body.run p.boxes ((s.setV 0 (a.setWidth W)).setV 1 (b.setWidth W))

def Prog.steps (p : Prog) (x y : ℕ → BitVec 16) (K : ℕ) : State W := times K (fun k s => p.step (x k) (y k) s) State.start

/-- the answer of program `p` in words of `W` bits -/
def Prog.answer (W : ℕ) (p : Prog) (x y : ℕ → BitVec 16) (K : ℕ) : BitVec 16 :=
  (p.res.run p.boxes (p.fin.run p.boxes (p.steps x y K : State W))).setWidth 16

/-! ## Inputs of `I` bits, an answer of `O` bits -/

def Prog.stepW {I : ℕ} (p : Prog) (a b : BitVec I) (s : State W) : State W :=
  p.body.run p.boxes ((s.setV 0 (a.setWidth W)).setV 1 (b.setWidth W))

def Prog.stepsW {I : ℕ} (p : Prog) (x y : ℕ → BitVec I) (K : ℕ) : State W := times K (fun k s => p.stepW (x k) (y k) s) State.start

/-- the answer of program `p` in words of `W` bits, for inputs of `I` bits: the low `O` bits of `res` -/
def Prog.answerW (W O : ℕ) {I : ℕ} (p : Prog) (x y : ℕ → BitVec I) (K : ℕ) : BitVec O :=
  (p.res.run p.boxes (p.fin.run p.boxes (p.stepsW x y K : State W))).setWidth O

theorem Prog.answer_eq (p : Prog) (x y : ℕ → BitVec 16) (K : ℕ) : p.answer W x y K = p.answerW W 16 x y K := rfl

end One
