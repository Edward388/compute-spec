import One.CRight

/-!
# The kernel for a GPU: CUDA and HIP from the same tree

The function of one output is the C function, letter for letter (`letters theC`). Around it stands a kernel in which one thread writes one place:

    W i = first + blockIdx * blockDim + threadIdx ;
    if ( i < rows * cols ) { z [ i ] = answer ( x + ( i / cols ) * n , y + ( i % cols ) * n , n ) ; }

CUDA and HIP differ only in the first lines of the file. Proved here: every thread has a meaning (no division by zero, no place outside the arrays),
what it writes is the right answer of its place, whatever the order of the threads, and the launches of `plan` reach every place while each of them
stays within the number of threads that the chip takes at once.
-/

set_option linter.all false

namespace One.Gpu
open One One.C

/-! ## Tree and meaning -/

inductive Var | first | block | size | thread | rows | cols | n | i
  deriving DecidableEq, Repr
inductive Op | add | mul | div | mod
  deriving DecidableEq, Repr
inductive Ex
  | v (a : Var)
  | bin (o : Op) (a b : Ex)
  deriving DecidableEq, Repr

structure Kernel where
  place : Ex
  bound : Ex
  xAt : Ex
  yAt : Ex
  deriving DecidableEq, Repr

abbrev Env := Var → BitVec 64

/-- 64-bit words; a division by zero has no meaning -/
def Op.run (o : Op) (a b : BitVec 64) : Option (BitVec 64) :=
  match o with
  | .add => some (a + b)
  | .mul => some (a * b)
  | .div => if b = 0 then none else some (a / b)
  | .mod => if b = 0 then none else some (a % b)

def Ex.run (e : Env) : Ex → Option (BitVec 64)
  | .v a => some (e a)
  | .bin o a b => (a.run e).bind fun x => (b.run e).bind fun y => o.run x y

/-- What one thread does. `sx sy sz`: the lengths of the arrays. `none`: no meaning. `some none`: it writes nothing. `some (some (p, r))`: it writes r to place p. -/
def Kernel.run (k : Kernel) (f : CFun) (x y : ℕ → BitVec 16) (sx sy sz : ℕ) (e : Env) : Option (Option (ℕ × BitVec 16)) :=
  (k.place.run e).bind fun i =>
    let e := Function.update e .i i
    (k.bound.run e).bind fun m =>
      if i.toNat < m.toNat then
        (k.xAt.run e).bind fun a => (k.yAt.run e).bind fun b =>
          if a.toNat + (e .n).toNat ≤ sx ∧ b.toNat + (e .n).toNat ≤ sy ∧ i.toNat < sz then
            (f.answer 64 (fun j => x (a.toNat + j)) (fun j => y (b.toNat + j)) (e .n).toNat).map fun r => some (i.toNat, r)
          else none
      else some none

/-- the kernel that is printed -/
def theKernel : Kernel where
  place := .bin .add (.v .first) (.bin .add (.bin .mul (.v .block) (.v .size)) (.v .thread))
  bound := .bin .mul (.v .rows) (.v .cols)
  xAt := .bin .mul (.bin .div (.v .i) (.v .cols)) (.v .n)
  yAt := .bin .mul (.bin .mod (.v .i) (.v .cols)) (.v .n)

/-- the numbers a thread sees: thread t of block b, in a launch of blocks of B threads that starts at place F -/
def env (F b B t R C K : ℕ) : Env := fun
  | .first => BitVec.ofNat 64 F | .block => BitVec.ofNat 64 b | .size => BitVec.ofNat 64 B | .thread => BitVec.ofNat 64 t
  | .rows => BitVec.ofNat 64 R | .cols => BitVec.ofNat 64 C | .n => BitVec.ofNat 64 K | .i => 0

/-- the right answer of place p: row p / C of x times row p % C of y (y holds the columns one after another) -/
def Right (x y : ℕ → BitVec 16) (C K p : ℕ) (r : BitVec 16) : Prop :=
  Answer (fun k : Fin K => x (p / C * K + k)) (fun k : Fin K => y (p % C * K + k)) r

/-- the answer that the C function gives for place p -/
def value (x y : ℕ → BitVec 16) (C K p : ℕ) : BitVec 16 :=
  (theC.answer 64 (fun j => x (p / C * K + j)) (fun j => y (p % C * K + j)) K).getD 0

theorem value_right (x y : ℕ → BitVec 16) (C K p : ℕ) (hK : K ≤ 2 ^ 20) :
    theC.answer 64 (fun j => x (p / C * K + j)) (fun j => y (p % C * K + j)) K = some (value x y C K p) ∧ Right x y C K p (value x y C K p) := by
  have h := ofProg_right (wholeSum onC) theC_fits (fun j => x (p / C * K + j)) (fun j => y (p % C * K + j)) K (by omega)
  have g := wholeSum_onC (fun j => x (p / C * K + j)) (fun j => y (p % C * K + j)) K hK
  have h' : theC.answer 64 (fun j => x (p / C * K + j)) (fun j => y (p % C * K + j)) K = some _ := h
  unfold value Right
  rw [h']
  exact ⟨rfl, g⟩

/-- **One thread**: it always has a meaning; it writes the answer of its own place, or nothing when the place is past the end. -/
theorem thread_right (x y : ℕ → BitVec 16) (F b B t R C K : ℕ) (hK : K ≤ 2 ^ 20) (hP : F + (b * B + t) < 2 ^ 64) (hb : b < 2 ^ 64) (hB : B < 2 ^ 64)
    (hRC : R * C < 2 ^ 64) (hR : R * K < 2 ^ 64) (hC : C * K < 2 ^ 64) (hR' : R < 2 ^ 64) (hC' : C < 2 ^ 64) :
    theKernel.run theC x y (R * K) (C * K) (R * C) (env F b B t R C K) =
      some (if F + (b * B + t) < R * C then some (F + (b * B + t), value x y C K (F + (b * B + t))) else none) := by
  set p := F + (b * B + t) with hp
  have hF : F < 2 ^ 64 := by omega
  have ht : t < 2 ^ 64 := by omega
  have hbB : b * B < 2 ^ 64 := by omega
  have e1 : BitVec.ofNat 64 F + (BitVec.ofNat 64 b * BitVec.ofNat 64 B + BitVec.ofNat 64 t) = BitVec.ofNat 64 p := by
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  have tp : (BitVec.ofNat 64 p).toNat = p := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hP]
  have tC : (BitVec.ofNat 64 C).toNat = C := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hC']
  have tK : (BitVec.ofNat 64 K).toNat = K := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have tRC : (BitVec.ofNat 64 R * BitVec.ofNat 64 C).toNat = R * C := by rw [← BitVec.ofNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRC]
  simp only [Kernel.run, theKernel, Ex.run, Op.run, env, Option.bind_some, Function.update, e1]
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
    rw [if_pos ⟨m1, m2, h⟩, (value_right x y C K p hK).1]; rfl
  · simp only [if_neg h]

/-! ## All threads, in any order -/

/-- the memory after the threads of a list have written, one after another -/
def writes (w : List (Option (ℕ × BitVec 16))) (z : ℕ → BitVec 16) : ℕ → BitVec 16 :=
  w.foldl (fun z a => match a with | none => z | some (p, r) => Function.update z p r) z

theorem writes_value (V : ℕ → BitVec 16) (N : ℕ) (L : List ℕ) : ∀ z : ℕ → BitVec 16, ∀ q,
    writes (L.map fun p => if p < N then some (p, V p) else none) z q = if q ∈ L ∧ q < N then V q else z q := by
  induction L with
  | nil => intro z q; simp [writes]
  | cons a L ih =>
    intro z q
    have s : writes ((a :: L).map fun p => if p < N then some (p, V p) else none) z q
        = writes (L.map fun p => if p < N then some (p, V p) else none) (if a < N then Function.update z a (V a) else z) q := by
      unfold writes; rw [List.map_cons, List.foldl_cons]; split_ifs <;> rfl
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

/-! ## The launches -/

/-- one launch: the first place, and how many blocks -/
structure Launch where
  first : ℕ
  blocks : ℕ
  deriving DecidableEq, Repr

/-- the chip card: threads in a block, most blocks in one launch -/
structure Card where
  B : ℕ
  G : ℕ
  hB : 0 < B
  hG : 0 < G
  /-- the number of threads of one launch fits in 32 bits. HIP needs this; CUDA would take more blocks -/
  small : G * B < 2 ^ 32

/-- the launches for N places -/
def plan (c : Card) (N : ℕ) : List Launch :=
  (List.range ((N + c.G * c.B - 1) / (c.G * c.B))).map fun j => ⟨j * (c.G * c.B), min c.G ((N - j * (c.G * c.B) + c.B - 1) / c.B)⟩

/-- Every place is reached: some launch, some block of it, some thread of the block. -/
theorem plan_reaches (c : Card) (N p : ℕ) (hp : p < N) : ∃ l ∈ plan c N, ∃ b < l.blocks, ∃ t < c.B, l.first + (b * c.B + t) = p := by
  have hB := c.hB
  have hGB : 0 < c.G * c.B := Nat.mul_pos c.hG hB
  set S := c.G * c.B with hS
  have e1 : p / S * S + p % S = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p S
  have e2 : p % S / c.B * c.B + p % S % c.B = p % S := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have m : p % S < S := Nat.mod_lt _ hGB
  refine ⟨⟨p / S * S, min c.G ((N - p / S * S + c.B - 1) / c.B)⟩, ?_, p % S / c.B, ?_, p % S % c.B, Nat.mod_lt _ hB, ?_⟩
  · refine List.mem_map.2 ⟨p / S, List.mem_range.2 ?_, rfl⟩
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hGB, Nat.add_mul, Nat.one_mul]; omega
  · refine lt_min ?_ ?_
    · rw [Nat.div_lt_iff_lt_mul hB]; exact m
    · rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hB, Nat.add_mul, Nat.one_mul]; omega
  · show p / S * S + (p % S / c.B * c.B + p % S % c.B) = p
    omega

/-- No launch has more threads than the chip takes, and no thread number leaves 64 bits. -/
theorem plan_small (c : Card) (N : ℕ) (hN : N < 2 ^ 63) : ∀ l ∈ plan c N, l.blocks * c.B < 2 ^ 32 ∧ l.first + l.blocks * c.B < 2 ^ 64 := by
  intro l hl
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
  have hGB : 0 < c.G * c.B := Nat.mul_pos c.hG c.hB
  have hs := c.small
  have h1 : min c.G ((N - j * (c.G * c.B) + c.B - 1) / c.B) * c.B ≤ c.G * c.B := Nat.mul_le_mul_right _ (min_le_left _ _)
  have h2 : j * (c.G * c.B) + c.G * c.B ≤ N + c.G * c.B - 1 := by
    have := List.mem_range.1 hj; rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hGB, Nat.add_mul, Nat.one_mul] at this; exact this
  constructor
  · show min c.G _ * c.B < _; omega
  · show j * (c.G * c.B) + min c.G _ * c.B < _; omega

/-- what all threads of the plan do: launch l, block b, thread t -/
structure Id where
  l : Launch
  b : ℕ
  t : ℕ

/-- `order` holds every thread of every launch at least once and no others; nothing is said about their order -/
def Complete (c : Card) (N : ℕ) (order : List Id) : Prop :=
  ∀ q : Id, q ∈ order ↔ q.l ∈ plan c N ∧ q.b < q.l.blocks ∧ q.t < c.B

/-- **The kernel gives the right matrix.** x: R rows of K numbers; y: C rows of K numbers (the columns of the second matrix). For every order of the
threads: each of them has a meaning, afterwards every place holds the exact sum of its products rounded once, and nothing past the end is touched. -/
theorem kernel_right (c : Card) (x y : ℕ → BitVec 16) (z : ℕ → BitVec 16) (R C K : ℕ) (hK : K ≤ 2 ^ 20) (hRC : R * C < 2 ^ 63)
    (hR : R * K < 2 ^ 64) (hC : C * K < 2 ^ 64) (hR' : R < 2 ^ 64) (hC' : C < 2 ^ 64) (order : List Id) (ho : Complete c (R * C) order) :
    ∃ w, order.mapM (fun q => theKernel.run theC x y (R * K) (C * K) (R * C) (env q.l.first q.b c.B q.t R C K)) = some w ∧
      (∀ p, p < R * C → Right x y C K p (writes w z p)) ∧ ∀ p, R * C ≤ p → writes w z p = z p := by
  let place : Id → ℕ := fun q => q.l.first + (q.b * c.B + q.t)
  have hs := c.small
  have hG := c.hG
  have hBB : c.B < 2 ^ 32 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hG) hs
  have one : ∀ q ∈ order, theKernel.run theC x y (R * K) (C * K) (R * C) (env q.l.first q.b c.B q.t R C K)
      = some (if place q < R * C then some (place q, value x y C K (place q)) else none) := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := (ho q).1 hq
    obtain ⟨s1, s2⟩ := plan_small c (R * C) hRC _ h1
    have h4 : q.b * c.B + c.B ≤ q.l.blocks * c.B := by have := Nat.mul_le_mul_right c.B (Nat.succ_le_of_lt h2); rw [Nat.succ_mul] at this; exact this
    have h5 : q.b ≤ q.b * c.B := Nat.le_mul_of_pos_right _ c.hB
    exact thread_right x y q.l.first q.b c.B q.t R C K hK (by omega) (by omega) (by omega) (by omega) hR hC hR' hC'
  have all : ∀ L : List Id, (∀ q ∈ L, q ∈ order) → L.mapM (fun q => theKernel.run theC x y (R * K) (C * K) (R * C) (env q.l.first q.b c.B q.t R C K))
      = some ((L.map place).map fun p => if p < R * C then some (p, value x y C K p) else none) := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons a L ih =>
      intro h
      rw [List.mapM_cons, one a (h a List.mem_cons_self), ih fun q hq => h q (List.mem_cons_of_mem _ hq)]; rfl
  refine ⟨_, all order fun _ h => h, ?_, ?_⟩
  · intro p hp
    obtain ⟨l, hl, b, hb, t, ht, e⟩ := plan_reaches c (R * C) p hp
    rw [writes_value, if_pos ⟨List.mem_map.2 ⟨⟨l, b, t⟩, (ho _).2 ⟨hl, hb, ht⟩, e⟩, hp⟩]
    exact (value_right x y C K p hK).2
  · intro p hp
    rw [writes_value, if_neg (by omega)]

/-! ## Every place exactly once -/

/-- the place that thread t of block b of launch l writes -/
def Id.place (c : Card) (q : Id) : ℕ := q.l.first + (q.b * c.B + q.t)

/-- **Every place below N belongs to exactly one thread of exactly one launch**: none is left out, none is written twice. -/
theorem plan_once (c : Card) (N p : ℕ) (hp : p < N) :
    ∃! q : Id, (q.l ∈ plan c N ∧ q.b < q.l.blocks ∧ q.t < c.B) ∧ q.place c = p := by
  obtain ⟨l, hl, b, hb, t, ht, e⟩ := plan_reaches c N p hp
  refine ⟨⟨l, b, t⟩, ⟨⟨hl, hb, ht⟩, e⟩, ?_⟩
  have key : ∀ q : Id, (q.l ∈ plan c N ∧ q.b < q.l.blocks ∧ q.t < c.B) → q.place c = p →
      q.l = ⟨p / (c.G * c.B) * (c.G * c.B), min c.G ((N - p / (c.G * c.B) * (c.G * c.B) + c.B - 1) / c.B)⟩ ∧ q.b = p % (c.G * c.B) / c.B ∧ q.t = p % (c.G * c.B) % c.B := by
    rintro ⟨l, b, t⟩ ⟨h1, h2, h3⟩ h4
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h1
    simp only [Id.place] at h2 h3 h4 ⊢
    have hGB : 0 < c.G * c.B := Nat.mul_pos c.hG c.hB
    have h5 : b < c.G := lt_of_lt_of_le h2 (min_le_left _ _)
    have h6 : b * c.B + t < c.G * c.B := by have := Nat.mul_le_mul_right c.B (Nat.succ_le_of_lt h5); rw [Nat.succ_mul] at this; omega
    have h7 : p / (c.G * c.B) = j := by rw [← h4, Nat.add_comm, Nat.add_mul_div_right _ _ hGB, Nat.div_eq_of_lt h6, Nat.zero_add]
    have h8 : p % (c.G * c.B) = b * c.B + t := by rw [← h4, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h6]
    rw [h7, h8]
    refine ⟨rfl, ?_, ?_⟩
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ c.hB, Nat.div_eq_of_lt h3, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h3]
  rintro ⟨l', b', t'⟩ ⟨h, h'⟩
  obtain ⟨a1, a2, a3⟩ := key _ h h'
  obtain ⟨b1, b2, b3⟩ := key ⟨l, b, t⟩ ⟨hl, hb, ht⟩ e
  simp only at a1 a2 a3 b1 b2 b3
  rw [a1, a2, a3, b1, b2, b3]

/-! ## The program that starts the launches

    for ( W first = 0 ; first < rows * cols ; first += G * B ) {
      W left = rows * cols - first ; W blocks = left / B + ( left % B != 0 ) ;
      START ( blocks < G ? blocks : G , B ) ( ... first ... ) ; }
-/

/-- its meaning with 64-bit words: the launches in turn; `none` if it does not end within `fuel` rounds -/
def starts (c : Card) (N : BitVec 64) : ℕ → BitVec 64 → Option (List Launch)
  | 0, _ => none
  | fuel + 1, first =>
    if first.toNat < N.toNat then
      let left := N - first
      let blocks := left / BitVec.ofNat 64 c.B + (if left % BitVec.ofNat 64 c.B ≠ 0 then 1 else 0)
      (starts c N fuel (first + BitVec.ofNat 64 (c.G * c.B))).map fun r => ⟨first.toNat, (if blocks.toNat < c.G then blocks else BitVec.ofNat 64 c.G).toNat⟩ :: r
    else some []

theorem ceil_div (a B : ℕ) (hB : 0 < B) : (a + B - 1) / B = a / B + if a % B ≠ 0 then 1 else 0 := by
  have h := Nat.div_add_mod a B
  have m := Nat.mod_lt a hB
  set q := a / B
  set r := a % B
  by_cases r0 : r = 0
  · rw [if_neg (by simpa using r0)]
    have : a + B - 1 = (B - 1) + B * q := by omega
    rw [this, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (by omega)]; omega
  · rw [if_pos (by simpa using r0)]
    have : a + B - 1 = (r - 1) + B * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [this, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (by omega)]; omega

/-- **The printed loop starts exactly the launches of the plan**, in this order, and ends. -/
theorem starts_plan (c : Card) (N : ℕ) (hN : N < 2 ^ 63) : ∃ fuel, starts c (BitVec.ofNat 64 N) fuel 0 = some (plan c N) := by
  have hGB : 0 < c.G * c.B := Nat.mul_pos c.hG c.hB
  have hs := c.small
  have hB1 : c.B ≤ c.G * c.B := Nat.le_mul_of_pos_left _ c.hG
  have hG1 : c.G ≤ c.G * c.B := Nat.le_mul_of_pos_right _ c.hB
  have tN : (BitVec.ofNat 64 N).toNat = N := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have tB : (BitVec.ofNat 64 c.B).toNat = c.B := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have tG : (BitVec.ofNat 64 c.G).toNat = c.G := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  set S := c.G * c.B with hS
  set M := (N + S - 1) / S with hM
  have ex : ∀ m j, j + m = M → starts c (BitVec.ofNat 64 N) (m + 1) (BitVec.ofNat 64 (j * S)) =
      some ((List.range' j m).map fun j => ⟨j * S, min c.G ((N - j * S + c.B - 1) / c.B)⟩) := by
    intro m
    induction m with
    | zero =>
      intro j hj
      have h1 : N ≤ j * S := by
        have := Nat.lt_mul_div_succ (N + S - 1) hGB
        rw [← hM, ← hj, Nat.add_zero, Nat.mul_add, Nat.mul_one, Nat.mul_comm] at this; omega
      have h2 : j * S ≤ N + S - 1 := by rw [← Nat.le_div_iff_mul_le hGB]; omega
      have tj : (BitVec.ofNat 64 (j * S)).toNat = j * S := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [starts, tj, tN, if_neg (Nat.not_lt.2 h1)]; rfl
    | succ m ih =>
      intro j hj
      have h2 : (j + 1) * S ≤ N + S - 1 := by rw [← Nat.le_div_iff_mul_le hGB]; omega
      have h3 : (j + 1) * S = j * S + S := by rw [Nat.add_mul, Nat.one_mul]
      have h1 : j * S < N := by omega
      have tj : (BitVec.ofNat 64 (j * S)).toNat = j * S := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have tl : (BitVec.ofNat 64 N - BitVec.ofNat 64 (j * S)).toNat = N - j * S := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, tN, tj]; omega), tN, tj]
      have nx : BitVec.ofNat 64 (j * S) + BitVec.ofNat 64 S = BitVec.ofNat 64 ((j + 1) * S) := by rw [← BitVec.ofNat_add, h3]
      have md : ((BitVec.ofNat 64 N - BitVec.ofNat 64 (j * S)) % BitVec.ofNat 64 c.B ≠ 0) ↔ (N - j * S) % c.B ≠ 0 := by
        rw [Ne, ← BitVec.toNat_inj, BitVec.toNat_umod, tl, tB]; simp
      have le1 : (N - j * S) / c.B ≤ N := le_trans (Nat.div_le_self _ _) (by omega)
      have tb : ((BitVec.ofNat 64 N - BitVec.ofNat 64 (j * S)) / BitVec.ofNat 64 c.B +
          (if (BitVec.ofNat 64 N - BitVec.ofNat 64 (j * S)) % BitVec.ofNat 64 c.B ≠ 0 then 1 else 0)).toNat = (N - j * S + c.B - 1) / c.B := by
        rw [ceil_div _ _ c.hB, BitVec.toNat_add, BitVec.toNat_udiv, tl, tB]
        by_cases q : (N - j * S) % c.B ≠ 0
        · rw [if_pos (md.2 q), if_pos q]; simp; omega
        · rw [if_neg (fun h => q (md.1 h)), if_neg q]; simp; omega
      have nb : ((if ((BitVec.ofNat 64 N - BitVec.ofNat 64 (j * S)) / BitVec.ofNat 64 c.B +
          (if (BitVec.ofNat 64 N - BitVec.ofNat 64 (j * S)) % BitVec.ofNat 64 c.B ≠ 0 then 1 else 0)).toNat < c.G then
            (BitVec.ofNat 64 N - BitVec.ofNat 64 (j * S)) / BitVec.ofNat 64 c.B +
              (if (BitVec.ofNat 64 N - BitVec.ofNat 64 (j * S)) % BitVec.ofNat 64 c.B ≠ 0 then 1 else 0)
          else BitVec.ofNat 64 c.G) : BitVec 64).toNat = min c.G ((N - j * S + c.B - 1) / c.B) := by
        rw [apply_ite BitVec.toNat, tb, tG]
        split_ifs with h
        · rw [min_eq_right (le_of_lt h)]
        · rw [min_eq_left (Nat.not_lt.1 h)]
      rw [starts, ← hS, tj, tN, if_pos h1]
      simp only [nx]
      rw [ih (j + 1) (by omega), nb, List.range'_succ, List.map_cons]; rfl
  refine ⟨M + 1, ?_⟩
  have := ex M 0 (by omega)
  rw [Nat.zero_mul] at this
  rw [plan, List.range_eq_range']
  exact this

end One.Gpu
