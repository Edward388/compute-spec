import One.Decide

/-!
# The whole matrix with the fast kernel: one block of 256 threads for one place

The launches are those of `plan`, counted in blocks: a card with `B = 1`, whose `G` is the number of blocks of one launch, with `G * 256 < 2^32`,
so that the 256 threads of every block are counted too. Not in this file: the arithmetic of the addresses in 64-bit words, and the letters.
-/

namespace One.Bits

open One.Block One.Gpu

variable {r : ℝ → ℝ}

/-- One block ran on the rows `x` and `y`, in some order of its threads, starting with any boxes, with some choice of fused operations, and wrote `v`. -/
def Ran (c : Fp r) (x y : ℕ → BitVec 16) (n : ℕ) (v : BitVec 16) : Prop :=
  ∃ (f : Fuse) (m m' m'' : ℕ → ℕ × ℕ), After 256 (own fun t => loop c f x y n t ((n + 255) / 256)) m m' ∧ Halves (both c) 256 8 m' m'' ∧
    final c f x y n (m'' 0) = some v

theorem Ran.right {c : Fp r} {x y : ℕ → BitVec 16} {n : ℕ} {v : BitVec 16} (h : Ran c x y n v) (hn : n ≤ 2 ^ 20) : Answer (fun k : Fin n => x k) (fun k : Fin n => y k) v := by
  obtain ⟨f, m, m', m'', a, b, e⟩ := h
  obtain ⟨w, e', g⟩ := final_right c f x y n hn a b
  rw [e] at e'
  rwa [Option.some.inj e']

/-- Every block gets to its end and writes something. -/
theorem ran_exists (c : Fp r) (f : Fuse) (x y : ℕ → BitVec 16) (n : ℕ) (hn : n ≤ 2 ^ 20) : ∃ v, Ran c x y n v := by
  obtain ⟨m', m'', a, b⟩ := block_ends c f x y n fun _ => (0, 0)
  obtain ⟨v, e, _⟩ := final_right c f x y n hn a b
  exact ⟨v, f, _, m', m'', a, b, e⟩

/-- Whatever is written to a place is good, and it is written: then what stands there at the end is good. Untouched places stay. -/
theorem writes_good (P : ℕ → BitVec 16 → Prop) (w : List (ℕ × BitVec 16)) (h : ∀ e ∈ w, P e.1 e.2) : ∀ z : ℕ → BitVec 16, ∀ p,
    ((∃ e ∈ w, e.1 = p) → P p (writes (w.map some) z p)) ∧ ((∀ e ∈ w, e.1 ≠ p) → writes (w.map some) z p = z p) := by
  induction w with
  | nil => intro z p; exact ⟨fun ⟨_, m, _⟩ => absurd m List.not_mem_nil, fun _ => rfl⟩
  | cons a w ih =>
    intro z p
    have s : writes ((a :: w).map some) z = writes (w.map some) (Function.update z a.1 a.2) := rfl
    obtain ⟨i1, i2⟩ := ih (fun e m => h e (List.mem_cons_of_mem _ m)) (Function.update z a.1 a.2) p
    rw [s]
    constructor
    · intro _
      by_cases q : ∃ e ∈ w, e.1 = p
      · exact i1 q
      · push Not at q
        rename_i g
        obtain ⟨e, m, l⟩ := g
        rcases List.mem_cons.1 m with t | t
        · subst t; subst l
          rw [i2 q, Function.update_self]
          exact h _ List.mem_cons_self
        · exact absurd l (q e t)
    · intro g
      rw [i2 fun e m => g e (List.mem_cons_of_mem _ m), Function.update_of_ne (g a List.mem_cons_self).symm]

/-- **The fast kernel gives the right matrix.** `x`: R rows of K numbers, `y`: the C columns of the second matrix, K numbers each. Any inputs.
Any order of the blocks of all launches, any order of the threads in each block. No launch has 2^32 threads or more. Afterwards every place holds the
exact sum of its products rounded once, and nothing past the end is touched. Conditions: K at most 2^20, and fp64 as in `Fp`. -/
theorem fast_all (c : Fp r) (d : Card) (hd : d.B = 1) (h256 : d.G * 256 < 2 ^ 32) (x y z : ℕ → BitVec 16) (R C K : ℕ) (hK : K ≤ 2 ^ 20)
    (order : List (Launch × ℕ))
    (ho : ∀ q : Launch × ℕ, q ∈ order ↔ q.1 ∈ plan d (R * C) ∧ q.2 < q.1.blocks) (v : Launch × ℕ → BitVec 16)
    (hv : ∀ q ∈ order, Ran c (fun j => x ((q.1.first + q.2) / C * K + j)) (fun j => y ((q.1.first + q.2) % C * K + j)) K (v q)) :
    (∀ l ∈ plan d (R * C), l.blocks * 256 < 2 ^ 32) ∧
      (∀ p, p < R * C → Right x y C K p (writes ((order.map fun q => (q.1.first + q.2, v q)).map some) z p)) ∧
      ∀ p, R * C ≤ p → writes ((order.map fun q => (q.1.first + q.2, v q)).map some) z p = z p := by
  have good : ∀ e ∈ order.map (fun q => (q.1.first + q.2, v q)), Right x y C K e.1 e.2 := by
    intro e m
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 m
    exact (hv q hq).right hK
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hl
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (min_le_left _ _)) h256
  · intro p hp
    obtain ⟨l, hl, b, hb, t, ht, e⟩ := plan_reaches d (R * C) p hp
    refine (writes_good _ _ good z p).1 ⟨_, List.mem_map.2 ⟨(l, b), (ho _).2 ⟨hl, hb⟩, rfl⟩, ?_⟩
    rw [hd] at ht e
    show l.first + b = p
    omega
  · intro p hp
    refine (writes_good _ _ good z p).2 fun e m => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 m
    obtain ⟨h1, h2⟩ := (ho q).1 hq
    obtain ⟨j, hj, e⟩ := List.mem_map.1 h1
    have h3 : q.2 < R * C - j * (d.G * d.B) := by
      have : q.1.blocks ≤ (R * C - j * (d.G * d.B) + d.B - 1) / d.B := by rw [← e]; exact min_le_right _ _
      rw [hd, Nat.div_one, Nat.add_sub_cancel] at this
      rw [hd]; omega
    have h4 : q.1.first = j * (d.G * d.B) := by rw [← e]
    show q.1.first + q.2 ≠ p
    omega

end One.Bits

#print axioms One.Bits.fast_all
#print axioms One.Bits.ran_exists
