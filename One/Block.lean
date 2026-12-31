import KC.MeanFull

/-!
# A block of threads with shared boxes and barriers

Between two barriers every thread runs alone. What a thread does there is given by the boxes that it reads and the values that it writes,
computed from the boxes as they were at the last barrier. This has a meaning only if no box that one thread writes is read or written by another
thread in the same stretch (`Apart`); a program with such a race has no meaning here at all, so a theorem about its result excludes the race.
`anyOrder`: with `Apart`, running the threads one after another, each seeing what the ones before it have written, gives the same boxes in every order.
-/

namespace One.Block

variable {V : Type*}

/-- What one thread does between two barriers: the boxes it reads, and what it writes, given the boxes. -/
structure Act (V : Type*) where
  reads : List ℕ
  box : List ℕ
  put : (ℕ → V) → ℕ → V
  /-- only the boxes it says it reads have an influence -/
  only : ∀ m m' : ℕ → V, (∀ i ∈ reads, m i = m' i) → ∀ i ∈ box, put m i = put m' i

/-- One thread runs alone. -/
def Act.run (a : Act V) (m : ℕ → V) : ℕ → V := fun i => if i ∈ a.box then a.put m i else m i

/-- No race among the first `B` threads. -/
def Apart (B : ℕ) (p : ℕ → Act V) : Prop := ∀ t < B, ∀ u < B, t ≠ u → ∀ i ∈ (p t).box, i ∉ (p u).box ∧ i ∉ (p u).reads

/-- The threads of a list, one after another. -/
def inOrder (p : ℕ → Act V) (l : List ℕ) (m : ℕ → V) : ℕ → V := l.foldl (fun m t => (p t).run m) m

/-- The boxes at the next barrier: box `i` holds what its writer computed from the boxes at the last barrier. -/
def After (B : ℕ) (p : ℕ → Act V) (m m' : ℕ → V) : Prop :=
  Apart B p ∧ (∀ t < B, ∀ i ∈ (p t).box, m' i = (p t).put m i) ∧ ∀ i, (∀ t < B, i ∉ (p t).box) → m' i = m i

theorem inOrder_get {B : ℕ} {p : ℕ → Act V} (h : Apart B p) (l : List ℕ) (hl : l.Nodup) (hB : ∀ t ∈ l, t < B) (m : ℕ → V) :
    (∀ t ∈ l, ∀ i ∈ (p t).box, inOrder p l m i = (p t).put m i) ∧ ∀ i, (∀ t ∈ l, i ∉ (p t).box) → inOrder p l m i = m i := by
  induction l generalizing m with
  | nil => exact ⟨by simp, fun i _ => rfl⟩
  | cons t l ih =>
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 hl
    obtain ⟨g1, g2⟩ := ih n2 (fun u hu => hB u (List.mem_cons_of_mem _ hu)) ((p t).run m)
    have tB := hB t List.mem_cons_self
    constructor
    · intro u hu i hi
      show inOrder p l ((p t).run m) i = _
      rcases List.mem_cons.1 hu with e | e
      · subst e
        rw [g2 i fun w hw => (h u tB w (hB w (List.mem_cons_of_mem _ hw)) (fun e => n1 (e ▸ hw)) i hi).1]
        simp [Act.run, hi]
      · rw [g1 u e i hi]
        have uB := hB u hu
        have ne : t ≠ u := fun q => n1 (q ▸ e)
        refine (p u).only _ _ (fun j hj => ?_) i hi
        have : j ∉ (p t).box := fun q => (h t tB u uB ne j q).2 hj
        simp [Act.run, this]
    · intro i hi
      show inOrder p l ((p t).run m) i = _
      rw [g2 i fun u hu => hi u (List.mem_cons_of_mem _ hu)]
      simp [Act.run, hi t List.mem_cons_self]

/-- **Any order of the threads gives the boxes of `After`.** -/
theorem anyOrder {B : ℕ} {p : ℕ → Act V} (h : Apart B p) (l : List ℕ) (hl : l.Perm (List.range B)) (m : ℕ → V) : After B p m (inOrder p l m) := by
  have mem : ∀ t, t ∈ l ↔ t < B := fun t => by rw [hl.mem_iff, List.mem_range]
  obtain ⟨g1, g2⟩ := inOrder_get h l (hl.nodup_iff.2 List.nodup_range) (fun t ht => (mem t).1 ht) m
  exact ⟨h, fun t ht => g1 t ((mem t).2 ht), fun i hi => g2 i fun t ht => hi t ((mem t).1 ht)⟩

/-- There is only one result. -/
theorem After.unique {B : ℕ} {p : ℕ → Act V} {m a b : ℕ → V} (ha : After B p m a) (hb : After B p m b) : a = b := by
  funext i
  by_cases h : ∃ t < B, i ∈ (p t).box
  · obtain ⟨t, ht, hi⟩ := h
    rw [ha.2.1 t ht i hi, hb.2.1 t ht i hi]
  · push Not at h
    rw [ha.2.2 i h, hb.2.2 i h]

/-! ## The two kinds of stretches of the fast plan -/

/-- Before the first barrier: thread `t` puts its own sum into box `t`. -/
def own (f : ℕ → V) (t : ℕ) : Act V := ⟨[], [t], fun _ _ => f t, fun _ _ _ _ _ => rfl⟩

theorem own_apart (f : ℕ → V) (B : ℕ) : Apart B (own f) := by
  intro t _ u _ ne i hi
  simp only [own, List.mem_singleton] at hi ⊢
  subst hi
  exact ⟨ne, List.not_mem_nil⟩

/-- `if (t < d) S[t] = S[t] + S[t + d]` -/
def half (g : V → V → V) (d t : ℕ) : Act V :=
  if t < d then ⟨[t, t + d], [t], fun m _ => g (m t) (m (t + d)), fun m m' h _ _ => by rw [h t (by simp), h (t + d) (by simp)]⟩
  else ⟨[], [], fun m => m, fun _ _ _ i hi => absurd hi List.not_mem_nil⟩

theorem half_apart (g : V → V → V) (d B : ℕ) : Apart B (half g d) := by
  intro t _ u _ ne i hi
  unfold half at hi ⊢
  split_ifs at hi with h1
  · simp only [List.mem_singleton] at hi
    subst hi
    split_ifs with h2
    · simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨ne, ne, by omega⟩
    · exact ⟨List.not_mem_nil, List.not_mem_nil⟩
  · exact absurd hi List.not_mem_nil

/-- The whole block up to the last barrier: `d = 2^k / 2, ..., 2, 1`. -/
inductive Halves (g : V → V → V) (B : ℕ) : ℕ → (ℕ → V) → (ℕ → V) → Prop
  | done (m) : Halves g B 0 m m
  | next {k m m' m''} (a : After B (half g (2 ^ k)) m m') (b : Halves g B k m' m'') : Halves g B (k + 1) m m''

open KC.TreeSum KC.MeanFull

/-- If box `t` holds what `F` says of tree `f t`, then after the halvings box 0 holds what `F` says of the tree of all. -/
theorem halves_rounds {g : V → V → V} (F : T → V) (hF : ∀ a b, F (.node a b) = g (F a) (F b)) {B k : ℕ} (hB : 2 ^ k ≤ B)
    {m m' : ℕ → V} (h : Halves g B k m m') (f : ℕ → T) (hm : ∀ t < 2 ^ k, m t = F (f t)) : m' 0 = F (rounds k f) := by
  induction k generalizing m f with
  | zero => cases h; exact hm 0 (by norm_num)
  | succ k ih =>
    cases h with
    | next a b =>
      rename_i m1
      have e : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      refine ih (by omega) b (fun t => .node (f t) (f (t + 2 ^ k))) fun t ht => ?_
      have := a.2.1 t (by omega) t (by simp [half, ht])
      rw [this, hF, ← hm t (by omega), ← hm (t + 2 ^ k) (by omega)]
      simp [half, ht]

/-- **The block computes the tree of the proof.** 256 threads; `c t` is what thread `t` has added up for itself, both sums together.
After the first barrier and the 8 halvings, in whatever order the threads run, box 0 holds the two sums of `kernel`. No race occurs. -/
theorem block_right (r : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) {m m' m'' : ℕ → ℝ × ℝ}
    (a : After 256 (own fun t => ((chain x n t ((n + 255) / 256)).fl r, (chain x n t ((n + 255) / 256)).flabs r)) m m')
    (b : Halves (fun p q => (r (p.1 + q.1), r (p.2 + q.2))) 256 8 m' m'') :
    m'' 0 = ((kernel x n).fl r, (kernel x n).flabs r) := by
  refine halves_rounds (fun t => (t.fl r, t.flabs r)) (fun _ _ => rfl) (by norm_num) b _ fun t ht => ?_
  exact a.2.1 t (by norm_num at ht; exact ht) t (by simp [own])

/-- Such a run exists for every order of the threads in every stretch, so `block_right` speaks about something. -/
theorem halves_exist (g : V → V → V) (B k : ℕ) (m : ℕ → V) : ∃ m', Halves g B k m m' := by
  induction k generalizing m with
  | zero => exact ⟨m, .done m⟩
  | succ k ih =>
    obtain ⟨m', h⟩ := ih (inOrder (half g (2 ^ k)) (List.range B) m)
    exact ⟨m', .next (anyOrder (half_apart g _ B) _ (List.Perm.refl _) m) h⟩

/-- One thread's own sum, as its loop computes it: `s = s + p; a = a + |p|`, starting from 0. The addition to 0 is one of them. -/
theorem chain_loop {r : ℝ → ℝ} (x : ℕ → ℝ) (n t k : ℕ) :
    (chain x n t (k + 1)).fl r = (if t + 256 * k < n then r ((chain x n t k).fl r + x (t + 256 * k)) else (chain x n t k).fl r) ∧
      (chain x n t (k + 1)).flabs r = (if t + 256 * k < n then r ((chain x n t k).flabs r + |x (t + 256 * k)|) else (chain x n t k).flabs r) := by
  rw [chain_succ]; split_ifs <;> exact ⟨rfl, rfl⟩

/-- the same halving with a barrier forgotten between two rounds: box 0 is written by thread 0 and read by nobody, but box 1 is written by thread 1
in the round d = 2 and read by thread 0 in the round d = 1: not apart, so it has no meaning -/
example : ¬ Apart 2 (fun t => if t = 0 then half (fun a b : ℕ => a + b) 1 0 else half (fun a b : ℕ => a + b) 2 1) := by
  intro h
  have := (h 1 (by norm_num) 0 (by norm_num) (by norm_num) 1 (by simp [half])).2
  simp [half] at this

end One.Block

#print axioms One.Block.anyOrder
#print axioms One.Block.block_right
