import KC.Circuit

/-!
# The order of additions does not matter in a fixed-width adder

`natOps.add w` adds modulo `2^w`. So a chain, a chain in another order and any tree of such adders give the same bits.
This is what allows a synthesis tool, or a reference circuit, to add the terms in another order.
-/

namespace KC.Hw

theorem fold_add_mod {n w : ℕ} (f : Fin n → ℕ) {z : ℕ} (hz : z < 2 ^ w) :
    fold n f (natOps.add w) z = ((∑ i, f i) + z) % 2 ^ w := by
  have key : ∀ l : List (Fin n), l.foldr (fun i r => natOps.add w (f i) r) z = ((l.map f).sum + z) % 2 ^ w := by
    intro l
    induction l with
    | nil => simp [Nat.mod_eq_of_lt hz]
    | cons a l ih =>
      rw [List.foldr_cons, ih, List.map_cons, List.sum_cons]
      show (f a + ((l.map f).sum + z) % 2 ^ w) % 2 ^ w = _
      rw [Nat.add_mod_mod, add_assoc]
  have e : ((List.finRange n).map f).sum = ∑ i, f i := (Fin.sum_univ_def f).symm
  rw [← e]; exact key _

/-- Adding the terms in any order gives the same bits. -/
theorem fold_add_order {n w : ℕ} (f : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) {z : ℕ} (hz : z < 2 ^ w) :
    fold n (fun i => f (σ i)) (natOps.add w) z = fold n f (natOps.add w) z := by
  rw [fold_add_mod _ hz, fold_add_mod _ hz, Equiv.sum_comp σ f]

/-- A tree of two-input adders. -/
inductive AddTree where
  | leaf (a : ℕ)
  | node (l r : AddTree)

def AddTree.sum : AddTree → ℕ
  | leaf a => a
  | node l r => l.sum + r.sum

def AddTree.eval (w : ℕ) : AddTree → ℕ
  | leaf a => a % 2 ^ w
  | node l r => natOps.add w (l.eval w) (r.eval w)

theorem AddTree.eval_eq (w : ℕ) : ∀ t : AddTree, t.eval w = t.sum % 2 ^ w
  | leaf _ => rfl
  | node l r => by
    show (l.eval w + r.eval w) % 2 ^ w = (l.sum + r.sum) % 2 ^ w
    rw [l.eval_eq w, r.eval_eq w, ← Nat.add_mod]

/-- Any tree of adders over the same terms gives the same bits as the chain in `block`. -/
theorem tree_eq_fold {n w : ℕ} (f : Fin n → ℕ) (t : AddTree) (h : t.sum = ∑ i, f i) :
    t.eval w = fold n f (natOps.add w) 0 := by
  rw [t.eval_eq w, h, fold_add_mod f (by positivity), add_zero]

end KC.Hw

#print axioms KC.Hw.fold_add_order
#print axioms KC.Hw.tree_eq_fold
