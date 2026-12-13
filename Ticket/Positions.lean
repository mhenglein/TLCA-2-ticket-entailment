import Ticket.Inhabitants
import Ticket.Outer

/-! In an atomic body at order two, no inner binder can occur.
A sibling may use any subset of the outer positions. Its newest position
suffices to test the order constraint at the parent. -/
namespace Ticket.Boundary

variable {l r u z : Scope} {a b : Ty} {k : Bool} {t : Term} {d : Nat}
  {x y : Nat × Ty}

def Descending (z : Scope) := z.Pairwise (fun a b => a.1 > b.1)

theorem Split.members (h : Split l r u) (p : Nat × Ty) : p ∈ u ↔ p ∈ l ∨ p ∈ r := by
  induction h with
  | nil => simp
  | left _ ih | right _ ih | both _ ih => simp only [List.mem_cons,ih]; grind

theorem join_positions (i : l.Sublist z) (j : r.Sublist z) :
    ∃ u, u.Sublist z ∧ Split l r u := by
  induction z generalizing l r with
  | nil => cases i; cases j; exact ⟨_,.slnil,.nil⟩
  | cons p z ih =>
    cases i with
    | cons _ i =>
      cases j with
      | cons _ j =>
        obtain ⟨_,g,h⟩ := ih i j
        exact ⟨_,g.cons _,h⟩
      | cons_cons _ j =>
        obtain ⟨_,g,h⟩ := ih i j
        exact ⟨_,g.cons_cons _,.right h⟩
    | cons_cons _ i =>
      cases j with
      | cons _ j =>
        obtain ⟨_,g,h⟩ := ih i j
        exact ⟨_,g.cons_cons _,.left h⟩
      | cons_cons _ j =>
        obtain ⟨_,g,h⟩ := ih i j
        exact ⟨_,g.cons_cons _,.both h⟩

theorem Ordered.members (h : Ordered l r u) (p : Nat × Ty) : p ∈ u ↔ p ∈ l ∨ p ∈ r := by
  apply Split.members
  cases h with
  | nil => exact .nil
  | right e => exact .right e
  | both e => exact .both e

theorem Ordered.newest (h : Ordered l (y::r) u) : u.head? = some y := by
  cases h <;> rfl

theorem newest_iff (dec : Descending z) (i : (x::l).Sublist z) (j : (y::r).Sublist z) :
    x.1 ≤ y.1 ↔ ∃ u, u.Sublist z ∧ Ordered (x::l) (y::r) u := by
  constructor
  · intro le
    obtain ⟨u,s,h⟩ := join_positions i j
    have d := List.Pairwise.sublist s dec
    refine ⟨_,s,?_⟩
    cases h with
    | both e => exact .both e
    | right e => exact .right e
    | left e =>
      have g := (e.members y).mpr (.inr List.mem_cons_self)
      exact False.elim (Nat.not_lt_of_ge le ((List.pairwise_cons.mp d).1 _ g))
  · rintro ⟨_,s,h⟩
    have d := List.Pairwise.sublist s dec
    cases h with
    | both => exact Nat.le_refl _
    | right e =>
      have g := (e.members x).mpr (.inl List.mem_cons_self)
      exact Nat.le_of_lt ((List.pairwise_cons.mp d).1 _ g)

def Term.binderFree : Term → Prop
  | .var _ => True
  | .lam _ => False
  | .app t u => t.binderFree ∧ u.binderFree

theorem Has.binderFree (p : Has d t k z a) (h : ∀ i ∈ z, i.2.order ≤ 1)
    (g : k = true ∨ a.order = 0) : t.binderFree ∧ z ≠ [] := by
  induction p with
  | var => exact ⟨trivial,by simp⟩
  | neu _ ih => exact ih h (.inl rfl)
  | lam => simp [Ty.order] at g
  | app f _ e ih jh =>
    have left := fun i m => h i (e.subsets.1 m)
    have right := fun i m => h i (e.subsets.2 m)
    obtain ⟨_,i,j⟩ := f.normal
    obtain ⟨_,m,s⟩ := i.head rfl
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
    have low := Nat.le_trans (spine_order s) (left v hv)
    rw [Ty.order] at low
    refine ⟨⟨(ih left (.inl rfl)).1,(jh right (.inr (by omega))).1⟩,?_⟩
    have mem := e.subsets.1 hv
    intro emp
    rw [emp] at mem
    exact List.not_mem_nil mem

end Ticket.Boundary
