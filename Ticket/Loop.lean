import Ticket.Outer
import Ticket.Inhabitants

/-! An order-preserving transfer at every order at least two.
The reverse direction is simply modus ponens with I. -/
namespace Ticket.Boundary

def loop (a : Ty) := (result a ⟶ result a) ⟶ a

theorem loop_order (a : Ty) : (loop a).order = max 2 a.order := by
  rw [loop,Ty.order,Ty.order,result_atomic]
  rfl

private theorem last_merge (u : Ty) (z : Ctx) : Merge [u] z (z ++ [u]) := by
  induction z with
  | nil => exact .left .nil
  | cons _ _ ih => exact .right ih

private theorem wrap_first (u : Ty) {z : Ctx} (ne : z ≠ []) :
    RMerge [u] z (z ++ [u]) := by
  cases z with
  | nil => contradiction
  | cons _ _ => exact .right (last_merge _ _)

private theorem wrap_more (u : Ty) (z : Ctx) :
    RMerge [u] (z ++ [u]) (z ++ [u]) := by
  cases z with
  | nil => exact .both .nil
  | cons x z =>
    exact .right (Merge.absorb (List.singleton_sublist.mpr
      (List.mem_append.mpr (.inr (.head _))))).swap

theorem loop_unbounded {a : Ty} (p : Prov a) (n : Nat) :
    ∃ t, Language id (loop a) t ∧ n < t.height := by
  obtain ⟨t,h⟩ := (language_iff id a).mpr p
  obtain ⟨s,g,_⟩ := open_outer h
  rw [List.append_nil] at g
  have ne : binders a ≠ [] := by
    have f := g.normal
    intro i
    rw [i] at f
    have k := result_atomic a
    generalize result a = r at f k
    cases r with
    | arr => simp [Ty.order] at k
    | atom =>
      generalize s.nodes = m at f
      cases f with
      | neu v =>
        obtain ⟨_,m,_⟩ := v.head rfl
        cases m
  have tall (m : Nat) : ∃ u, Builds id u false (binders (loop a)) (result (loop a)) ∧
      m < u.height := by
    simp only [loop,binders,result]
    induction m with
    | zero => exact ⟨_,.neu (.app .var g (wrap_first _ ne)),Shape.positive _⟩
    | succ m ih =>
      obtain ⟨u,j,b⟩ := ih
      exact ⟨_,.neu (.app .var j (wrap_more _ _)),by simp only [Shape.height]; omega⟩
  obtain ⟨u,j,b⟩ := tall n
  obtain ⟨v,h,k⟩ := close_outer (a := loop a) (z := []) (by simpa using j)
  exact ⟨_,h,by omega⟩

theorem loop_iff (a : Ty) : Prov a ↔ ¬ Listed (Inhabitant (loop a)) := by
  rw [projection_finite id]
  constructor
  · rintro p ⟨l,i⟩
    obtain ⟨n,k⟩ := list_bound l Shape.height
    obtain ⟨t,h,b⟩ := loop_unbounded p n
    exact Nat.not_lt_of_ge (k t (i t h)) b
  · intro u
    have v : ∃ t, Language id (loop a) t := by
      apply Classical.byContradiction
      intro h
      exact u ⟨[],fun t i => False.elim (h ⟨t,i⟩)⟩
    exact Prov.mp ((language_iff id (loop a)).mp v) .i

end Ticket.Boundary
