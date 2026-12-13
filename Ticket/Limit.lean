import Ticket.Alternating

/-! The alternating example has unbounded proofs, yet every finite
choice of permitted stacks admits only finitely many shapes. -/
namespace Ticket.Blocks.Alternating
open Boundary

variable {W : List Ctx} {a : Ty} {z v : Ctx} {k : Bool} {t : Shape Ty}

def top (v : Ctx) := decide (v.head? = some p)

theorem neutral {n : Nat} (h : NF k z a n) (e : k = true) (c : z ⊆ neg) : a ∈ neg := by
  induction h with
  | var => exact c (.head _)
  | app _ _ m ih _ =>
    have i := ih rfl (List.Subset.trans m.merge.subL.subset c)
    exact (negative false _ i).1
  | neu | lam => contradiction

theorem height {m : Nat} (size : ∀ u ∈ W, List.length u ≤ m)
    (g : Builds id t k z a) (c : z ⊆ neg) (e : k = true ∨ a ∈ pos)
    (i : v ∈ stacks W t) :
    t.height ≤ 12 * (m - v.length) + score (top v) k a := by
  induction g generalizing v with
  | var =>
    rw [Shape.height]
    unfold score
    simp only [if_true]
    repeat' first | omega | split
  | @neu z a t g ih =>
    have u := ih c (.inl rfl) i
    have j := (positive (top v) a (e.resolve_left (by decide))).1
    rw [Shape.height]; omega
  | @app x y l r z t u g h p ih jh =>
    have i' := List.Subset.trans p.merge.subL.subset c
    have j' := List.Subset.trans p.merge.subR.subset c
    have f := neutral g.normal rfl i'
    have d : y ∈ neg ∧ x ∈ pos ∧ score (top v) true (x ⟶ y) < score (top v) true y ∧
        score (top v) false x < score (top v) true y := negative (top v) _ f
    obtain ⟨k,l⟩ := pass_app.mp i
    have a' := ih i' (.inl rfl) k
    have b' := jh j' (.inr d.2.1) l
    rw [Shape.height]; omega
  | @lam z x y u g ih =>
    have j := e.resolve_left (by decide)
    have r := positive (top v) _ j
    have d : x ∈ neg ∧ y ∈ pos ∧
        (top v = decide (x = p) → score (top v) false y < score (top v) false (x ⟶ y)) :=
      r.2.2
    have f {w : Ctx} := ih (v := w) (List.cons_subset.mpr ⟨d.1,c⟩) (.inr d.2.1)
    rw [Shape.height]
    rcases (pass_lam.mp i).2 with a|⟨b,a⟩
    · have l := size _ ((stacks_sub _ _).subset a)
      rw [List.length_cons] at l
      have n := f a
      simp only [List.length_cons,id_eq] at n
      have k := (positive (top (x::v)) _ d.2.1).2.1
      have u := r.1
      omega
    · have n := f a
      have k := d.2.2 (by simp [top,b])
      omega

theorem finite_each (W : List Ctx) : Listed (Slice W A) := by
  obtain ⟨m,size⟩ := list_bound W List.length
  refine ⟨candidates id (12*m + 12) (goalOf A),?_⟩
  rintro t ⟨g,i⟩
  exact Builds.mem g (by
    have b := height size g (by simp) (.inr (.head _)) i
    simpa only [List.length_nil,Nat.sub_zero,show score (top []) false A = 12 from rfl] using b)

theorem obstruction (W : List Ctx) :
    A.order = 3 ∧ ¬ Listed (Inhabitant A) ∧ finiteSlice W A = true ∧ classify W A = none := by
  have f := (finiteSlice_iff W A).mpr (finite_each W)
  have h : ¬ included W A = true := fun g => infinite ((included_finite g).mp f)
  exact ⟨order,infinite,f,by simp [classify,f,h]⟩

end Ticket.Blocks.Alternating
