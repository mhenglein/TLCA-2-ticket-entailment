import Ticket.Limit

/-! The two order-three examples differ even though both have infinitely
many normal inhabitants. One finite list of stacks suffices for all
proofs of the first. Every such list misses proofs of the second. -/
namespace Ticket.Blocks
open Boundary

instance (B : Ctx) (p : Ty) : Decidable (Uniform B p) := by
  unfold Uniform
  infer_instance

theorem counter_infinite : ¬ Listed (Inhabitant Counter.A) := by
  rw [projection_finite id]
  rintro ⟨xs,f⟩
  obtain ⟨m,h⟩ := list_bound xs Shape.nodes
  have j := Counter.family_valid_of_le id (n := m+2) (m := m+2)
    (by omega) (by omega) (Nat.le_refl _)
  have b := h _ (f _ j)
  have k (n : Nat) (t : Shape Ty) : n ≤ (Counter.wrap id n t).nodes := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => simp only [Counter.wrap,Shape.nodes]; omega
  have l := k (m+2) (Counter.spine id (m+2-1))
  simp only [Counter.family,Shape.nodes] at b
  omega

theorem nonregular_decided :
    Counter.A.order = 3 ∧ ¬ Regular (Language id Counter.A) ∧
    ¬ Listed (Inhabitant Counter.A) ∧
    Blocks.classify (family (binders Counter.A) Counter.p) Counter.A = some false := by
  have i := uniform_included counter_uniform
  have f : ¬ finiteSlice (family (binders Counter.A) Counter.p) Counter.A = true :=
    fun e => counter_infinite ((included_finite i).mp e)
  exact ⟨Counter.order_three,Counter.nonregular _,counter_infinite,by simp [Blocks.classify,f]⟩

end Ticket.Blocks
