import Ticket.Formula
import Ticket.Loop

/-! All three languages reject out-of-range types. -/
namespace Ticket.Complexity
open Certificate Boundary

def LowProv (a : Ty) := a.order ≤ 2 ∧ Prov a
def LowInfinite (a : Ty) := a.order ≤ 2 ∧ ¬ Listed (Inhabitant a)
def LowFinite (a : Ty) := a.order ≤ 2 ∧ Listed (Inhabitant a)

theorem lowFO : FO Address (fun a : Ty => fun _ => a.order ≤ 2) :=
  FO.le P.input.order P.lit

theorem prov_np : NP LowProv := by
  refine ⟨Address,inferInstance,_,lowFO.conj (acceptsFO (lo := fun _ => 0) P.lit),?_⟩
  intro a
  by_cases l : a.order ≤ 2
  · simp only [LowProv,l,true_and,relational l,(body_iff id l).1]
  · simp [LowProv,l]

theorem infinite_np : NP LowInfinite := by
  refine ⟨Address,inferInstance,_,lowFO.conj (acceptsFO threshP),?_⟩
  intro a
  by_cases l : a.order ≤ 2
  · simp only [LowInfinite,l,true_and,relational l,(body_iff id l).2,projection_finite id]
  · simp [LowInfinite,l]

theorem finite_conp : coNP LowFinite := by
  refine ⟨Address,inferInstance,_,lowFO.neg.disj (acceptsFO threshP),?_⟩
  intro a
  by_cases l : a.order ≤ 2
  · simp only [LowFinite,l,true_and,not_true,false_or,relational l,
      (body_iff id l).2,projection_finite id]
  · simp [LowFinite,l]

theorem loopP : P loop := by unfold loop; list_program

theorem transfer : Reduces LowProv LowInfinite := by
  refine ⟨loop,loopP,?_⟩
  intro a
  simp only [LowProv,LowInfinite,← loop_iff,loop_order]
  have : max 2 a.order ≤ 2 ↔ a.order ≤ 2 := by omega
  rw [this]

end Ticket.Complexity
