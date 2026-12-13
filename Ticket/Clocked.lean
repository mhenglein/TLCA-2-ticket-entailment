import Ticket.Tableau
import Ticket.Formula

/-! Every polynomially clocked binary machine language belongs to the
descriptive class. This direction supplies hardness for machine NP. -/
namespace Ticket.Complexity.TM

theorem clockP (p : Poly) : P p.run := by
  induction p with
  | arg => exact P.input
  | lit _ => exact P.lit
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j
  | comp _ _ i j => exact i.comp j

section
variable {X V : Type} [Data X] [Data V] {a b : X → V} {d : X → Bool}

theorem read_value (h : P a) (i : P d) : FO V (fun x g => g (a x) = d x) := by
  have p := FO.bit h
  have q := FO.pure (V := V) i
  apply ((p.conj q).disj (p.neg.conj q.neg)).equiv
  intro x g
  cases g (a x) <;> cases d x <;> simp

theorem same_value (h : P a) (i : P b) : FO V (fun x g => g (a x) = g (b x)) := by
  have p := FO.bit h
  have q := FO.bit i
  apply ((p.conj q).disj (p.neg.conj q.neg)).equiv
  intro x g
  cases g (a x) <;> cases g (b x) <;> simp

end

set_option maxHeartbeats 1200000 in
theorem tableFO (M : Machine) (p : Poly) : FO Name (Table M p) := by
  unfold Table Local next input
  repeat' with_reducible first
    | apply FO.all
    | apply FO.ex
    | apply FO.conj
    | apply FO.neg
    | apply FO.imp
    | apply FO.bit
    | apply same_value
    | apply read_value
    | apply FO.equal
    | apply FO.mem
  all_goals list_program
  all_goals first | apply P.comp (clockP p) | apply P.atD
  all_goals list_program

theorem machine_np {L : Word → Prop} (h : MachineNP L) : NP L := by
  obtain ⟨M,p,e⟩ := h
  exact ⟨Name,inferInstance,_,tableFO M p,fun w => (e w).trans (table_iff M p w)⟩

end Ticket.Complexity.TM
