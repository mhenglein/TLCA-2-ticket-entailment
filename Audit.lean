import Ticket

/-! Public contract, with the connectives spelled out for comparison with TLCA 2. -/
open Ticket

example (a b c : Ty) :
    Prov ((a ⟶ b) ⟶ ((c ⟶ a) ⟶ (c ⟶ b))) := .b
example (a b c : Ty) :
    Prov ((a ⟶ b) ⟶ ((b ⟶ c) ⟶ (a ⟶ c))) := .bp
example (a : Ty) : Prov (a ⟶ a) := .i
example (a b : Ty) : Prov ((a ⟶ (a ⟶ b)) ⟶ (a ⟶ b)) := .w
example (a b : Ty) : Prov (a ⟶ b) → Prov a → Prov b := Prov.mp
example (s : Ctx) : WellFounded (Next s) := termination s
example (a : Ty) : Decidable (Prov a) := decision a
example (a : Ty) : decideTicket a = true ↔ Prov a := ticket_iff a
example (a : Ty) : decideTicket a = false ↔ ¬ Prov a := negative_iff a
example (a : Ty) : decideTicket a = true ↔ ∃ t : CL, Has t a := combinators_iff a

#print axioms Ticket.prov_iff_has
#print axioms Ticket.NF.sound
#print axioms Ticket.cut
#print axioms Ticket.Prov.normal
#print axioms Ticket.NF.witness
#print axioms Ticket.weak
#print axioms Ticket.AF.higman
#print axioms Ticket.afForest
#print axioms Ticket.feasible
#print axioms Ticket.termination
#print axioms Ticket.decideTicket
#print axioms Ticket.search_sound
#print axioms Ticket.search_complete
#print axioms Ticket.sound
#print axioms Ticket.complete
#print axioms Ticket.ticket_iff
#print axioms Ticket.negative_iff
#print axioms Ticket.combinators_iff
#print axioms Ticket.decision
#print axioms Ticket.Examples.noDiscard
#print axioms Ticket.Examples.provZ
#print axioms Ticket.Examples.acceptZ
