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

/-! Follow-up claims, stated without using the implementation of search. -/
example (s w : Ctx) (ws : List Ctx) (i : w ⊆ s) (n : w.length ≤ s.eraseDups.length + 1) :
    Solution s w ws ↔ ∀ v ∈ ws, ¬ Squeeze w v := short_solution i n
example (ts w v : Ctx) (d : ts.Nodup) :
    Transfers ts w v ↔ Tests (ts.length + 1) w v := transfer_iff d
example (m : Nat) : ∃ ts : Ctx, ts.Nodup ∧ ts.length = m ∧ ∃ f, Tags ts f ∧ ¬ Weak m f :=
  Sharp.sharp m
example (s w : Ctx) (ws : List Ctx) (nd : s.Nodup) (hw : w ⊆ s) :
    Solution s w (domain ws) ↔ ∀ v ∈ ws, ¬ Tests (s.length+1) w v := solution_domain_iff nd hw
example (s : Ctx) (nd : s.Nodup) (a b : Ty) (ne : a ≠ b) (ab : [a,b] ⊆ s) :
    ∃ w v : Ctx, w ⊆ s ∧ w.length = s.length + 2 ∧ v ⊆ s ∧
      (∀ z ∈ domain [v], ¬ Squeeze w z) ∧ ¬ Solution s w (domain [v]) :=
  Sharp.short_limit nd ne ab
example (a : Ty) (c : Cert) (e : minimumProof a = some c) :
    NF false [] a c.nodes ∧ ∀ n, NF false [] a n → c.nodes ≤ n :=
  ⟨verifyCert_normal (minimumProof_correct e).1, (minimumProof_correct e).2⟩
example (a : Ty) : minimumProof a = none ↔ ¬ Prov a := minimumProof_none a
example (d : Nat) (M : Monitor d) (a : Ty) :
    M.decideConstrained a = true ↔
      ∃ c, verifyCert a c = true ∧ M.final (M.eval c) = true := M.certificate_iff a
example (d : Nat) (M : Monitor d) (a : Ty) (c : Cert) (e : M.synth a = some c) :
    M.verify a c = true ∧ ∀ n, M.Accepts a n → c.nodes ≤ n := Monitor.synth_correct e
example (b : Nat) (a : Ty) :
    (Monitor.atLeast b).decideConstrained a = true ↔
      ∃ c, verifyCert a c = true ∧ b ≤ Monitor.applications c := Monitor.atLeast_iff b a
example (p b : Nat) :
    ∃ c, (Monitor.atLeast b).synth ((Ty.atom p ⟶ .atom p) ⟶ Ty.atom p ⟶ .atom p) = some c ∧
      c.nodes = (if b = 0 then 3 else 3*b+4) := Monitor.iterator_minimum p b

#print axioms Ticket.squeezes_iff
#print axioms Ticket.exactChain
#print axioms Ticket.short_solution
#print axioms Ticket.reducedWeak
#print axioms Ticket.transfer_iff
#print axioms Ticket.Sharp.sharp_profiles
#print axioms Ticket.Sharp.sharp
#print axioms Ticket.solution_domain_iff
#print axioms Ticket.Sharp.short_limit
#print axioms Ticket.Cert.normal
#print axioms Ticket.verifyCert_sound
#print axioms Ticket.best
#print axioms Ticket.best_sound
#print axioms Ticket.best_bound
#print axioms Ticket.minimumProof
#print axioms Ticket.minimumProof_correct
#print axioms Ticket.minimumProof_none
#print axioms Ticket.Monitor.Deriv.forget
#print axioms Ticket.Monitor.Deriv.witness
#print axioms Ticket.Monitor.checked
#print axioms Ticket.Monitor.verify_sound
#print axioms Ticket.Monitor.synth_correct
#print axioms Ticket.Monitor.decision_iff
#print axioms Ticket.Monitor.unrestricted
#print axioms Ticket.Monitor.accepts_iff
#print axioms Ticket.Monitor.certificate_iff
#print axioms Ticket.Monitor.atLeast_iff
#print axioms Ticket.Monitor.iterator_minimum
