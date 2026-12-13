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

/-! Projected proof shapes, regular constraints and the low-order procedure. -/
open Ticket.Boundary

example {α : Type} (o : Ty → α) (a : Ty) :
    (∃ t, Language o a t) ↔ Prov a := language_iff o a
example (a : Ty) (h : a.order ≤ 2) : Regular (Language id a) := regular_low id h
example (a : Ty) (h : a.order ≤ 2) : Regular (Language (fun _ => ()) a) :=
  regular_low _ h
example (a : Ty) {d : Nat} (M : Machine Ty (Fin d)) :
    M.meets id a = true ↔ ∃ t, Language id a t ∧ M.final (M.run t) = true :=
  M.meets_iff id a
example (a : Ty) (h : a.order ≤ 2) :
    Listed (Language id a) ↔ ∀ t, Language id a t → t.height ≤ heightLimit a :=
  listed_height id h
example (a : Ty) (h : a.order ≤ 2) :
    ((answers a).1 = true ↔ Prov a) ∧
    ((answers a).2 = true ↔ ¬ Listed (Language (fun _ => ()) a)) :=
  answers_iff _ h

#print axioms Ticket.Boundary.language_iff
#print axioms Ticket.Boundary.recognizer_iff
#print axioms Ticket.Boundary.regular_low
#print axioms Ticket.Boundary.numbered_iff
#print axioms Ticket.Boundary.Machine.meets_iff
#print axioms Ticket.Boundary.Machine.inclusion_iff
#print axioms Ticket.Boundary.Machine.minimum
#print axioms Ticket.Boundary.pool_length
#print axioms Ticket.Boundary.state_bound
#print axioms Ticket.Boundary.extreme_height
#print axioms Ticket.Boundary.extreme_nodes
#print axioms Ticket.Boundary.bounded_height
#print axioms Ticket.Boundary.listed_iff
#print axioms Ticket.Boundary.listed_height
#print axioms Ticket.Boundary.finite_semidecision
#print axioms Ticket.Boundary.window_sound
#print axioms Ticket.Boundary.window_complete
#print axioms Ticket.Boundary.shorten
#print axioms Ticket.Boundary.inhabitedLow_iff
#print axioms Ticket.Boundary.infiniteLow_iff
#print axioms Ticket.Boundary.rows_spec
#print axioms Ticket.Boundary.answers_iff
#print axioms Ticket.Boundary.classify_spec
#print axioms Ticket.Boundary.volume_bound

/-! The order cutoffs and the distinction between terms and projections. -/
example : Counter.A.order = 3 := Counter.order_three
example : ¬ Regular (Language (fun _ => ()) Counter.A) := Counter.nonregular _
example : ¬ Regular (Language id Counter.A) := Counter.nonregular _
example {n m : Nat} (h : 1 ≤ n) (g : 2 ≤ m) :
    Language (fun _ => ()) Counter.A (Counter.family (fun _ => ()) n m) ↔ n ≤ m :=
  Counter.family_valid_iff _ h g
example (a : Ty) : (∃ t, Inhabitant a t) ↔ Prov a := inhabitant_iff a
example (a : Ty) (h : a.order ≤ 2) :
    ((answers a).1 = true ↔ ∃ t, Inhabitant a t) ∧
    ((answers a).2 = true ↔ ¬ Listed (Inhabitant a)) := classify_inhabitants a h
example (m : Nat) :
    ∃ u z x, (close u x).order ≤ 2 ∧ TypedSharp.Separates m u z x :=
  TypedSharp.all_sizes m
example {m : Nat} {u v : Ctx} {a : Ty} (h : 1 ≤ m) (d : TypedSharp.Separates m u v a) :
    2 ≤ (close u a).order := TypedSharp.least_order h d
example (m : Nat) (h : 2 ≤ m) :
    ∃ (ts : Ctx) (f : F) (n : Nat), ts.Nodup ∧ ts.length = m ∧ Tags ts f ∧
      Generated false (TypedSharp.w m) TypedSharp.c n f ∧
      Witness NF (close (TypedSharp.w m) TypedSharp.c).subs false (TypedSharp.w m) TypedSharp.c n f ∧
      (∀ u, Run f u → ¬ u.Sublist (TypedSharp.v m)) ∧
      (∀ us, Tags us f → m ≤ us.length) := (TypedSharp.typed_sharp h).2.2.2.2

#print axioms Ticket.Boundary.Counter.family_valid_iff
#print axioms Ticket.Boundary.Counter.states_needed
#print axioms Ticket.Boundary.Counter.nonregular
#print axioms Ticket.Boundary.order_boundary
#print axioms Ticket.Generated.normal
#print axioms Ticket.Generated.forClosure
#print axioms Ticket.TypedSharp.equal_profiles
#print axioms Ticket.TypedSharp.test_not_target
#print axioms Ticket.TypedSharp.typed_chain
#print axioms Ticket.TypedSharp.typed_sharp
#print axioms Ticket.TypedSharp.source_order
#print axioms Ticket.TypedSharp.all_sizes
#print axioms Ticket.TypedSharp.least_order
#print axioms Ticket.Boundary.open_outer
#print axioms Ticket.Boundary.body_iff
#print axioms Ticket.Boundary.inhabitant_iff
#print axioms Ticket.Boundary.finite_inhabitants
#print axioms Ticket.Boundary.projection_finite
#print axioms Ticket.Boundary.classify_inhabitants

example {x y : Nat × Ty} {l r z : Scope} (dz : Descending z)
    (i : (x::l).Sublist z) (j : (y::r).Sublist z) :
    x.1 ≤ y.1 ↔ ∃ u, u.Sublist z ∧ Ordered (x::l) (y::r) u := newest_iff dz i j

#print axioms Ticket.Boundary.Ordered.members
#print axioms Ticket.Boundary.Ordered.newest
#print axioms Ticket.Boundary.newest_iff
#print axioms Ticket.Boundary.Has.binderFree

example {m : Nat} (h : 1 ≤ m) :
    ∃ (u z : Ctx) (x : Ty) (f : F) (n : Nat) (ts : Ctx),
      (close u x).order = 2 ∧ Prov (close u x) ∧ Ext m u z ∧ Ext m z u ∧
      Generated false u x n f ∧ Witness NF (close u x).subs false u x n f ∧
      ts.Nodup ∧ ts.length = m ∧ (∀ b, b ∈ ts ↔ ∃ l r, Under b l r f) ∧
      (∀ v, Run f v → ¬ v.Sublist z) ∧ (∀ us : Ctx, us.length < m → Transfers us u z) :=
  TypedSharp.exact_two h

#print axioms Ticket.TypedSharp.exact_labels
#print axioms Ticket.TypedSharp.exact_two
#print axioms Ticket.Boundary.Ordered.sublists
#print axioms Ticket.Boundary.Reach.valid
#print axioms Ticket.Boundary.plug

/-! Polynomial certificates, clocked machines and both reductions. -/
section
open Ticket.Complexity

example (a : Ty) (l : a.order ≤ 2) :
    (Certificate.Certified a 0 ↔ Prov a) ∧
    (Certificate.Certified a (heightLimit a) ↔ ¬ Listed (Inhabitant a)) :=
  Certificate.certificates l

example (a : Ty) : Prov a ↔ ¬ Listed (Inhabitant (loop a)) := loop_iff a

example (s : CNF Nat) : Satisfies s ↔ Prov (target s) := target_iff s

example : Complete NP (fun a => a.order ≤ 2 ∧ Prov a) ∧
    Complete NP (fun a => a.order ≤ 2 ∧ ¬ Listed (Inhabitant a)) ∧
    Complete coNP (fun a => a.order ≤ 2 ∧ Listed (Inhabitant a)) := classification

example {L : TM.Word → Prop} (h : TM.MachineNP L) :
    Reduces L LowProv ∧ Reduces L LowInfinite ∧ Reduces (fun w => ¬ L w) LowFinite :=
  machine_hard h

example : ShortVerifier LowProv ∧ ShortVerifier LowInfinite ∧
    ShortVerifier (fun a => ¬ LowFinite a) := finite_verifiers

end

#print axioms Ticket.Certificate.check_sound
#print axioms Ticket.Certificate.check_complete
#print axioms Ticket.Certificate.keys_length
#print axioms Ticket.Certificate.certificates
#print axioms Ticket.Certificate.relational
#print axioms Ticket.Body.covers_iff
#print axioms Ticket.Boundary.loop_order
#print axioms Ticket.Boundary.loop_iff
#print axioms Ticket.Sat.construct
#print axioms Ticket.Sat.Interpret.extract
#print axioms Ticket.Complexity.Op.size
#print axioms Ticket.Complexity.polynomial
#print axioms Ticket.Complexity.P.bound
#print axioms Ticket.Complexity.Reduces.resources
#print axioms Ticket.Complexity.FO.compile
#print axioms Ticket.Complexity.Circuit.correct
#print axioms Ticket.Complexity.cnf_complete
#print axioms Ticket.Complexity.NP.short
#print axioms Ticket.Complexity.TM.table_iff
#print axioms Ticket.Complexity.TM.machine_np
#print axioms Ticket.Complexity.acceptsFO
#print axioms Ticket.Complexity.targetP
#print axioms Ticket.Complexity.target_low
#print axioms Ticket.Complexity.target_body
#print axioms Ticket.Complexity.target_iff
#print axioms Ticket.Complexity.transfer
#print axioms Ticket.Complexity.classification
#print axioms Ticket.Complexity.finite_verifiers
#print axioms Ticket.Complexity.machine_hard

/-! Finiteness with a finite set of permitted binder stacks. -/
example (a : Ty) (W : List Ctx) :
    Blocks.finiteSlice W a = true ↔
      Listed (fun t => Language id a t ∧ [] ∈ Blocks.stacks W t) :=
  Blocks.finiteSlice_iff W a

example {a : Ty} {W : List Ctx} (h : Blocks.included W a = true) :
    Blocks.finiteSlice W a = true ↔ Listed (Inhabitant a) :=
  Blocks.included_finite h

example {a p : Ty} (h : ∀ x ∈ p::binders a, ∀ y ∈ binders x, ∀ r ∈ binders y, r = p) :
    Blocks.single a p = true ↔ Listed (Inhabitant a) := Blocks.single_iff h

example (W : List Ctx) :
    Blocks.Alternating.A.order = 3 ∧ ¬ Listed (Inhabitant Blocks.Alternating.A) ∧
    Blocks.finiteSlice W Blocks.Alternating.A = true ∧
    Blocks.classify W Blocks.Alternating.A = none := Blocks.Alternating.obstruction W

#print axioms Ticket.NF.squeeze
#print axioms Ticket.Boundary.Builds.squeeze
#print axioms Ticket.Blocks.fixed
#print axioms Ticket.Blocks.pair
#print axioms Ticket.Blocks.ends
#print axioms Ticket.Blocks.cap_mono
#print axioms Ticket.Blocks.exceeds_iff
#print axioms Ticket.Blocks.included_iff
#print axioms Ticket.Blocks.chain
#print axioms Ticket.Blocks.max_bound
#print axioms Ticket.Blocks.bounded_slice
#print axioms Ticket.Blocks.finiteSlice_iff
#print axioms Ticket.Blocks.restricted_infinite
#print axioms Ticket.Blocks.included_finite
#print axioms Ticket.Blocks.classify_spec
#print axioms Ticket.Blocks.uniform_included
#print axioms Ticket.Blocks.single_iff
#print axioms Ticket.Blocks.nonregular_decided
#print axioms Ticket.Blocks.Alternating.infinite
#print axioms Ticket.Blocks.Alternating.height
#print axioms Ticket.Blocks.Alternating.finite_each
#print axioms Ticket.Blocks.Alternating.obstruction
