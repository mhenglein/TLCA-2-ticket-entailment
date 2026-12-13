import Ticket.Termination
import Ticket.Sound
import Ticket.Normalize

/-! An executable decision procedure. No bound on search depth is supplied
by the caller. The proof of well-foundedness is erased at runtime. -/
namespace Ticket

def search (s : Ctx) (h : History) (q : Goal) : Bool :=
  if _a : Allowed s h q then
    (rules q).any fun ps => ps.all fun p => search s (q :: h) p
  else false
termination_by (termination s).wrap h
decreasing_by
  change Next s (q :: h) h
  exact ⟨q,rfl,_a⟩

variable {s : Ctx} {q : Goal} {h : History} {n : Nat}

theorem search_iff : search s h q = true ↔
    Allowed s h q ∧ ∃ ps ∈ rules q, ∀ p ∈ ps, search s (q :: h) p = true := by
  rw [search]
  split <;> rename_i e <;> simp [e,List.any_eq_true,List.all_eq_true]

theorem search_sound (r : search s h q = true) : ∃ n, q.proof n := by
  induction h using (termination s).induction generalizing q with
  | h h ih =>
    obtain ⟨a,_,e,u⟩ := search_iff.mp r
    exact Goal.build e (fun p i => ih _ ⟨q,rfl,a⟩ (u p i))

/-- Every recorded ancestor requires strictly more nodes. -/
def Larger (h : History) (n : Nat) : Prop :=
  ∀ p ∈ h, ∀ i, p.proof i → n < i

theorem allowed_of_larger (cs : Closed s) (o : q.ok s) (p : q.proof n) (v : Larger h n) :
    Allowed s h q := by
  obtain ⟨f,w⟩ := NF.witness p cs o.1 o.2
  refine ⟨o.2,f,w.alphabet,w.read,?_⟩
  intro t i e
  obtain ⟨r,j,d,rfl⟩ := forbidden_iff.mp i
  obtain ⟨m,le,u⟩ := w.realize e
  have a : r.k = q.k := congrArg Prod.fst d
  have b : r.ty = q.ty := congrArg Prod.snd d
  exact Nat.not_lt_of_ge le (v r j m (by unfold Goal.proof; rw [a,b]; exact u))

theorem search_complete (cs : Closed s) (o : q.ok s) (u : q.proof n)
    (v : Larger h n) : search s h q = true := by
  induction h using (termination s).induction generalizing q n with
  | h h ih =>
    obtain ⟨m,p,minimal⟩ := AF.minimum q.proof id ⟨n,u⟩
    have a := allowed_of_larger cs o u v
    obtain ⟨ps,rule,sub⟩ := Goal.breakdown p cs o
    refine search_iff.mpr ⟨a,ps,rule,?_⟩
    intro t i
    obtain ⟨ok,k,lt,proof⟩ := sub t i
    refine ih _ ⟨q,rfl,a⟩ ok proof ?_
    intro r j l g
    rcases List.mem_cons.mp j with rfl|j
    · exact Nat.lt_of_lt_of_le lt (minimal l g)
    · exact Nat.lt_trans (Nat.lt_of_lt_of_le lt (minimal n u)) (v r j l g)

def decideTicket (a : Ty) : Bool :=
  search a.subs.eraseDups [] ⟨false,[],a⟩

theorem sound {a : Ty} (h : decideTicket a = true) : Prov a := by
  obtain ⟨n,p⟩ := search_sound (s := a.subs.eraseDups) (h := []) (q := ⟨false,[],a⟩) h
  exact NF.sound p

theorem complete {a : Ty} (p : Prov a) : decideTicket a = true := by
  obtain ⟨n,h⟩ := p.normal
  have cs : Closed a.subs.eraseDups := by
    intro x y h
    simpa only [List.mem_eraseDups] using a.closed (List.mem_eraseDups.mp h)
  exact search_complete (q := ⟨false,[],a⟩) (n := n) (h := []) cs
    ⟨by simp, List.mem_eraseDups.mpr a.self_mem⟩ h (by simp [Larger])

theorem ticket_iff (a : Ty) : decideTicket a = true ↔ Prov a := ⟨sound,complete⟩

theorem negative_iff (a : Ty) : decideTicket a = false ↔ ¬ Prov a := by
  rw [← ticket_iff]
  cases decideTicket a <;> simp

theorem combinators_iff (a : Ty) : decideTicket a = true ↔ ∃ t, Has t a :=
  (ticket_iff a).trans prov_iff_has

def decision (a : Ty) : Decidable (Prov a) :=
  if h : decideTicket a = true then isTrue (sound h) else isFalse (fun p => h (complete p))

end Ticket
