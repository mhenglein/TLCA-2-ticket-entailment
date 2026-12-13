import Ticket.Steps
import Ticket.Best

/-! The pruning test preserves the size of a smallest proof. We separate
the induction from the choice of rule set so that state restrictions can
use exactly the same minimizer. -/
namespace Ticket

def Higher (P : Goal → Nat → Prop) (h : History) (n : Nat) : Prop :=
  ∀ p ∈ h, ∀ i, P p i → n < i

theorem best_bound {r : Goal → List (List Goal)} {s : Ctx}
    (P : Goal → Nat → Prop) (G : Goal → Prop)
    (permit : ∀ {q n h}, G q → P q n → Higher P h n → Allowed s h q)
    (split : ∀ {q n}, G q → P q n → Step r (fun p m => G p ∧ P p m) q n)
    {q n h} (o : G q) (p : P q n) (large : Higher P h n) :
    ∃ c, best r s h q = some c ∧ c.nodes ≤ n := by
  induction h using (termination s).induction generalizing q n with
  | h h ih =>
    obtain ⟨m,t,lo⟩ := AF.minimum (P q) id ⟨n,p⟩
    have mn : m ≤ n := lo n p
    have ok := permit o p large
    have sub (u : Goal) (i : Nat) (g : G u ∧ P u i) (lt : i < m) :
        ∃ c, best r s (q :: h) u = some c ∧ c.nodes ≤ i := by
      refine ih _ ⟨q,rfl,ok⟩ g.1 g.2 ?_
      intro v j k d
      rcases List.mem_cons.mp j with rfl|j
      · exact Nat.lt_of_lt_of_le lt (lo _ d)
      · exact Nat.lt_trans (Nat.lt_of_lt_of_le lt mn) (large v j k d)
    cases split o t with
    | zero a =>
      obtain ⟨c,e,l⟩ := best_zero ok a
      exact ⟨c,e,Nat.le_trans l mn⟩
    | one a b =>
      obtain ⟨_,e,l⟩ := sub _ _ b (by omega)
      obtain ⟨c,f,d⟩ := best_one ok a e
      exact ⟨c,f,by omega⟩
    | two a b d =>
      obtain ⟨_,e,l⟩ := sub _ _ b (by omega)
      obtain ⟨_,f,k⟩ := sub _ _ d (by omega)
      obtain ⟨c,g,x⟩ := best_two ok a e f
      exact ⟨c,g,by omega⟩

theorem Cert.normal {c : Cert} (v : c.check rules = true) : c.root.proof c.nodes := by
  induction c with
  | zero q =>
    obtain ⟨_,rfl⟩ := rule_zero ((check_zero _ _).mp v)
    exact NF.var
  | one q u ih =>
    obtain ⟨e,h⟩ := (check_one _ _ _).mp v
    have f := ih h
    rcases rule_one e with ⟨_,_,rfl,r⟩|⟨_,_,_,rfl,r⟩ <;> rw [r] at f
    · exact NF.neu f
    · exact NF.lam f
  | two q u t ih jh =>
    obtain ⟨e,h,k⟩ := (check_two _ _ _ _).mp v
    obtain ⟨_,_,_,_,_,rfl,r,d,m⟩ := rule_two e
    have f := ih h
    have g := jh k
    rw [r] at f
    rw [d] at g
    exact NF.app f g m

def goalOf (a : Ty) : Goal := ⟨false,[],a⟩

def verifyCert (a : Ty) (c : Cert) : Bool :=
  decide (c.root = goalOf a) && c.check rules

/-- This test uses the local proof rules alone. No search history,
termination relation or optimization claim is part of the checker. -/
theorem verifyCert_normal {a : Ty} {c : Cert} (v : verifyCert a c = true) :
    NF false [] a c.nodes := by
  simp only [verifyCert, Bool.and_eq_true, decide_eq_true_eq] at v
  have p := Cert.normal v.2
  rw [v.1] at p
  exact p

theorem verifyCert_sound {a : Ty} {c : Cert} (v : verifyCert a c = true) : Prov a :=
  NF.sound (verifyCert_normal v)

def minimumProof (a : Ty) : Option Cert :=
  best rules a.subs.eraseDups [] (goalOf a)

theorem Ty.closed_unique (a : Ty) : Closed a.subs.eraseDups := by
  intro x y h
  simpa only [List.mem_eraseDups] using a.closed (List.mem_eraseDups.mp h)

theorem root_ok (a : Ty) : (goalOf a).ok a.subs.eraseDups :=
  ⟨by simp [goalOf],List.mem_eraseDups.mpr a.self_mem⟩

theorem minimumProof_bound {a : Ty} {n : Nat} (p : NF false [] a n) :
    ∃ c, minimumProof a = some c ∧ c.nodes ≤ n :=
  best_bound Goal.proof (Goal.ok a.subs.eraseDups)
    (fun o p h => allowed_of_larger a.closed_unique o p h)
    (fun o p => Goal.step p a.closed_unique o) (root_ok a) (n := n) (h := []) p
    (by simp [Higher])

theorem minimumProof_correct {a : Ty} {c : Cert} (e : minimumProof a = some c) :
    verifyCert a c = true ∧ ∀ n, NF false [] a n → c.nodes ≤ n := by
  have s := best_sound e
  refine ⟨by simp [verifyCert,s.1,s.2],?_⟩
  intro n p
  obtain ⟨_,d,l⟩ := minimumProof_bound p
  rw [e] at d
  cases d
  exact l

theorem minimumProof_none (a : Ty) : minimumProof a = none ↔ ¬ Prov a := by
  constructor
  · intro e p
    obtain ⟨_,u⟩ := p.normal
    obtain ⟨_,d,_⟩ := minimumProof_bound u
    rw [e] at d
    cases d
  · intro h
    cases e : minimumProof a with
    | none => rfl
    | some c => exact (h (verifyCert_sound (minimumProof_correct e).1)).elim

end Ticket
