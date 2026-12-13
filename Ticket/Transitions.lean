import Ticket.Machine
import Ticket.Minimum

/-! Product of the normal proof rules with a finite bottom-up monitor.
Only the result type is marked. Contexts and variable order are unchanged. -/
namespace Ticket.Monitor

variable {d : Nat} {M : Monitor d} {q p t : Goal} {i j u : Fin d}
  {n m : Nat} {ps xs : List Goal}

def up (M : Monitor d) (q p : Goal) (j : Fin d) : Fin d :=
  match p.k, q.ty with
  | true, _ => M.neu q.ty j
  | false, .arr a b => M.lam a b j
  | _, _ => M.neu q.ty j

def stamp (M : Monitor d) (q : Goal) : List Goal → List (Fin d × List Goal)
  | [] => [(M.var q.ty,[])]
  | [p] => (List.finRange d).map fun j => (M.up q p j,[mark p j])
  | [p,t] => (List.finRange d).flatMap fun j => (List.finRange d).map fun u =>
      (M.app t.ty q.ty j u,[mark p j,mark t u])
  | _ => []

def moves (M : Monitor d) (v : Goal) : List (List Goal) :=
  match v.ty with
  | .arr a (.atom n) =>
    let q := Goal.mk v.k v.ctx a
    ((rules q).flatMap (M.stamp q)).filterMap fun (i,ps) =>
      if i.val = n then some ps else none
  | _ => []

theorem moves_iff : xs ∈ M.moves (mark q i) ↔ ∃ ps ∈ rules q, (i,xs) ∈ M.stamp q ps := by
  obtain ⟨k,z,a⟩ := q
  simp only [moves,mark,code,List.mem_filterMap,Prod.exists,List.mem_flatMap]
  constructor
  · rintro ⟨j,ys,⟨ps,h,e⟩,t⟩
    split at t
    · rename_i v
      have f := Fin.ext v
      subst j
      cases t
      exact ⟨_,h,e⟩
    · cases t
  · rintro ⟨ps,h,e⟩
    exact ⟨i,xs,⟨_,h,e⟩,by simp⟩

theorem stamp_one (p : Goal) (i : Fin d) :
    (M.up q p i,[mark p i]) ∈ M.stamp q [p] :=
  List.mem_map.mpr ⟨i,by simp,rfl⟩

theorem stamp_two (p t : Goal) (i j : Fin d) :
    (M.app t.ty q.ty i j,[mark p i,mark t j]) ∈ M.stamp q [p,t] :=
  List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨j,by simp,rfl⟩⟩

theorem stamp_cases (h : (i,xs) ∈ M.stamp q ps) :
    (ps = [] ∧ i = M.var q.ty ∧ xs = []) ∨
    (∃ p j, ps = [p] ∧ i = M.up q p j ∧ xs = [mark p j]) ∨
    (∃ p t j u, ps = [p,t] ∧ i = M.app t.ty q.ty j u ∧ xs = [mark p j,mark t u]) := by
  match ps with
  | [] =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    exact .inl ⟨rfl,rfl,rfl⟩
  | [p] =>
    obtain ⟨j,_,e⟩ := List.mem_map.mp h
    cases e
    exact .inr (.inl ⟨p,j,rfl,rfl,rfl⟩)
  | [p,t] =>
    obtain ⟨j,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨u,_,e⟩ := List.mem_map.mp h
    cases e
    exact .inr (.inr ⟨p,t,j,u,rfl,rfl,rfl⟩)
  | _ :: _ :: _ :: _ => cases h

theorem checked {c : Cert} (ok : c.check M.moves = true) (r : c.root = mark q i) :
    M.Deriv q.k q.ctx q.ty i c.nodes := by
  induction c generalizing q i with
  | zero v =>
    change v = _ at r
    subst v
    obtain ⟨ps,h,e⟩ := moves_iff.mp ((Cert.check_zero _ _).mp ok)
    rcases stamp_cases e with ⟨rfl,rfl,_⟩|⟨_,_,_,_,w⟩|⟨_,_,_,_,_,_,w⟩
    · obtain ⟨a,rfl⟩ := rule_zero h
      exact .var
    · cases w
    · cases w
  | one v c ih =>
    change v = _ at r
    subst v
    obtain ⟨m,u⟩ := (Cert.check_one _ _ _).mp ok
    obtain ⟨ps,h,e⟩ := moves_iff.mp m
    rcases stamp_cases e with ⟨_,_,w⟩|⟨p,j,rfl,rfl,w⟩|⟨_,_,_,_,_,_,w⟩
    · cases w
    · have s := ih u (List.cons.inj w).1
      rcases rule_one h with ⟨_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩
      · exact .neu s
      · exact .lam s
    · simp at w
  | two v c b ih jh =>
    change v = _ at r
    subst v
    obtain ⟨m,u,t⟩ := (Cert.check_two _ _ _ _).mp ok
    obtain ⟨ps,h,e⟩ := moves_iff.mp m
    rcases stamp_cases e with ⟨_,_,w⟩|⟨_,_,_,_,w⟩|⟨p,y,j,k,rfl,rfl,w⟩
    · cases w
    · simp at w
    · have a := ih u (List.cons.inj w).1
      have g := jh t (List.cons.inj (List.cons.inj w).2).1
      obtain ⟨_,_,_,_,_,rfl,rfl,rfl,d⟩ := rule_two h
      exact .app a g d

end Ticket.Monitor
