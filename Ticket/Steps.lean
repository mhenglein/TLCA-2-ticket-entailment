import Ticket.Search

/-! Exact size bookkeeping for certificate extraction. Each permitted rule
contributes one node, including the change from neutral to normal mode. -/
namespace Ticket
variable {q p t : Goal} {n m : Nat} {s : Ctx}

theorem rule_zero (h : [] ∈ rules q) :
    ∃ a, q = ⟨true,[a],a⟩ := by
  obtain ⟨k,z,b⟩ := q
  cases k with
  | false => cases b <;> simp [rules] at h
  | true =>
    rcases rule_neutral.mp h with ⟨rfl,_⟩|⟨_,_,_,_,_,e⟩
    · exact ⟨_,rfl⟩
    · cases e

theorem rule_one (h : [p] ∈ rules q) :
    (∃ z a, q = ⟨false,z,a⟩ ∧ p = ⟨true,z,a⟩) ∨
    (∃ z a b, q = ⟨false,z,a ⟶ b⟩ ∧ p = ⟨false,a :: z,b⟩) := by
  obtain ⟨k,z,b⟩ := q
  cases k with
  | true =>
    rcases rule_neutral.mp h with ⟨_,e⟩|⟨_,_,_,_,_,e⟩ <;> cases e
  | false =>
    cases b with
    | atom => simp [rules] at h; exact .inl ⟨_,_,rfl,h⟩
    | arr =>
      simp [rules] at h
      rcases h with h|h
      · exact .inr ⟨_,_,_,rfl,h⟩
      · exact .inl ⟨_,_,rfl,h⟩

theorem rule_two (h : [p,t] ∈ rules q) :
    ∃ l r z a b, q = ⟨true,z,b⟩ ∧ p = ⟨true,l,a ⟶ b⟩ ∧
      t = ⟨false,r,a⟩ ∧ RMerge l r z := by
  obtain ⟨k,z,b⟩ := q
  cases k with
  | false => cases b <;> simp [rules] at h
  | true =>
    rcases rule_neutral.mp h with ⟨_,e⟩|⟨l,r,e,a,_,h⟩
    · cases e
    · cases h; exact ⟨_,_,_,_,_,rfl,rfl,rfl,e⟩

theorem rule_var (a : Ty) : [] ∈ rules ⟨true,[a],a⟩ :=
  rule_neutral.mpr (.inl ⟨rfl,rfl⟩)

theorem rule_neu (z : Ctx) (a : Ty) :
    [⟨true,z,a⟩] ∈ rules ⟨false,z,a⟩ := by cases a <;> simp [rules]

theorem rule_lam (z : Ctx) (a b : Ty) :
    [⟨false,a :: z,b⟩] ∈ rules ⟨false,z,a ⟶ b⟩ := by simp [rules]

theorem rule_app {a b l r z} (f : NF true l (a ⟶ b) n) (e : RMerge l r z) :
    [⟨true,l,a ⟶ b⟩,⟨false,r,a⟩] ∈ rules ⟨true,z,b⟩ :=
  rule_neutral.mpr (.inr ⟨_,_,e,_,f.domain,rfl⟩)

/-- One step of a proof with a given size. The predicate on the
premises includes the alphabet invariant needed for recursion. -/
inductive Step (r : Goal → List (List Goal)) (P : Goal → Nat → Prop) (q : Goal) : Nat → Prop where
  | zero : [] ∈ r q → Step r P q 1
  | one {p : Goal} {n : Nat} : [p] ∈ r q → P p n → Step r P q (n+1)
  | two {p t : Goal} {n m : Nat} : [p,t] ∈ r q → P p n → P t m → Step r P q (n+m+1)

theorem Goal.step (h : q.proof n) (cs : Closed s) (o : q.ok s) :
    Step rules (fun p m => p.ok s ∧ p.proof m) q n := by
  obtain ⟨k,z,t⟩ := q
  obtain ⟨hz,ht⟩ := o
  simp only [Goal.proof] at h
  cases h with
  | var => exact .zero (rule_var _)
  | neu p => exact .one (rule_neu _ _) ⟨⟨hz,ht⟩,p⟩
  | lam p =>
    obtain ⟨a,b⟩ := cs ht
    exact .one (rule_lam _ _ _) ⟨⟨List.cons_subset.mpr ⟨a,hz⟩,b⟩,p⟩
  | app p u e =>
    have l := List.Subset.trans e.merge.subL.subset hz
    have r := List.Subset.trans e.merge.subR.subset hz
    have f := p.target cs l rfl
    exact .two (rule_app p e) ⟨⟨l,f⟩,p⟩ ⟨⟨r,(cs f).1⟩,u⟩

end Ticket
