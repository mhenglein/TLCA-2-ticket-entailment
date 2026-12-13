import Ticket.Parts

namespace Ticket

structure Goal where
  k : Bool
  ctx : Ctx
  ty : Ty
  deriving Repr, DecidableEq

def Goal.proof (q : Goal) (n : Nat) : Prop := NF q.k q.ctx q.ty n
def Goal.ok (s : Ctx) (q : Goal) : Prop := q.ctx ⊆ s ∧ q.ty ∈ s

/-- The types obtainable from a variable by taking zero or more arguments. -/
def Ty.spine : Ty → List Ty
  | .atom i => [.atom i]
  | .arr a b => (a ⟶ b) :: b.spine

theorem Ty.mem_spine (a : Ty) : a ∈ a.spine := by cases a <;> simp [spine]

theorem Ty.next {a b t : Ty} (i : (a ⟶ b) ∈ t.spine) : b ∈ t.spine := by
  induction t with
  | atom => simp [spine] at i
  | arr u v _ iv =>
    rw [spine,List.mem_cons] at i ⊢
    rcases i with e|e
    · cases e; exact .inr b.mem_spine
    · exact .inr (iv e)

theorem NF.head {l a n k} (p : NF k l a n) (e : k = true) :
    ∃ x ∈ l, a ∈ Ty.spine x := by
  induction p with
  | var => exact ⟨_,List.mem_cons_self,Ty.mem_spine _⟩
  | app _ _ h i _ =>
    obtain ⟨x,m,t⟩ := i rfl
    exact ⟨x,h.merge.subL.subset m,Ty.next t⟩
  | neu | lam => contradiction

def domains (l : Ctx) (b : Ty) : Ctx :=
  (l.flatMap Ty.spine).filterMap fun
    | .arr a t => if t == b then some a else none
    | _ => none

theorem NF.domain {l a b n} (p : NF true l (a ⟶ b) n) : a ∈ domains l b := by
  obtain ⟨x,m,t⟩ := p.head rfl
  exact List.mem_filterMap.mpr ⟨_,List.mem_flatMap.mpr ⟨x,m,t⟩,by simp⟩

def rules : Goal → List (List Goal)
  | ⟨true,z,b⟩ =>
    (if z == [b] then [[]] else []) ++
    (rsplits z).flatMap fun (l,r) => (domains l b).map fun a =>
      [⟨true,l,a ⟶ b⟩, ⟨false,r,a⟩]
  | ⟨false,z,.arr a b⟩ => [[⟨false,a::z,b⟩],[⟨true,z,a ⟶ b⟩]]
  | ⟨false,z,.atom i⟩ => [[⟨true,z,.atom i⟩]]

theorem rule_neutral {z b ps} :
    ps ∈ rules ⟨true,z,b⟩ ↔ (z = [b] ∧ ps = []) ∨
      ∃ l r, RMerge l r z ∧ ∃ a ∈ domains l b,
        [Goal.mk true l (a ⟶ b),Goal.mk false r a] = ps := by
  simp only [rules,List.mem_append,List.mem_flatMap,Prod.exists,mem_rsplits,List.mem_map]
  split <;> rename_i h <;> simp_all

theorem Goal.build {q : Goal} {ps : List Goal} (h : ps ∈ rules q)
    (hp : ∀ p ∈ ps, ∃ n, Goal.proof p n) : ∃ n, q.proof n := by
  obtain ⟨k,z,t⟩ := q
  cases k with
  | true =>
    rcases rule_neutral.mp h with ⟨rfl,rfl⟩|⟨l,r,e,a,_,rfl⟩
    · exact ⟨_,NF.var⟩
    · obtain ⟨_,p⟩ := hp _ List.mem_cons_self
      obtain ⟨_,u⟩ := hp _ (List.mem_cons_of_mem _ List.mem_cons_self)
      exact ⟨_,NF.app p u e⟩
  | false =>
    cases t with
    | atom =>
      simp [rules] at h
      subst ps
      obtain ⟨_,p⟩ := hp _ List.mem_cons_self
      exact ⟨_,NF.neu p⟩
    | arr =>
      simp [rules] at h
      rcases h with rfl | rfl
      · obtain ⟨_,p⟩ := hp _ List.mem_cons_self
        exact ⟨_,NF.lam p⟩
      · obtain ⟨_,p⟩ := hp _ List.mem_cons_self
        exact ⟨_,NF.neu p⟩

theorem Goal.breakdown {s q n} (h : Goal.proof q n) (cs : Closed s) (o : Goal.ok s q) :
    ∃ ps ∈ rules q, ∀ p ∈ ps, Goal.ok s p ∧ ∃ m, m < n ∧ Goal.proof p m := by
  obtain ⟨k,z,t⟩ := q
  obtain ⟨hz,ht⟩ := o
  simp only [Goal.proof] at h
  cases h with
  | var => exact ⟨[],rule_neutral.mpr (.inl ⟨rfl,rfl⟩),by simp⟩
  | @app a b l r z i j p u e =>
    have hl := List.Subset.trans e.merge.subL.subset hz
    have hr := List.Subset.trans e.merge.subR.subset hz
    have f := p.target cs hl rfl
    refine ⟨_,rule_neutral.mpr (.inr ⟨_,_,e,_,p.domain,rfl⟩),?_⟩
    intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ⟨⟨hl,f⟩,i,by omega,p⟩
    · exact ⟨⟨hr,(cs f).1⟩,j,by omega,u⟩
  | @neu _ _ i p =>
    refine ⟨[⟨true,z,t⟩],by cases t <;> simp [rules],?_⟩
    intro q h
    rw [List.mem_singleton] at h
    subst q
    exact ⟨⟨hz,ht⟩,i,Nat.lt_succ_self _,p⟩
  | @lam z a b i p =>
    refine ⟨[⟨false,a::z,b⟩],by simp [rules],?_⟩
    intro q h
    rw [List.mem_singleton] at h
    subst q
    exact ⟨⟨List.cons_subset.mpr ⟨(cs ht).1,hz⟩,(cs ht).2⟩,i,Nat.lt_succ_self _,p⟩

end Ticket
