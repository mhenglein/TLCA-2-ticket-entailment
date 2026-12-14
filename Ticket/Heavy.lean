import Ticket.Edges

/-! Follow a child with maximum layer cost. A larger output at that child
lifts through the step, with strictly more nodes than the replacement.
Only a lambda can have more than two children. -/
namespace Ticket.Pump

variable {s xs ys zs : Ctx} {a b c : Ty} {i k : Bool} {n m h : Nat} {p q : Point}

theorem Batch.heavy (d : Batch (Layer s h a true) xs i ys m) (base : Nat) :
    ∃ t, base ≤ t ∧ t ≤ max base m ∧ m ≤ xs.length * t ∧
      (t = base ∨ ∃ b ∈ xs, ∃ zs, Layer s h a true b zs t ∧
        i = true ∧ Slot s a b zs xs ys) := by
  induction d with
  | nil => exact ⟨base,.refl,Nat.le_max_left ..,Nat.zero_le _,.inl rfl⟩
  | @skip b xs i ys m _ ih =>
    obtain ⟨t,u,v,w,g⟩ := ih
    refine ⟨t,u,v,by rw [List.length_cons,Nat.succ_mul]; omega,?_⟩
    rcases g with e | ⟨_,j,_,d,f⟩
    · exact .inl e
    exact .inr ⟨_,.tail _ j,_,d,f.1,.skip f.2⟩
  | @hit b xs i ys zs n m p d ih =>
    obtain ⟨t,u,v,w,g⟩ := ih
    refine ⟨max n t,by omega,by omega,?_,?_⟩
    · have := Nat.mul_le_mul_left xs.length (Nat.le_max_right n t)
      rw [List.length_cons,Nat.succ_mul]
      omega
    by_cases e : t ≤ n
    · rw [Nat.max_eq_left e]
      exact .inr ⟨b,List.mem_cons_self,_,p,rfl,.here d.output⟩
    rw [Nat.max_eq_right (by omega : n ≤ t)]
    rcases g with e | ⟨_,j,_,q,f⟩
    · exact .inl e
    exact .inr ⟨_,.tail _ j,_,q,rfl,.hit p.output f.2⟩

def At (s : Ctx) (h : Nat) (p : Point) (n : Nat) :=
  Layer s h p.top p.mode p.target p.holes n

theorem heavy (d : At s (h+1) q n) (cl : Closed s) (x : q.top ∈ s) (y : q.target ∈ s) :
    n = 1 ∨ ∃ p t, At s h p t ∧ p.top ∈ s ∧ p.target ∈ s ∧
      t < n ∧ n ≤ rise t ∧ Edge s p q := by
  obtain ⟨a,k,b,xs⟩ := q
  change a ∈ s at x
  change b ∈ s at y
  change Expand s (Layer s h) a k b xs n at d
  cases d with
  | var => exact .inl rfl
  | @neu _ _ _ j p =>
    refine .inr ⟨⟨_,_,_,_⟩,_,p,x,y,Nat.lt_succ_self _,?_,?_⟩
    · unfold rise; rw [Nat.mul_succ]; omega
    exact .neu
  | @right _ _ _ _ j e p =>
    refine .inr ⟨⟨_,_,_,_⟩,_,p,x,(cl e).1,Nat.lt_succ_self _,?_,?_⟩
    · unfold rise; rw [Nat.mul_succ]; omega
    exact .right e
  | @both _ _ _ _ _ j l e p r =>
    have bnd : j+l+1 ≤ rise (max j l) := by
      unfold rise; rw [Nat.mul_succ,Nat.succ_mul]; omega
    by_cases i : l ≤ j
    · rw [Nat.max_eq_left i] at bnd
      refine .inr ⟨⟨_,_,_,_⟩,_,p,x,e,by omega,bnd,?_⟩
      exact .leftBoth e r.output
    rw [Nat.max_eq_right (by omega : j ≤ l)] at bnd
    refine .inr ⟨⟨_,_,_,_⟩,_,r,x,(cl e).1,by omega,bnd,?_⟩
    exact .rightBoth e p.output
  | @lam _ b c us _ j l p r =>
    obtain ⟨i,z⟩ := cl y
    obtain ⟨sub,lim⟩ := p.info cl z
    obtain ⟨t,u,v,w,e⟩ := r.heavy j
    have bnd : j+l+1 ≤ rise t := by
      have := Nat.mul_le_mul_right t (Nat.le_trans lim u)
      unfold rise; rw [Nat.mul_succ,Nat.succ_mul]; omega
    rcases e with rfl | ⟨d,jd,_,q,f⟩
    · refine .inr ⟨⟨_,_,_,_⟩,_,p,i,z,by omega,bnd,?_⟩
      exact .base r.output
    · refine .inr ⟨⟨_,_,_,_⟩,_,q,x,sub jd,by omega,bnd,?_⟩
      exact .slot p.output f.2

end Ticket.Pump
