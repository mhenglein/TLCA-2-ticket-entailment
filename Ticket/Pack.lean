import Ticket.Claims

/-! A marked occurrence is charged at most once at each depth.
Unmarked rows will be shared, including repetitions at different branches. -/
namespace Ticket.Certificate
open Boundary

variable {a b : Ty} {q l r : Claim} {db es : Book} {s z : Scope} {x : Pos}

def BoundedRow (a : Ty) (q : Claim) : Prop :=
  q.ty ∈ a.subs ∧ q.top ∈ outer a ∧ q.ht ≤ limit a ∧ q.need.Sublist (outer a)

def Supported (a : Ty) (db es : Book) : Prop :=
  ∀ q ∈ db, BoundedRow a q ∧ Step (outer a) db q ∧ (q.need = [] ∨ q ∈ es)

def Packed (a : Ty) (q : Claim) : Prop :=
  ∃ db es, q ∈ db ∧ Supported a db es ∧ es.length ≤ q.ht * q.need.length

theorem Supported.append {db' es' : Book} (p : Supported a db es)
    (t : Supported a db' es') : Supported a (db ++ db') (es ++ es') := by
  intro q i
  rcases List.mem_append.mp i with i|i
  · obtain ⟨u,v,g⟩ := p q i
    exact ⟨u,v.grow (List.subset_append_left _ _),
      g.imp_right (fun j => List.mem_append.mpr (.inl j))⟩
  · obtain ⟨u,v,g⟩ := t q i
    exact ⟨u,v.grow (List.subset_append_right _ _),
      g.imp_right (fun j => List.mem_append.mpr (.inr j))⟩

theorem insert (p : Supported a db es) (u : BoundedRow a q) (v : Step (outer a) db q)
    (lim : es.length + q.need.length ≤ q.ht * q.need.length) : Packed a q := by
  let ys := if q.need = [] then es else q::es
  have sub : es ⊆ ys := by unfold ys; split <;> simp
  have size : ys.length ≤ q.ht * q.need.length := by
    unfold ys
    split
    · omega
    · have pos : 0 < q.need.length := Nat.pos_of_ne_zero (fun eq => (show q.need ≠ [] by assumption) (List.eq_nil_of_length_eq_zero eq))
      rw [List.length_cons]
      omega
  refine ⟨q::db,ys,List.mem_cons_self,?_,size⟩
  intro r i
  rcases List.mem_cons.mp i with rfl|i
  · refine ⟨u,v.grow (List.subset_cons_of_subset _ (List.Subset.refl _)),?_⟩
    unfold ys
    split <;> simp_all
  · obtain ⟨w,f,g⟩ := p _ i
    exact ⟨w,f.grow (List.subset_cons_of_subset _ (List.Subset.refl _)),
      g.imp_right (fun i => sub i)⟩

theorem pack_base (u : BoundedRow a q) (v : Base (outer a) q) : Packed a q := by
  apply insert (db := []) (es := []) (by simp [Supported]) u (.inl v)
  simp [v.2.2.1]

theorem pack_up (u : BoundedRow a q) (v : Up q l) (h : l.need = q.need)
    (p : Packed a l) : Packed a q := by
  obtain ⟨db,es,i,c,k⟩ := p
  apply insert c u (.inr (.inl ⟨l,i,v⟩))
  rw [h] at k
  rw [v.2.2.2.2.1,Nat.succ_mul]
  omega

theorem pack_join (u : BoundedRow a q) (v : Join q l r)
    (len : l.need.length + r.need.length = q.need.length)
    (p : Packed a l) (t : Packed a r) : Packed a q := by
  obtain ⟨d,e,i,c,k⟩ := p
  obtain ⟨d',e',j,c',k'⟩ := t
  apply insert (c.append c') u (.inr (.inr ⟨l,List.mem_append.mpr (.inl i),
    r,List.mem_append.mpr (.inr j),v⟩))
  rw [List.length_append,v.2.2.2.2.2.2.1,Nat.succ_mul,← len,Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.le_trans k (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)))
    (Nat.le_trans k' (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)))) (Nat.le_refl _)

theorem distribute {u l r : Scope} (m : s.Sublist u) (e : Ordered l r u) :
    ∃ l' r' : Scope, l'.Sublist l ∧ r'.Sublist r ∧ s ⊆ l' ++ r' ∧
      l'.length + r'.length = s.length := by
  have aux : ∀ {u l r s : Scope}, Split l r u → s.Sublist u →
      ∃ l' r' : Scope, l'.Sublist l ∧ r'.Sublist r ∧ s ⊆ l' ++ r' ∧
        l'.length + r'.length = s.length := by
    intro u l r s t
    induction t generalizing s with
    | nil => intro i; cases i; exact ⟨[],[],.slnil,.slnil,List.Subset.refl _,rfl⟩
    | @left p _ _ _ f ih | @both p _ _ _ f ih | @right p _ _ _ f ih =>
      intro i
      cases i with
      | cons _ h =>
        obtain ⟨a,b,ha,hb,c,d⟩ := ih h
        refine ⟨a,b,?_,?_,c,d⟩ <;> first | assumption | exact .cons _ ha | exact .cons _ hb
      | cons_cons _ h =>
        obtain ⟨a,b,ha,hb,c,d⟩ := ih h
        first
        | exact ⟨p::a,b,ha.cons_cons _,hb,List.cons_subset_cons _ c,by simp only [List.length_cons]; omega⟩
        | exact ⟨p::a,b,ha.cons_cons _,hb.cons _,List.cons_subset_cons _ c,
            by simp only [List.length_cons]; omega⟩
        | refine ⟨a,p::b,ha,hb.cons_cons _,?_,by simp only [List.length_cons]; omega⟩
          intro x i
          rcases List.mem_cons.mp i with rfl|i
          · simp
          · exact List.mem_append.mpr ((List.mem_append.mp (c i)).imp_right (List.mem_cons_of_mem _))
  exact aux (by cases e with
    | nil => exact .nil
    | right t => exact .right t
    | both t => exact .both t) m

end Ticket.Certificate
