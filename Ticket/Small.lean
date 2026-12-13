import Ticket.Shapes

/-! For targets of order at most two, all exact contexts occur among
the subsequences of a single list. This keeps repeated positions. -/
namespace Ticket.Boundary

def binders : Ty → Ctx
  | .atom _ => []
  | .arr a b => binders b ++ [a]

variable {root a b : Ty} {l r z : Ctx} {k : Bool} {q : Goal}

theorem binder_low (h : root.order ≤ 2) (i : a ∈ binders root) : a.order ≤ 1 := by
  induction root with
  | atom => cases i
  | arr x y ih jh =>
    simp only [binders,List.mem_append,List.mem_singleton] at i
    rw [Ty.order] at h
    rcases i with i|rfl
    · exact jh (by omega) i
    · omega

theorem binder_sub (i : a ∈ binders root) : a ∈ root.subs := by
  induction root with
  | atom => cases i
  | arr x y _ jh =>
    simp only [binders,List.mem_append,List.mem_singleton] at i
    rw [Ty.subs,List.mem_cons,List.mem_append]
    rcases i with i|rfl
    · exact .inr (.inr (jh i))
    · exact .inr (.inl (Ty.self_mem _))

theorem spine_order (i : b ∈ a.spine) : b.order ≤ a.order := by
  induction a with
  | atom => simp [Ty.spine] at i; rw [i]; exact Nat.le_refl _
  | arr x y _ jh =>
    rw [Ty.spine,List.mem_cons] at i
    rcases i with rfl|i
    · exact .refl
    · exact Nat.le_trans (jh i) (Nat.le_max_right _ _)

def Small (root : Ty) (q : Goal) : Prop :=
  q.ty ∈ root.subs ∧ ((if q.k then [] else binders q.ty) ++ q.ctx).Sublist (binders root)

theorem small_root (root : Ty) : Small root (goalOf root) :=
  ⟨root.self_mem,by simp [goalOf]⟩

theorem Small.context (h : Small root q) : q.ctx.Sublist (binders root) :=
  (List.sublist_append_right _ _).trans h.2

theorem Small.neu (h : Small root ⟨false,z,a⟩) : Small root ⟨true,z,a⟩ :=
  ⟨h.1,h.context⟩

theorem Small.lam (h : Small root ⟨false,z,a ⟶ b⟩) : Small root ⟨false,a::z,b⟩ := by
  refine ⟨(root.closed h.1).2,?_⟩
  have d : (binders (a ⟶ b) ++ z).Sublist (binders root) := h.2
  simpa [binders,List.append_assoc] using d

theorem Small.app (h : Small root ⟨true,z,b⟩) (low : root.order ≤ 2)
    {n : Nat} (p : NF true l (a ⟶ b) n) (e : RMerge l r z) :
    Small root ⟨true,l,a ⟶ b⟩ ∧ Small root ⟨false,r,a⟩ := by
  have il := e.merge.subL.trans h.context
  have ir := e.merge.subR.trans h.context
  have s : l ⊆ root.subs := fun _ i => binder_sub (il.subset i)
  have f := p.target root.closed s rfl
  obtain ⟨x,i,j⟩ := p.head rfl
  have o := Nat.le_trans (spine_order j) (binder_low low (il.subset i))
  rw [Ty.order] at o
  have nil : binders a = [] := by
    cases a with
    | atom => rfl
    | arr => rw [Ty.order] at o; omega
  refine ⟨⟨f,il⟩,(root.closed f).1,?_⟩
  change (binders a ++ r).Sublist (binders root)
  rwa [nil,List.nil_append]

def pool (root : Ty) : List Goal :=
  (sublists (binders root)).flatMap fun z =>
    root.subs.flatMap fun a => [⟨true,z,a⟩,⟨false,z,a⟩]

theorem Small.mem (h : Small root q) : q ∈ pool root := by
  refine List.mem_flatMap.mpr ⟨_,mem_sublists.mpr h.context,
    List.mem_flatMap.mpr ⟨_,h.1,?_⟩⟩
  cases q with | mk k z a => cases k <;> simp

theorem sublists_length {α : Type} (xs : List α) :
    (sublists xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [sublists,ih,Nat.pow_succ,Nat.mul_two]

theorem flat_length {α β : Type} (xs : List α) (f : α → List β)
    (n : Nat) (h : ∀ x, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [h,ih,Nat.succ_mul,Nat.add_comm]

theorem pool_length (root : Ty) :
    (pool root).length = 2 ^ (binders root).length * (root.subs.length * 2) := by
  rw [pool,← sublists_length]
  exact flat_length _ _ _ fun _ => flat_length _ _ 2 fun _ => rfl

end Ticket.Boundary
