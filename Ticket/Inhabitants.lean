import Ticket.Table

/-! Variable occurrences carry de Bruijn levels. At depth d the next binder
gets level d. Closed terms therefore identify alpha-renamings. The erasure
forgets inferred types and mode changes but keeps each occurrence. -/
namespace Ticket.Boundary

inductive Term where
  | var (i : Nat)
  | app (t u : Term)
  | lam (t : Term)
  deriving DecidableEq, Repr

def Term.size : Term → Nat
  | .var _ => 1
  | .app t u => t.size + u.size + 1
  | .lam t => t.size + 1

abbrev Scope := List (Nat × Ty)

def types (s : Scope) := s.map Prod.snd

/-- Every position goes left, right, or to both with identical level and type. -/
inductive Split : Scope → Scope → Scope → Prop where
  | nil : Split [] [] []
  | left {x l r z} : Split l r z → Split (x::l) r (x::z)
  | right {x l r z} : Split l r z → Split l (x::r) (x::z)
  | both {x l r z} : Split l r z → Split (x::l) (x::r) (x::z)

inductive Ordered : Scope → Scope → Scope → Prop where
  | nil : Ordered [] [] []
  | right {x l r z} : Split l r z → Ordered l (x::r) (x::z)
  | both {x l r z} : Split l r z → Ordered (x::l) (x::r) (x::z)

variable {l r z : Scope} {q s w : Ctx}

theorem Split.project (e : Split l r z) : Merge (types l) (types r) (types z) := by
  induction e with
  | nil => exact .nil
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | both _ ih => exact .both ih

theorem Ordered.project (e : Ordered l r z) : RMerge (types l) (types r) (types z) := by
  cases e with
  | nil => exact .nil
  | right h => exact .right h.project
  | both h => exact .both h.project

theorem split_exists (e : Merge q s w) (h : types z = w) :
    ∃ l r, Split l r z ∧ types l = q ∧ types r = s := by
  induction e generalizing z with
  | nil =>
    cases z with
    | nil => exact ⟨_,_,.nil,rfl,rfl⟩
    | cons => contradiction
  | left _ ih | right _ ih | both _ ih =>
    cases z with
    | nil => contradiction
    | cons x z =>
      obtain ⟨rfl,hz⟩ := List.cons.inj h
      obtain ⟨l,r,i,rfl,rfl⟩ := ih hz
      first
      | exact ⟨_,_,.left i,rfl,rfl⟩
      | exact ⟨_,_,.right i,rfl,rfl⟩
      | exact ⟨_,_,.both i,rfl,rfl⟩

theorem ordered_exists (e : RMerge q s w) (h : types z = w) :
    ∃ l r, Ordered l r z ∧ types l = q ∧ types r = s := by
  cases e with
  | nil =>
    cases z with
    | nil => exact ⟨_,_,.nil,rfl,rfl⟩
    | cons => contradiction
  | right e | both e =>
    cases z with
    | nil => contradiction
    | cons x z =>
      obtain ⟨rfl,hz⟩ := List.cons.inj h
      obtain ⟨l,r,i,rfl,rfl⟩ := split_exists e hz
      first
      | exact ⟨_,_,.right i,rfl,rfl⟩
      | exact ⟨_,_,.both i,rfl,rfl⟩

inductive Has : Nat → Term → Bool → Scope → Ty → Prop where
  | var {d i a} : Has d (.var i) true [(i,a)] a
  | app {d t u l r z a b} : Has d t true l (a ⟶ b) → Has d u false r a →
      Ordered l r z → Has d (.app t u) true z b
  | neu {d t z a} : Has d t true z a → Has d t false z a
  | lam {d t z a b} : Has (d+1) t false ((d,a)::z) b → Has d (.lam t) false z (a ⟶ b)

def Inhabitant (a : Ty) (t : Term) := Has 0 t false [] a

variable {d n : Nat} {k : Bool} {a : Ty} {t : Term}

theorem Has.normal (p : Has d t k z a) :
    ∃ n, NF k (types z) a n ∧ t.size ≤ n ∧ n + (if k then 1 else 0) ≤ 2*t.size := by
  induction p with
  | var => exact ⟨_,.var,Nat.le_refl _,Nat.le_refl _⟩
  | app _ _ e ih jh =>
    obtain ⟨_,u,i,j⟩ := ih
    obtain ⟨_,v,k,l⟩ := jh
    simp only [Term.size,ite_true,Bool.false_eq_true,ite_false] at *
    exact ⟨_,.app u v e.project,by omega,by omega⟩
  | neu _ ih =>
    obtain ⟨_,u,i,j⟩ := ih
    exact ⟨_,.neu u,by omega,by simpa using j⟩
  | lam _ ih =>
    obtain ⟨_,u,i,j⟩ := ih
    simp only [Term.size,Bool.false_eq_true,ite_false] at *
    exact ⟨_,.lam u,by omega,by omega⟩

theorem assign (p : NF k w a n) (h : types z = w) (d : Nat) :
    ∃ t, Has d t k z a ∧ n + (if k then 1 else 0) ≤ 2*t.size := by
  induction p generalizing d z with
  | var =>
    cases z with
    | nil => contradiction
    | cons x z =>
      obtain ⟨rfl,j⟩ := List.cons.inj h
      cases z with
      | nil => exact ⟨_,.var,Nat.le_refl _⟩
      | cons => contradiction
  | app _ _ e ih jh =>
    obtain ⟨_,_,i,j,k⟩ := ordered_exists e h
    obtain ⟨_,f,g⟩ := ih j d
    obtain ⟨_,p,q⟩ := jh k d
    refine ⟨_,.app f p i,?_⟩
    simp only [Term.size,ite_true,Bool.false_eq_true,ite_false] at *
    omega
  | neu _ ih =>
    obtain ⟨_,g,i⟩ := ih h d
    exact ⟨_,.neu g,by simpa using i⟩
  | @lam _ x _ _ _ ih =>
    obtain ⟨_,g,i⟩ := ih (z := (d,x)::z) (congrArg (List.cons x) h) (d+1)
    exact ⟨_,.lam g,by simp [Term.size] at *; omega⟩

theorem inhabitant_iff (a : Ty) : (∃ t, Inhabitant a t) ↔ Prov a := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨_,p,_⟩ := Has.normal h
    exact p.sound
  · intro h
    obtain ⟨_,p⟩ := h.normal
    obtain ⟨t,g,_⟩ := assign p (z := []) rfl 0
    exact ⟨t,g⟩

theorem Ordered.subsets (e : Ordered l r z) : l ⊆ z ∧ r ⊆ z := by
  have h : Split l r z := by
    cases e with
    | nil => exact .nil
    | right j => exact .right j
    | both j => exact .both j
  clear e
  induction h with
  | nil => exact ⟨List.Subset.refl _,List.Subset.refl _⟩
  | left _ ih => exact ⟨List.cons_subset_cons _ ih.1,List.subset_cons_of_subset _ ih.2⟩
  | right _ ih => exact ⟨List.subset_cons_of_subset _ ih.1,List.cons_subset_cons _ ih.2⟩
  | both _ ih => exact ⟨List.cons_subset_cons _ ih.1,List.cons_subset_cons _ ih.2⟩

def terms : Nat → Nat → List Term
  | 0, _ => []
  | n+1, d =>
    (List.range d).map Term.var ++
    (terms n (d+1)).map Term.lam ++
    (terms n d).flatMap (fun u => (terms n d).map (Term.app u))

theorem Has.mem (p : Has d t k z a) (h : ∀ x ∈ z, x.1 < d) (b : t.size ≤ n) :
    t ∈ terms n d := by
  induction p generalizing n with
  | var =>
    cases n with
    | zero => simp [Term.size] at b
    | succ n =>
      apply List.mem_append.mpr ∘ Or.inl ∘ List.mem_append.mpr ∘ Or.inl
      exact List.mem_map.mpr ⟨_,List.mem_range.mpr (h _ List.mem_cons_self),rfl⟩
  | neu _ ih => exact ih h b
  | lam _ ih =>
    rw [Term.size] at b
    cases n with
    | zero => omega
    | succ n =>
      rw [terms]
      refine List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map.mpr
        ⟨_,ih ?_ (Nat.le_of_succ_le_succ b),rfl⟩))))
      intro x i
      rcases List.mem_cons.mp i with rfl|j
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (h _ j)
  | app _ _ e ih jh =>
    rw [Term.size] at b
    cases n with
    | zero => omega
    | succ n =>
      rw [terms]
      exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
        ⟨_,ih (fun _ i => h _ (e.subsets.1 i)) (by omega),
          List.mem_map.mpr ⟨_,jh (fun _ i => h _ (e.subsets.2 i)) (by omega),rfl⟩⟩))

theorem finite_inhabitants (a : Ty) : Listed (Inhabitant a) ↔ Bounded a := by
  constructor
  · rintro ⟨ts,h⟩
    obtain ⟨m,i⟩ := list_bound ts Term.size
    refine ⟨2*m,?_⟩
    intro n p
    obtain ⟨t,g,l⟩ := assign p (z := []) rfl 0
    have j := i t (h t g)
    omega
  · rintro ⟨m,h⟩
    refine ⟨terms m 0,?_⟩
    intro t g
    obtain ⟨n,p,i,_⟩ := Has.normal g
    exact Has.mem g (by simp) (Nat.le_trans i (h n p))

theorem projection_finite {α : Type} (o : Ty → α) (a : Ty) :
    Listed (Inhabitant a) ↔ Listed (Language o a) :=
  (finite_inhabitants a).trans (listed_iff o a).symm

theorem classify_inhabitants (a : Ty) (low : a.order ≤ 2) :
    ((answers a).1 = true ↔ ∃ t, Inhabitant a t) ∧
    ((answers a).2 = true ↔ ¬ Listed (Inhabitant a)) := by
  rw [inhabitant_iff,projection_finite id]
  exact answers_iff id low

end Ticket.Boundary
