import Ticket.Positions

/-! Height-indexed certificates for the atomic body of an order-two type.
A claim gives a newest position and a list of positions that MUST occur.
It need not list the other positions that occur. -/
namespace Ticket.Certificate
open Boundary

abbrev Pos := Nat × Ty

def number : Ctx → Scope
  | [] => []
  | x :: xs => (xs.length,x) :: number xs

def outer (a : Ty) := number (binders a)

theorem number_types (z : Ctx) : types (number z) = z := by
  induction z with
  | nil => rfl
  | cons x z ih => exact congrArg (List.cons x) ih

theorem number_reach (z : Ctx) : Reach z.length (number z) := by
  induction z with
  | nil => exact .root
  | cons _ _ ih => exact .lam ih

theorem number_length (z : Ctx) : (number z).length = z.length := by
  rw [← List.length_map (f := Prod.snd),show (number z).map Prod.snd = z from number_types z]

theorem descending (a : Ty) : Descending (outer a) := (number_reach _).valid.1

theorem desc_nodup {z : Scope} (h : Descending z) : z.Nodup := by
  apply List.Pairwise.imp _ h
  intro x y i e
  subst y
  exact Nat.lt_irrefl _ i

def limit (a : Ty) := 2 * heightLimit a + 3 * (binders a).length

structure Claim where
  k : Bool
  ty : Ty
  top : Pos
  ht : Nat
  need : Scope
  deriving DecidableEq, Repr

abbrev Book := List Claim

def Base (e : Scope) (q : Claim) : Prop :=
  q.k = true ∧ q.ty = q.top.2 ∧ q.ht = 1 ∧ q.top ∈ e ∧ q.need ⊆ [q.top]

def Up (q l : Claim) : Prop :=
  q.k = false ∧ l.k = true ∧ q.ty = l.ty ∧ q.top = l.top ∧
  q.ht = l.ht + 1 ∧ q.need ⊆ l.need

def Join (q l r : Claim) : Prop :=
  q.k = true ∧ l.k = true ∧ r.k = false ∧ l.ty = (r.ty ⟶ q.ty) ∧
  l.top.1 ≤ r.top.1 ∧ q.top = r.top ∧ q.ht = max l.ht r.ht + 1 ∧
  q.need ⊆ l.need ++ r.need

def Step (e : Scope) (db : Book) (q : Claim) : Prop :=
  Base e q ∨ (∃ l ∈ db, Up q l) ∨ ∃ l ∈ db, ∃ r ∈ db, Join q l r

def GoalRow (a : Ty) (lo : Nat) (q : Claim) : Prop :=
  q.k = false ∧ q.ty = result a ∧ outer a ⊆ q.need ∧
  lo < q.ht + (binders a).length ∧ q.ht + (binders a).length ≤ limit a

def Accepts (a : Ty) (lo : Nat) (db : Book) : Prop :=
  (∀ q ∈ db, Step (outer a) db q) ∧ ∃ q ∈ db, GoalRow a lo q

instance (e : Scope) (q : Claim) : Decidable (Base e q) := by unfold Base; infer_instance
instance (q l : Claim) : Decidable (Up q l) := by unfold Up; infer_instance
instance (q l r : Claim) : Decidable (Join q l r) := by unfold Join; infer_instance
instance (e : Scope) (db : Book) (q : Claim) : Decidable (Step e db q) := by
  unfold Step; infer_instance
instance (a : Ty) (lo : Nat) (q : Claim) : Decidable (GoalRow a lo q) := by
  unfold GoalRow; infer_instance
instance (a : Ty) (lo : Nat) (db : Book) : Decidable (Accepts a lo db) := by
  unfold Accepts; infer_instance

/-- Local verification, without any recursive search. -/
def check (a : Ty) (lo : Nat) (db : Book) := decide (Accepts a lo db)

variable {e : Scope} {db db' : Book} {q : Claim} {a : Ty} {lo : Nat}

theorem Step.grow (h : Step e db q) (i : db ⊆ db') : Step e db' q := by
  rcases h with h|⟨l,j,t⟩|⟨l,j,r,k,t⟩
  · exact .inl h
  · exact .inr (.inl ⟨l,i j,t⟩)
  · exact .inr (.inr ⟨l,i j,r,i k,t⟩)

def Real (e : Scope) (q : Claim) : Prop :=
  ∃ (s : Scope) (t : Shape Ty), (q.top :: s).Sublist e ∧ q.need ⊆ q.top :: s ∧
    Builds id t q.k (types (q.top::s)) q.ty ∧ t.height = q.ht

theorem step_real (d : Descending e) (h : Step e db q)
    (ih : ∀ l ∈ db, l.ht < q.ht → Real e l) : Real e q := by
  rcases h with ⟨k,y,j,i,g⟩|⟨l,a,k,v,y,x,j,g⟩|⟨l,a,r,b,k,v,w,y,z,x,j,g⟩
  · unfold Real
    rw [k,y,j]
    exact ⟨[],_,List.singleton_sublist.mpr i,g,.var,rfl⟩
  · obtain ⟨s,t,i,m,p,h⟩ := ih l a (by omega)
    rw [v] at p
    unfold Real
    rw [k,x,y,j,← h]
    exact ⟨s,_,i,List.Subset.trans g m,.neu p,rfl⟩
  · obtain ⟨s,t,i,m,p,h⟩ := ih l a (by omega)
    obtain ⟨u,f,o,n,b',h'⟩ := ih r b (by omega)
    rw [v,y] at p
    rw [w] at b'
    obtain ⟨_,sub,joint⟩ := (newest_iff d i o).mp z
    obtain ⟨u',eq⟩ := List.head?_eq_some_iff.mp joint.newest
    subst_vars
    unfold Real
    rw [k,x,j,← h,← h']
    refine ⟨u',_,sub,?_,.app p b' joint.project,rfl⟩
    intro u i
    apply (joint.members u).mpr
    exact (List.mem_append.mp (g i)).imp (fun h => m h) (fun h => n h)

theorem real (d : Descending e) (h : ∀ r ∈ db, Step e db r) (i : q ∈ db) :
    Real e q := by
  induction q using (measure Claim.ht).wf.induction with
  | h q ih => exact step_real d (h _ i) (fun _ j lt => ih _ lt j)

theorem check_sound (h : check a lo db = true) : Boundary.Body id a lo := by
  obtain ⟨c,q,j,k,b,g,s,l⟩ := of_decide_eq_true h
  obtain ⟨z,t,sub,u,p,ht⟩ := real (descending a) c j
  have i := (desc_nodup (descending a)).length_le_of_subset (List.Subset.trans g u)
  have eq := sub.eq_of_length (Nat.le_antisymm sub.length_le i)
  rw [eq,outer,number_types,k,b] at p
  exact ⟨t,p,ht.symm ▸ s,ht.symm ▸ l⟩

end Ticket.Certificate
