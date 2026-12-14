import Ticket.Dickson

/-! Finite one-hole contexts in the layer grammar. An edge points from
a distinguished child to its parent. All other children have finite
witnesses, even if the edge goes through a selected continuation. -/
namespace Ticket.Pump

variable {s xs ys zs : Ctx} {a b c : Ty} {i k : Bool} {n m h : Nat} {p q : Point}

theorem Layer.output (d : Layer s h a k b xs n) : Output s a k b xs n := ⟨_,d⟩

theorem Batch.output (d : Batch (Layer s h a true) xs i ys n) :
    Batch (Output s a true) xs i ys n := d.map fun _ _ _ p => p.output

theorem Batch.fuel (d : Batch (Output s a true) xs i ys n) :
    ∃ h, Batch (Layer s h a true) xs i ys n := by
  induction d with
  | nil => exact ⟨0,.nil⟩
  | skip _ ih => obtain ⟨_,u⟩ := ih; exact ⟨_,.skip u⟩
  | hit p _ ih =>
    obtain ⟨h,u⟩ := p
    obtain ⟨j,v⟩ := ih
    exact ⟨max h j,.hit (u.more (Nat.le_max_left ..))
      (v.map fun _ _ _ t => t.more (Nat.le_max_right ..))⟩

theorem Expand.output (d : Expand s (Output s) a k b xs n) : Output s a k b xs n := by
  cases d with
  | var => exact ⟨1,Expand.var⟩
  | neu p => obtain ⟨h,u⟩ := p; exact ⟨h+1,Expand.neu u⟩
  | right j p => obtain ⟨h,u⟩ := p; exact ⟨h+1,Expand.right j u⟩
  | both e p q =>
    obtain ⟨h,u⟩ := p
    obtain ⟨j,v⟩ := q
    exact ⟨max h j + 1,Expand.both e (u.more (Nat.le_max_left ..))
      (v.more (Nat.le_max_right ..))⟩
  | lam p q =>
    obtain ⟨h,u⟩ := p
    obtain ⟨j,v⟩ := q.fuel
    exact ⟨max h j + 1,Expand.lam (u.more (Nat.le_max_left ..))
      (v.map fun _ _ _ t => t.more (Nat.le_max_right ..))⟩

theorem Batch.info {U : Ty → Ctx → Nat → Prop} (d : Batch U xs i ys m)
    (sub : xs ⊆ s) (ih : ∀ ⦃b zs n⦄, b ∈ s → U b zs n → zs ⊆ s ∧ zs.length ≤ n) :
    ys ⊆ s ∧ ys.length ≤ xs.length + m := by
  induction d with
  | nil => exact ⟨sub,.refl⟩
  | skip _ j =>
    obtain ⟨l,r⟩ := List.cons_subset.mp sub
    obtain ⟨v,w⟩ := j r
    exact ⟨List.cons_subset.mpr ⟨l,v⟩,by simp only [List.length_cons]; omega⟩
  | hit g _ j =>
    obtain ⟨l,r⟩ := List.cons_subset.mp sub
    obtain ⟨v,w⟩ := j r
    obtain ⟨e,f⟩ := ih l g
    exact ⟨List.append_subset.mpr ⟨e,v⟩,by rw [List.length_append,List.length_cons]; omega⟩

theorem Layer.info (d : Layer s h a k b xs n) (cl : Closed s) (mem : b ∈ s) :
    xs ⊆ s ∧ xs.length ≤ n := by
  induction h generalizing a k b xs n with
  | zero => contradiction
  | succ h ih =>
    rw [Layer] at d
    cases d with
    | var => simp
    | neu p =>
      obtain ⟨i,l⟩ := ih p mem
      exact ⟨i,Nat.le_succ_of_le l⟩
    | right e p =>
      obtain ⟨i,l⟩ := ih p (cl e).1
      exact ⟨List.cons_subset.mpr ⟨e,i⟩,Nat.succ_le_succ l⟩
    | both e p q =>
      obtain ⟨i,l⟩ := ih p e
      obtain ⟨j,r⟩ := ih q (cl e).1
      exact ⟨List.append_subset.mpr ⟨i,j⟩,by rw [List.length_append]; omega⟩
    | lam p q =>
      obtain ⟨i,l⟩ := ih p (cl mem).2
      obtain ⟨j,r⟩ := q.info i (fun _ _ _ e d => ih d e)
      exact ⟨j,by omega⟩

def Gives (s : Ctx) (q : Point) (n : Nat) :=
  ∃ xs, Covers q.holes xs ∧ Output s q.top q.mode q.target xs n

/-- A strict lift, applicable at every larger multiplicity of the same
support. The intermediate lists need not be in any canonical order. -/
def Lift (s : Ctx) (p q : Point) :=
  ∀ n, Gives s p n → ∃ m, n < m ∧ Gives s q m

/-- A batch with exactly one distinguished selection, of type b and
with list of outputs zs. No witness for that selection is assumed. -/
inductive Slot (s : Ctx) (a b : Ty) (zs : Ctx) : Ctx → Ctx → Prop where
  | here {xs i ys m : _} : Batch (Output s a true) xs i ys m →
      Slot s a b zs (b::xs) (zs ++ ys)
  | skip {c xs ys : _} : Slot s a b zs xs ys → Slot s a b zs (c::xs) (c::ys)
  | hit {c xs us ys j : _} : Output s a true c us j → Slot s a b zs xs ys →
      Slot s a b zs (c::xs) (us ++ ys)

theorem Slot.replace (d : Slot s a b zs xs ys) (g : Gives s ⟨a,true,b,zs⟩ n) :
    ∃ vs l, Batch (Output s a true) xs true vs l ∧ Covers ys vs ∧ n ≤ l := by
  obtain ⟨_,c,r⟩ := g
  induction d with
  | here u => exact ⟨_,_,.hit r u,c.append (.refl _),Nat.le_add_right ..⟩
  | skip _ ih =>
    obtain ⟨_,_,d,f,l⟩ := ih
    exact ⟨_,_,.skip d,f.cons _,l⟩
  | hit u _ ih =>
    obtain ⟨_,_,d,f,l⟩ := ih
    exact ⟨_,_,.hit u d,(Covers.refl _).append f,Nat.le_trans l (Nat.le_add_left ..)⟩

inductive Edge (s : Ctx) : Point → Point → Prop where
  | neu {a b xs : _} : Edge s ⟨a,true,b,xs⟩ ⟨a,false,b,xs⟩
  | right {a b c xs : _} : (c ⟶ b) ∈ s →
      Edge s ⟨a,false,c,xs⟩ ⟨a,true,b,(c ⟶ b)::xs⟩
  | leftBoth {a b c xs ys m : _} : (c ⟶ b) ∈ s → Output s a false c ys m →
      Edge s ⟨a,true,c ⟶ b,xs⟩ ⟨a,true,b,xs ++ ys⟩
  | rightBoth {a b c xs ys n : _} : (c ⟶ b) ∈ s → Output s a true (c ⟶ b) xs n →
      Edge s ⟨a,false,c,ys⟩ ⟨a,true,b,xs ++ ys⟩
  | base {a b c xs ys m : _} : Batch (Output s a true) xs true ys m →
      Edge s ⟨c,false,b,xs⟩ ⟨a,false,c ⟶ b,ys⟩
  | slot {a b c t xs ys zs n : _} : Output s c false b xs n → Slot s a t zs xs ys →
      Edge s ⟨a,true,t,zs⟩ ⟨a,false,c ⟶ b,ys⟩

theorem Edge.lift (d : Edge s p q) : Lift s p q := by
  intro n g
  cases d with
  | neu =>
    obtain ⟨_,c,r⟩ := g
    exact ⟨_,Nat.lt_succ_self _,_,c,(Expand.neu r).output⟩
  | right e =>
    obtain ⟨_,c,r⟩ := g
    exact ⟨_,Nat.lt_succ_self _,_,c.cons _,(Expand.right e r).output⟩
  | @leftBoth _ _ _ _ _ l e r =>
    obtain ⟨_,c,f⟩ := g
    exact ⟨n+l+1,by omega,_,c.append (.refl _),(Expand.both e f r).output⟩
  | @rightBoth _ _ _ _ _ j e r =>
    obtain ⟨_,c,f⟩ := g
    exact ⟨j+n+1,by omega,_,(Covers.refl _).append c,(Expand.both e r f).output⟩
  | base r =>
    obtain ⟨_,u,f⟩ := g
    obtain ⟨_,m,t,e,_⟩ := r.grow u
    exact ⟨n+m+1,by omega,_,e,(Expand.lam f t).output⟩
  | @slot _ _ _ _ _ _ _ j r f =>
    obtain ⟨_,m,t,e,le⟩ := f.replace g
    exact ⟨j+m+1,by omega,_,e,(Expand.lam r t).output⟩

/-- A nonempty finite sequence of layer contexts. -/
inductive Path (s : Ctx) : Point → Point → Prop where
  | one {p q : _} : Edge s p q → Path s p q
  | next {p q r : _} : Path s p q → Edge s q r → Path s p r

theorem Path.lift (d : Path s p q) : Lift s p q := by
  induction d with
  | one e => exact e.lift
  | next _ e ih =>
    intro n g
    obtain ⟨_,i,f⟩ := ih n g
    obtain ⟨_,j,d⟩ := e.lift _ f
    exact ⟨_,Nat.lt_trans i j,d⟩

end Ticket.Pump
