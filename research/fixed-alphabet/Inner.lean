import Ticket

/-! The order-three restriction on application types in the layer grammar.
This uses the public normal judgement, layer constructors and actual edges.
The counting and complexity arguments in the notes are separate. -/
namespace Ticket.Inner
open Boundary Pump

def letters (r : Ty) := ((binders r).flatMap binders).flatMap binders
def functions (r : Ty) := (binders r).flatMap Ty.spine
def vars (r : Ty) := binders r ++ letters r

variable {r a b c t : Ty} {z xs : Ctx} {k : Bool} {n h : Nat} {p q : Point}

theorem drop (i : a ∈ binders b) : a.order + 1 ≤ b.order := by
  induction b with
  | atom => cases i
  | arr x y _ ih =>
    simp only [binders,List.mem_append,List.mem_singleton] at i
    rw [Ty.order]
    rcases i with j|rfl
    · exact Nat.le_trans (ih j) (Nat.le_max_right ..)
    · exact Nat.le_max_left ..

theorem atomic (o : r.order ≤ 3) (i : a ∈ letters r) : a.order = 0 := by
  obtain ⟨_,j,h⟩ := List.mem_flatMap.mp i
  obtain ⟨_,l,g⟩ := List.mem_flatMap.mp j
  have := drop h
  have := drop g
  have := drop l
  omega

theorem argument (i : (a ⟶ b) ∈ functions r) : binders a ⊆ letters r := by
  obtain ⟨x,j,h⟩ := List.mem_flatMap.mp i
  intro t u
  exact List.mem_flatMap.mpr ⟨a,List.mem_flatMap.mpr ⟨x,j,Blocks.spine_binder h⟩,u⟩

theorem head (o : r.order ≤ 3) (s : z ⊆ vars r) (d : NF true z (a ⟶ b) n) :
    (a ⟶ b) ∈ functions r := by
  obtain ⟨x,i,j⟩ := d.head rfl
  rcases List.mem_append.mp (s i) with g|g
  · exact List.mem_flatMap.mpr ⟨x,g,j⟩
  · have f := atomic o g
    have w := spine_order j
    rw [Ty.order] at w
    omega

/- The neutral requests of a filling carry no normal goal condition.
   These inductions adapt Pump.Fill.expose and Pump.expose to a smaller alphabet. -/
theorem fillers (u : Fill xs (a::z) n) (le : n ≤ h) (ok : (a::z) ⊆ vars r)
    (smaller : ∀ ⦃w b m⦄, m ≤ h → (a::w) ⊆ vars r → NF true (a::w) b m →
      Exposed (functions r) h a true b w m) :
    ∃ ys j t, Batch (Layer (functions r) h a true) xs true ys j ∧ Fill ys z t ∧ n = j+t := by
  generalize eq : a::z = v at u
  induction u generalizing z with
  | nil => contradiction
  | @cons b xs l older u n m p q d ih =>
    subst u
    have lsub := List.Subset.trans d.subL.subset ok
    have rsub := List.Subset.trans d.subR.subset ok
    cases d with
    | left e =>
      obtain ⟨_,_,_,g,f,rfl⟩ := smaller (by omega) lsub p
      have skip {ys : Ctx} : Batch (Layer (functions r) h a true) ys false ys 0 := by
        induction ys with
        | nil => exact .nil
        | cons _ _ j => exact .skip j
      exact ⟨_,_,_,.hit g skip,f.join q e,by omega⟩
    | right e =>
      obtain ⟨_,_,_,g,f,rfl⟩ := ih (by omega) rsub rfl
      exact ⟨_,_,_,.skip g,.cons p f e,by omega⟩
    | both e =>
      obtain ⟨_,_,_,g,f,rfl⟩ := smaller (by omega) lsub p
      obtain ⟨_,_,_,j,t,rfl⟩ := ih (by omega) rsub rfl
      exact ⟨_,_,_,.hit g j,f.join t e,by omega⟩

theorem restrict (o : r.order ≤ 3) (le : n ≤ h) (ok : (a::z) ⊆ vars r)
    (phase : k = true ∨ binders b ⊆ vars r) (d : NF k (a::z) b n) :
    Exposed (functions r) h a k b z n := by
  induction h generalizing k a b z n with
  | zero => cases d <;> omega
  | succ h ih =>
    unfold Exposed
    rw [Layer]
    cases d with
    | var => exact ⟨_,_,_,.var,.nil,rfl⟩
    | neu p =>
      obtain ⟨_,_,_,g,f,rfl⟩ := ih (by omega) ok (.inl rfl) p
      exact ⟨_,_,_,.neu g,f,by omega⟩
    | app p q e =>
      have lsub := List.Subset.trans e.merge.subL.subset ok
      have rsub := List.Subset.trans e.merge.subR.subset ok
      have arrow := head o lsub p
      have arg := List.Subset.trans (argument arrow) (List.subset_append_right (binders r) _)
      cases e with
      | right d =>
        obtain ⟨_,_,_,g,f,rfl⟩ := ih (by omega) rsub (.inr arg) q
        exact ⟨_,_,_,.right arrow g,.cons p f d,by omega⟩
      | both d =>
        obtain ⟨_,_,_,g,f,rfl⟩ := ih (by omega) lsub (.inl rfl) p
        obtain ⟨_,_,_,i,j,rfl⟩ := ih (by omega) rsub (.inr arg) q
        exact ⟨_,_,_,.both arrow g i,f.join j d,by omega⟩
    | lam p =>
      rcases phase with bad|w
      · contradiction
      rw [binders,List.append_subset] at w
      obtain ⟨_,_,_,g,f,rfl⟩ := ih (by omega)
        (List.cons_subset.mpr ⟨w.2 (.head _),ok⟩) (.inr w.1) p
      obtain ⟨_,_,_,i,j,rfl⟩ := fillers f (by omega) ok
        (fun _ _ _ l s t => ih l s (.inl rfl) t)
      exact ⟨_,_,_,.lam g i,j,by omega⟩

theorem closed (o : r.order ≤ 3) :
    NF false [] r n ↔ ∃ a b j, r = (a ⟶ b) ∧ n = j+1 ∧ Output (functions r) a false b [] j := by
  constructor
  · intro d
    cases d with
    | neu q =>
      obtain ⟨_,i,_⟩ := q.head rfl
      cases i
    | @lam _ a b m p =>
      have s : binders (a ⟶ b) ⊆ vars (a ⟶ b) := List.subset_append_left _ _
      rw [binders,List.append_subset] at s
      obtain ⟨_,_,_,g,f,rfl⟩ := restrict o (Nat.le_refl _)
        (List.cons_subset.mpr ⟨s.2 (.head _),by simp⟩) (.inr s.1) p
      obtain ⟨rfl,rfl⟩ := f.closed
      exact ⟨_,_,_,rfl,rfl,_,g⟩
  · rintro ⟨_,_,_,rfl,rfl,_,p⟩
    exact .lam (p.fill .nil)

/-- Zero means that the newest type and all possible next binders are
in the inner alphabet. A neutral control cannot itself bind a variable. -/
def rank (r : Ty) (p : Point) : Nat :=
  if p.mode = true ∨ binders p.target ⊆ letters r then
    if p.top ∈ letters r then 0 else 1
  else (binders p.target).length + 1

theorem bound (r : Ty) (p : Point) : rank r p ≤ (binders p.target).length + 1 := by
  unfold rank
  split
  · split <;> omega
  · exact .refl

theorem zero (u : rank r p = 0) : p.top ∈ letters r := by
  apply Classical.byContradiction
  intro e
  unfold rank at u
  split at u
  · contradiction
  · omega

theorem base {ys : Ctx} :
    let i := rank r ⟨c,false,b,xs⟩
    let j := rank r ⟨a,false,c ⟶ b,ys⟩
    i = 0 ∨ i < j := by
  by_cases e : binders (c ⟶ b) ⊆ letters r
  · rw [binders,List.append_subset] at e
    have m := e.2 (List.mem_singleton_self c)
    exact .inl (by simp [rank,e.1,m])
  · refine .inr ?_
    have d := bound r ⟨c,false,b,xs⟩
    simp only [rank, Bool.false_eq_true, false_or, if_neg e]
    rw [binders,List.length_append,List.length_singleton]
    simpa only [rank, Bool.false_eq_true, false_or] using (Nat.lt_succ_of_le d)

/-- Edges point from a child to the parent. Exactly the base edges have
both modes normal. The rank strictly drops on descent through a base
with positive parent rank. -/
theorem edge (d : Edge (functions r) p q) :
    rank r p ≤ rank r q ∧
    (p.mode = false → q.mode = false → 0 < rank r q → rank r p < rank r q) := by
  cases d with
  | right f | rightBoth f _ => simp [rank,argument f]
  | leftBoth _ _ => simp [rank]
  | neu | slot _ _ =>
    simp [rank]
    split <;> split <;> simp_all
  | base _ =>
    constructor
    · exact Or.elim base (fun e => Nat.le_trans (Nat.le_of_eq e) (Nat.zero_le _)) Nat.le_of_lt
    · intro _ _ l
      exact Or.elim base (fun e => e.symm ▸ l) id

theorem path (d : Path (functions r) p q) : rank r p ≤ rank r q := by
  induction d with
  | one e => exact (edge e).1
  | next _ e ih => exact Nat.le_trans ih (edge e).1

/-- Only the controls have to match. A returning path can have different
stocks at both endpoints. -/
theorem cycle {ys zs : Ctx} (d : Edge (functions r) p q)
    (u : Path (functions r) {q with holes := ys} {p with holes := zs})
    (v : p.mode = false) (w : q.mode = false) : q.top ∈ letters r := by
  apply zero
  apply Classical.byContradiction
  intro h
  exact (Nat.not_lt_of_ge (path u)) ((edge d).2 v w (Nat.pos_of_ne_zero h))

end Ticket.Inner

open Ticket Ticket.Pump Ticket.Inner

example {r a : Ty} (o : r.order ≤ 3) (i : a ∈ letters r) : a.order = 0 := atomic o i
example {r a b : Ty} (i : (a ⟶ b) ∈ functions r) : Boundary.binders a ⊆ letters r :=
  argument i
example {r : Ty} {n : Nat} (o : r.order ≤ 3) :
    NF false [] r n ↔ ∃ a b j, r = (a ⟶ b) ∧ n = j+1 ∧ Output (functions r) a false b [] j :=
  Inner.closed o
example (r : Ty) (p : Point) : rank r p ≤ (Boundary.binders p.target).length + 1 := bound r p
example {r : Ty} {p q : Point} (d : Edge (functions r) p q) :
    rank r p ≤ rank r q ∧
    (p.mode = false → q.mode = false → 0 < rank r q → rank r p < rank r q) := edge d
example {r : Ty} {p : Point} (u : rank r p = 0) : p.top ∈ letters r := zero u
example {r : Ty} {p q : Point} (d : Path (functions r) p q) : rank r p ≤ rank r q := path d
example {r : Ty} {p q : Point} {ys zs : Ctx} (d : Edge (functions r) p q)
    (u : Path (functions r) {q with holes := ys} {p with holes := zs})
    (v : p.mode = false) (w : q.mode = false) : q.top ∈ letters r := cycle d u v w

-- One third-domain atom despite other atoms on the spines.
example : letters (((Ty.atom 1 ⟶ Ty.atom 2) ⟶ Ty.atom 3) ⟶ Ty.atom 4) = [.atom 1] := rfl
example : letters ((Ty.atom 1 ⟶ Ty.atom 2) ⟶ Ty.atom 3) = [] := rfl

#print axioms Ticket.Inner.atomic
#print axioms Ticket.Inner.argument
#print axioms Ticket.Inner.closed
#print axioms Ticket.Inner.bound
#print axioms Ticket.Inner.zero
#print axioms Ticket.Inner.edge
#print axioms Ticket.Inner.path
#print axioms Ticket.Inner.cycle
