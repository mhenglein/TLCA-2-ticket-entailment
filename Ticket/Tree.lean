import Ticket.Minimal
import Ticket.Parts

/-! Almost fullness for forests over a fixed alphabet. The lifting to forests
uses the short-subsequence lemma in place of a width bound. -/
namespace Ticket
variable {α β : Type} {s w : Ctx} {x y f g : F}

theorem AF.equalOn (u : α → β) (xs : List β) (h : ∀ i, u i ∈ xs) :
    AF (fun i j => u i = u j) :=
  fun v => AF.repeat_of_mem (f := fun n => u (v n)) xs (fun _ => h _)

theorem AF.finitelyManyTests (xs : List β) (p : α → β → Prop) :
    AF (fun i j => ∀ b ∈ xs, p i b → p j b) := by
  classical
  induction xs with
  | nil => exact fun _ => ⟨0,1,by decide,by simp⟩
  | cons a xs ih =>
    have c := AF.equalOn (fun i => decide (p i a)) [true,false] (by
      intro i; cases decide (p i a) <;> simp)
    apply AF.mono _ (c.inter ih)
    rintro i j ⟨e,t⟩ b h
    rcases List.mem_cons.mp h with rfl|h
    · simpa using (show decide (p i b) = true → decide (p j b) = true from fun u => e ▸ u)
    · exact t b h

private theorem padSpan {u : α → F} {xs ys : List α} {l r v : Ctx}
    (e : AF.Emb (fun i j => Sim (u i) (u j)) xs ys)
    (p : Span Plain (xs.map u) r) (q : Span Run (ys.map u) v)
    (sv : v.Sublist w) (d : Merge l r w) :
    ∃ t, Span Run (ys.map u) t ∧ Merge l t w := by
  induction e generalizing l r v with
  | nil =>
    cases p
    rw [d.nilR]
    exact ⟨_,q,Merge.absorb sv⟩
  | skip _ ih =>
    cases q with
    | cons i j m =>
      obtain ⟨_,t,h⟩ := ih p j (m.subR.trans sv) d
      obtain ⟨_,a,b⟩ := h.assoc (Merge.absorb (m.subL.trans sv))
      exact ⟨_,.cons i t a.swap,b⟩
  | cons h _ ih =>
    cases p with
    | cons p t m =>
      cases q with
      | cons _ j n =>
        obtain ⟨_,a,b⟩ := m.swap.assoc d.swap
        obtain ⟨_,t',c⟩ := ih t j (n.subR.trans sv) b.swap
        obtain ⟨_,a',b'⟩ := a.swap.assoc c
        exact ⟨_,.cons (h p) t' a',b'⟩

private theorem mapParts (u : α → F) (l : List F)
    (h : ∀ t ∈ l, ∃ i, u i = t) : ∃ xs, List.map u xs = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons a l ih =>
    obtain ⟨i,rfl⟩ := h a (by simp)
    obtain ⟨xs,e⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    exact ⟨i::xs,by simp [e]⟩

private theorem runSpan {z : Ctx} (p : Run g z) : Span Run g.parts z := by
  induction g generalizing z with
  | emp => cases p; exact .nil
  | par x y ix iy => cases p with | par a b k => exact (ix a).join (iy b) k
  | leaf | node => exact .cons p .nil (Merge.empty _)

theorem afParts (u : α → F) (h : AF (fun i j => Sim (u i) (u j)))
    (v : β → F) (iv : ∀ b, F.In s (v b))
    (covers : ∀ b, ∀ t ∈ (v b).parts, ∃ i, u i = t) :
    AF (fun i j => Sim (v i) (v j)) := by
  classical
  let l := fun b => Classical.choose (mapParts u _ (covers b))
  have hl (b) : (l b).map u = (v b).parts := Classical.choose_spec (mapParts u _ (covers b))
  have test := AF.finitelyManyTests (sublists (words s (s.length+1)))
    (fun b p => ∃ w, Plain (v b) w ∧ profile s w = p)
  apply AF.mono _ ((h.higman.pull l).inter test)
  rintro i j ⟨e,d⟩ w p
  obtain ⟨z,q,m⟩ := spare_of_profiles (iv j) d p
  have pi := p.span
  have pj := runSpan q
  rw [← hl i] at pi
  rw [← hl j] at pj
  obtain ⟨t,r,n⟩ := padSpan e pi pj m (Merge.empty w).swap
  rw [hl j, n.swap.nilR] at r
  exact r.run

def F.root : F → Prop
  | .leaf _ | .node .. => True
  | _ => False

def F.label : F → Bool × Ty
  | .leaf a => (false,a)
  | .node a _ _ => (true,a)
  | _ => (false,.atom 0)

def F.depth : F → Nat
  | .leaf _ | .emp => 1
  | .node _ l r | .par l r => l.depth + r.depth + 1

theorem part_info (h : F.In s f) (i : x ∈ f.parts) :
    F.In s x ∧ x.root ∧ x.depth ≤ f.depth := by
  induction f with
  | emp => cases i
  | leaf | node =>
    simp only [F.parts,List.mem_singleton] at i
    subst x
    exact ⟨h,trivial,Nat.le_refl _⟩
  | par l r il ir =>
    rcases List.mem_append.mp i with j|j
    · obtain ⟨a,b,c⟩ := il h.1 j
      exact ⟨a,b,by simp only [F.depth]; omega⟩
    · obtain ⟨a,b,c⟩ := ir h.2 j
      exact ⟨a,b,by simp only [F.depth]; omega⟩

theorem part_under {a : Ty} {u v : F} (i : x ∈ f.parts) (e : Under a u v x) :
    Under a u v f := by
  induction f with
  | emp => cases i
  | leaf | node => simp only [F.parts,List.mem_singleton] at i; exact i ▸ e
  | par l r il ir =>
    rcases List.mem_append.mp i with j|j
    · exact .pl (il j)
    · exact .pr (ir j)

abbrev Tree (s : Ctx) := {f : F // F.In s f ∧ f.root}

/-- Allow the target root to be skipped on the right. Matching labels
at both roots recover ordinary simulation. Leaves only need a label test. -/
def Dive (x y : F) : Prop :=
  match x with
  | .node a _ _ => ∃ l r, Under a l r y ∧ Sim x (.node a l r)
  | _ => True

def Branch (b : Bool) : F → F
  | .node _ l r => if b then l else r
  | _ => .emp

def Child (x y : Tree s) : Prop := ∃ b, x.val ∈ (Branch b y.val).parts

theorem child_lt {x y : Tree s} (h : Child x y) : x.val.depth < y.val.depth := by
  obtain ⟨b,i⟩ := h
  obtain ⟨f,hf,_⟩ := y
  cases f with
  | emp | par | leaf => cases i
  | node a l r =>
    cases b
    · have q := (part_info hf.2.2 i).2.2
      change x.val.depth < l.depth + r.depth + 1
      change x.val.depth ≤ r.depth at q
      omega
    · have q := (part_info hf.2.1 i).2.2
      change x.val.depth < l.depth + r.depth + 1
      change x.val.depth ≤ l.depth at q
      omega

theorem dive_up {a x y : Tree s} (h : Dive a.val x.val) (d : Child x y) :
    Dive a.val y.val := by
  obtain ⟨b,i⟩ := d
  obtain ⟨f,_⟩ := a
  cases f with
  | emp | leaf | par => trivial
  | node t l r =>
    obtain ⟨u,v,e,q⟩ := h
    refine ⟨_,_,?_,q⟩
    have k := part_under i e
    obtain ⟨g,_⟩ := y
    cases g with
    | emp | leaf | par => cases k
    | node a x y => cases b; exact .nr k; exact .nl k

theorem matchRoots {x y : Tree s} (h : Dive x.val y.val) (e : x.val.label = y.val.label) :
    Sim x.val y.val := by
  obtain ⟨x,_,rx⟩ := x
  obtain ⟨y,_,ry⟩ := y
  cases x <;> cases y <;> simp [F.root,F.label] at rx ry e
  · cases e; exact Sim.refl _
  · obtain ⟨_,_,i,q⟩ := h
    subst_vars
    exact fun _ p => i.lift (q p)

theorem afLabels (u : α → Tree s) : AF (fun i j => (u i).val.label = (u j).val.label) := by
  apply AF.equalOn _ (s.map (false, ·) ++ s.map (true, ·))
  intro i
  obtain ⟨f,h,r⟩ := u i
  cases f with
  | emp | par => cases r
  | node a x y => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨a,h.1,rfl⟩))
  | leaf a => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,h,rfl⟩))

theorem afTrees (s : Ctx) : AF (fun x y : Tree s => Sim x.val y.val) := by
  classical
  suffices h : AF (fun x y : Tree s => Dive x.val y.val) from
    AF.mono (fun _ _ t => matchRoots t.1 t.2) (h.inter (afLabels id))
  apply Classical.byContradiction
  intro bad
  obtain ⟨f,h,small⟩ := AF.minimal (r := fun a b : Tree s => Dive a.val b.val) (Child (s := s)) (fun x => x.val.depth)
    (fun _ _ h => child_lt h) (fun _ _ _ h d => dive_up h d) bad
  let C := {x : Tree s // ∃ i, Child x (f i)}
  let u := fun i : C => i.val.val
  have hu : AF (fun i j => Sim (u i) (u j)) :=
    AF.mono (fun _ _ t => matchRoots t.1 t.2) (small.inter (afLabels (fun i : C => i.val)))
  have sub (b : Bool) (i : Nat) : F.In s (Branch b (f i).val) := by
    obtain ⟨t,p,_⟩ := f i
    cases t with
    | node => cases b; exact p.2.2; exact p.2.1
    | emp | leaf | par => trivial
  have sides (b : Bool) :
      AF (fun i j => Sim (Branch b (f i).val) (Branch b (f j).val)) := by
    refine afParts u hu _ (sub b) ?_
    intro i t it
    have p := part_info (sub b i) it
    exact ⟨⟨⟨t,p.1,p.2.1⟩,i,b,it⟩,rfl⟩
  have combine : ∀ x y : Tree s, x.val.label = y.val.label →
      Sim (Branch true x.val) (Branch true y.val) →
      Sim (Branch false x.val) (Branch false y.val) → Dive x.val y.val := by
    rintro ⟨x,_,rx⟩ ⟨y,_,ry⟩ e p q
    cases x with
    | emp | leaf | par => trivial
    | node a l r =>
      cases y <;> simp [F.root,F.label] at ry e
      subst_vars
      exact ⟨_,_,.here,Sim.node p q⟩
  obtain ⟨i,j,ij,e,p,q⟩ := ((afLabels f).inter ((sides true).inter (sides false))) id
  exact h i j ij (combine _ _ e p q)

theorem afForest (s : Ctx) : AF (fun x y : {f // F.In s f} => Sim x.val y.val) := by
  refine afParts (fun i : Tree s => i.val) (afTrees s) _ (fun i => i.property) ?_
  intro i t ht
  have h := part_info i.property ht
  exact ⟨⟨t,h.1,h.2.1⟩,rfl⟩

end Ticket
