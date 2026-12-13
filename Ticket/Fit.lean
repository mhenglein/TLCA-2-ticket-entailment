import Ticket.Forest

/-! Finite information for unmatched roots. If every reduced subsequence of length
at most k survives in a new word, then a plain reading over at most k - 1
application labels can still be read flexibly on some subword. -/
namespace Ticket

instance : LawfulBEq Ty where
  rfl := by
    intro a
    induction a with
    | atom i => simp [BEq.beq, instBEqTy.beq]
    | arr a b ia ib => exact Bool.and_eq_true_iff.mpr ⟨ia,ib⟩
  eq_of_beq := by
    intro a
    induction a with
    | atom i =>
      intro b
      cases b with
      | atom j => intro h; exact congrArg Ty.atom (eq_of_beq (a := i) (b := j) h)
      | arr => intro h; contradiction
    | arr a b ia ib =>
      intro t
      cases t with
      | atom => intro h; contradiction
      | arr x y =>
        intro h
        have hh : ((a == x) && (b == y)) = true := h
        obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp hh
        rw [ia u,ib v]

def Ext (k : Nat) (w v : Ctx) : Prop :=
  ∀ ⦃t : Ctx⦄, t.length ≤ k → t.Sublist w → t.Sublist v

variable {k : Nat} {a b : Ty} {l r z s w v : Ctx} {x y f : F}

/-- Adjacent letters must differ in the *test*, even if its source
contains long constant runs. -/
def Reduced : Ctx → Prop
  | [] => True
  | a :: w => w.head? ≠ some a ∧ Reduced w

def Tests (k : Nat) (w v : Ctx) : Prop :=
  ∀ ⦃t : Ctx⦄, Reduced t → t.length ≤ k → t.Sublist w → t.Sublist v

theorem Tests.sub (h : Tests k w v) (i : z.Sublist w) : Tests k z v :=
  fun _ d m t => h d m (t.trans i)

/-- The first occurrence may be reused. A test starting with the same
letter already has its own first letter. Prefix only the other tests. -/
theorem Tests.first (h : Tests (k+1) (a :: w) v) :
    ∃ t, (a :: t).Sublist v ∧ Tests k (a :: w) (a :: t) := by
  have g : ∀ t : Ctx, Reduced t → t.length ≤ k → t.Sublist (a :: w) →
      ∃ u, (a :: u).Sublist v ∧ t.Sublist (a :: u) := by
    intro t d m i
    by_cases eq : t.head? = some a
    · cases t with
      | nil => cases eq
      | cons b t =>
        have e : b = a := Option.some.inj eq
        subst b
        exact ⟨t,h d (Nat.le_succ_of_le m) i,.refl _⟩
    · have r : t.Sublist w := by
        cases i with
        | cons _ i => exact i
        | cons_cons _ _ => exact (eq rfl).elim
      exact ⟨t,h ⟨eq,d⟩ (Nat.succ_le_succ m) (r.cons_cons _),(List.Sublist.refl _).cons _⟩
  clear h
  induction v with
  | nil => obtain ⟨_,i,_⟩ := g [] trivial (Nat.zero_le _) (List.nil_sublist _); cases i
  | cons b v ih =>
    by_cases e : a = b
    · subst b
      refine ⟨v,.refl _,?_⟩
      intro t d m i
      obtain ⟨_,p,q⟩ := g t d m i
      exact q.trans p
    · have g' : ∀ t : Ctx, Reduced t → t.length ≤ k → t.Sublist (a :: w) →
          ∃ u, (a :: u).Sublist v ∧ t.Sublist (a :: u) := by
        intro t d m i
        obtain ⟨u,p,q⟩ := g t d m i
        cases p with
        | cons _ p => exact ⟨u,p,q⟩
        | cons_cons => contradiction
      obtain ⟨u,hu,he⟩ := ih g'
      exact ⟨u,hu.cons _,he⟩

def Tags (s : Ctx) (f : F) : Prop := ∀ ⦃a x y⦄, Under a x y f → a ∈ s

theorem F.In.tags (h : F.In s f) : Tags s f := by
  intro a x y i
  induction i with
  | here => exact h.1
  | pl _ ih => exact ih h.1
  | pr _ ih => exact ih h.2
  | nl _ ih => exact ih h.2.1
  | nr _ ih => exact ih h.2.2

def Weak (k : Nat) (f : F) : Prop :=
  ∀ ⦃w v⦄, Plain f w → Ext k w v → ∃ u, Run f u ∧ u.Sublist v

def ReducedWeak (k : Nat) (f : F) : Prop :=
  ∀ ⦃w v⦄, Plain f w → Tests k w v → ∃ u, Run f u ∧ u.Sublist v

def Strong (k : Nat) (f : F) : Prop :=
  ∀ ⦃a w v⦄, Plain f (a :: w) → Tests k (a :: w) (a :: v) → ∃ u, Run f (a :: u) ∧ u.Sublist v

private theorem joinKeep {u : Ctx} (i : u.Sublist (a :: v))
    (j : r.Sublist v) :
    ∃ t, t.Sublist v ∧ RMerge u (a :: r) (a :: t) := by
  cases i with
  | cons _ i =>
    obtain ⟨_,h,g⟩ := Merge.union i j
    exact ⟨_,g,.right h⟩
  | cons_cons _ i =>
    obtain ⟨_,h,g⟩ := Merge.union i j
    exact ⟨_,g,.both h⟩

private theorem keepRight (wx : ReducedWeak k x) (sy : Strong k y)
    (p : Plain x l) (q : Plain y r) (e : RMerge l r (a :: w)) (h : Tests k (a :: w) (a :: v)) :
    ∃ l' r' t, Run x l' ∧ Run y r' ∧ t.Sublist v ∧ RMerge l' r' (a :: t) := by
  obtain ⟨u,pu,iu⟩ := wx p (h.sub e.merge.subL)
  cases e with
  | right d | both d =>
    obtain ⟨t,pt,it⟩ := sy q (h.sub (d.subR.cons_cons _))
    obtain ⟨j,hj,ej⟩ := joinKeep iu it
    exact ⟨_,_,_,pu,pt,hj,ej⟩

theorem strong_of_weak (all : ∀ g, Tags s g → ReducedWeak k g) (t : Tags s f) :
    Strong k f := by
  induction f with
  | emp => intro a w v p; cases p
  | leaf b =>
    intro a w v p _
    cases p
    exact ⟨_, .leaf, List.nil_sublist _⟩
  | par x y ix iy =>
    have tx : Tags s x := fun _ _ _ i => t (.pl i)
    have ty : Tags s y := fun _ _ _ i => t (.pr i)
    intro a w v p h
    cases p with
    | par u d e =>
      cases e with
      | left m =>
        obtain ⟨_,_,_,g,j,i,e⟩ := keepRight (all y ty) (ix tx) d u (.right m.swap) h
        exact ⟨_,.par j g e.merge.swap,i⟩
      | right m =>
        obtain ⟨_,_,_,g,j,i,e⟩ := keepRight (all x tx) (iy ty) u d (.right m) h
        exact ⟨_,.par g j e.merge,i⟩
      | both m =>
        obtain ⟨_,_,_,g,j,i,e⟩ := keepRight (all x tx) (iy ty) u d (.both m) h
        exact ⟨_,.par g j e.merge,i⟩
  | node b x y _ iy =>
    have tx : Tags s x := fun _ _ _ i => t (.nl i)
    have ty : Tags s y := fun _ _ _ i => t (.nr i)
    intro a w v p h
    cases p with
    | node u d e =>
      obtain ⟨_,_,_,g,j,i,e⟩ := keepRight (all x tx) (iy ty) u d e h
      exact ⟨_,.apply g j e,i⟩

private def Occurs (a : Ty) (f : F) := ∃ x y, Under a x y f

private theorem deepest (p : Plain f w) (o : Occurs a f) :
    ∃ x y u, Under a x y f ∧ Plain (.node a x y) u ∧ u.Sublist w ∧
      ¬ Occurs a x ∧ ¬ Occurs a y := by
  induction p with
  | emp | leaf => obtain ⟨_,_,i⟩ := o; cases i
  | par _ _ e ix iy =>
    obtain ⟨_,_,i⟩ := o
    cases i with
    | pl j =>
      obtain ⟨_,_,_,h,p,g,v⟩ := ix ⟨_,_,j⟩
      exact ⟨_,_,_,.pl h,p,g.trans e.subL,v⟩
    | pr j =>
      obtain ⟨_,_,_,h,p,g,v⟩ := iy ⟨_,_,j⟩
      exact ⟨_,_,_,.pr h,p,g.trans e.subR,v⟩
  | @node b x y l r z u v e ix iy =>
    by_cases hx : Occurs a x
    · obtain ⟨_,_,_,h,p,g,d⟩ := ix hx
      exact ⟨_,_,_,.nl h,p,g.trans e.merge.subL,d⟩
    by_cases hy : Occurs a y
    · obtain ⟨_,_,_,h,p,g,d⟩ := iy hy
      exact ⟨_,_,_,.nr h,p,g.trans e.merge.subR,d⟩
    obtain ⟨_,_,i⟩ := o
    cases i with
    | here => exact ⟨_,_,_,.here,.node u v e,.refl _,hx,hy⟩
    | nl j => exact (hx ⟨_,_,j⟩).elim
    | nr j => exact (hy ⟨_,_,j⟩).elim

private theorem shrinkTags (h : Tags s f) (d : ¬ Occurs a f) : Tags (s.erase a) f := by
  intro b x y i
  have ne : b ≠ a := by rintro rfl; exact d ⟨_,_,i⟩
  exact (List.mem_erase_of_ne ne).mpr (h i)

private theorem weakStep (h : ∀ t : Ctx, t.length < s.length → ∀ g, Tags t g →
    ReducedWeak (t.length+1) g) (tg : Tags s f) : ReducedWeak (s.length+1) f := by
  induction f with
  | emp => intro w v p _; cases p; exact ⟨_,.emp,List.nil_sublist _⟩
  | leaf b =>
    intro w v p h
    cases p
    exact ⟨_,.leaf,h (by simp [Reduced]) (by simp) (.refl _)⟩
  | par x y ix iy =>
    intro w v p h
    cases p with
    | par u d e =>
      obtain ⟨_,p',i⟩ := ix (fun _ _ _ j => tg (.pl j)) u (h.sub e.subL)
      obtain ⟨_,q',j⟩ := iy (fun _ _ _ j => tg (.pr j)) d (h.sub e.subR)
      obtain ⟨_,m,g⟩ := Merge.union i j
      exact ⟨_, .par p' q' m, g⟩
  | node b x y _ _ =>
    intro w v p hw
    obtain ⟨u,d,t,j,pt,i,nu,nd⟩ := deepest p (a := b) ⟨_,_,.here⟩
    have hb := tg (.here)
    have eq := List.length_erase_of_mem hb
    have pos : 0 < s.length := List.length_pos_of_mem hb
    have small := h (s.erase b) (by omega)
    have tu : Tags s u := fun _ _ _ e => tg (j.inside (.nl e))
    have td : Tags s d := fun _ _ _ e => tg (j.inside (.nr e))
    have wu := small _ (shrinkTags tu nu)
    have sd := strong_of_weak small (shrinkTags td nd)
    cases t with
    | nil => exact ⟨_, j.lift pt.run, List.nil_sublist _⟩
    | cons a t =>
      obtain ⟨v',iv,he⟩ := (hw.sub i).first
      rw [show s.length = (s.erase b).length + 1 by omega] at he
      cases pt with
      | node p q e =>
        obtain ⟨_,_,_,g,j',i',e'⟩ := keepRight wu sd p q e he
        exact ⟨_,j.lift (.apply g j' e'),(i'.cons_cons _).trans iv⟩

theorem reducedWeak (s : Ctx) (f : F) (tg : Tags s f) : ReducedWeak (s.length+1) f := by
  induction s using (measure (fun s : Ctx => s.length)).wf.induction generalizing f with
  | h s ih => exact weakStep (fun t h => ih t h) tg

theorem weak (s : Ctx) (f : F) (tg : Tags s f) : Weak (s.length+1) f :=
  fun _ _ p h => reducedWeak s f tg p (fun _ _ m i => h m i)

end Ticket
