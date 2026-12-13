import Ticket.Parts

/-! Finite-state recognition of the two forest languages. The extra query
'below a' asks whether an application tagged a can supply the given word. -/
namespace Ticket
inductive Query where
  | plain
  | flex
  | below (a : Ty)
  deriving DecidableEq, Repr

def combine (sp : Ctx → List (Ctx × Ctx)) (p q : Ctx → Bool) (w : Ctx) : Bool :=
  (sp w).any fun (l,r) => p l && q r

def seek (a b : Ty) (p q : Query → Ctx → Bool) (w : Ctx) : Bool :=
  (a == b && combine rsplits (p .flex) (q .flex) w) ||
  p (.below a) w || q (.below a) w

def F.test : F → Query → Ctx → Bool
  | .emp, .below _, _ | .leaf _, .below _, _ => false
  | .emp, _, w => w.isEmpty
  | .leaf a, _, w => w == [a]
  | .par x y, .below a, w => test x (.below a) w || test y (.below a) w
  | .par x y, t, w => combine splits (test x t) (test y t) w
  | .node _ x y, .plain, w => combine rsplits (test x .plain) (test y .plain) w
  | .node a x y, .flex, w => seek a a (test x) (test y) w
  | .node b x y, .below a, w => seek a b (test x) (test y) w

variable {a b : Ty} {s w z : Ctx} {x y f g : F} {p q : Ctx → Bool}

theorem combine_iff : combine splits p q w = true ↔
    ∃ l r, Merge l r w ∧ p l = true ∧ q r = true := by
  simp only [combine,List.any_eq_true,Prod.exists,mem_splits,Bool.and_eq_true]

theorem rcombine_iff : combine rsplits p q w = true ↔
    ∃ l r, RMerge l r w ∧ p l = true ∧ q r = true := by
  simp only [combine,List.any_eq_true,Prod.exists,mem_rsplits,Bool.and_eq_true]

theorem F.plain_iff : f.test .plain w = true ↔ Plain f w := by
  induction f generalizing w with
  | emp =>
    simp [test]; constructor
    · rintro rfl; exact .emp
    · intro h; cases h; rfl
  | leaf a =>
    simp [test]; constructor
    · rintro rfl; exact .leaf
    · intro h; cases h; rfl
  | par x y ih jh =>
    simp only [test,combine_iff,ih,jh]
    constructor
    · rintro ⟨_,_,e,i,j⟩; exact .par i j e
    · intro h; cases h with | par i j e => exact ⟨_,_,e,i,j⟩
  | node a x y ih jh =>
    simp only [test,rcombine_iff,ih,jh]
    constructor
    · rintro ⟨_,_,e,i,j⟩; exact .node i j e
    · intro h; cases h with | node i j e => exact ⟨_,_,e,i,j⟩

def Site (a : Ty) (f : F) (w : Ctx) : Prop :=
  ∃ x y l r, Under a x y f ∧ RMerge l r w ∧ Run x l ∧ Run y r

private theorem siteNode :
    Site a (.node b x y) w ↔
    ((a = b ∧ ∃ l r, RMerge l r w ∧ Run x l ∧ Run y r) ∨ Site a x w) ∨ Site a y w := by
  constructor
  · rintro ⟨u,v,l,r,i,e,p,q⟩
    cases i with
    | here => exact .inl (.inl ⟨rfl,l,r,e,p,q⟩)
    | nl h => exact .inl (.inr ⟨_,_,_,_,h,e,p,q⟩)
    | nr h => exact .inr ⟨_,_,_,_,h,e,p,q⟩
  · rintro ((⟨rfl,_,_,e,p,q⟩|⟨_,_,_,_,h,e,p,q⟩)|⟨_,_,_,_,h,e,p,q⟩)
    · exact ⟨_,_,_,_,.here,e,p,q⟩
    · exact ⟨_,_,_,_,.nl h,e,p,q⟩
    · exact ⟨_,_,_,_,.nr h,e,p,q⟩

private theorem runNode : Run (.node a x y) w ↔ Site a (.node a x y) w := by
  constructor
  · intro r; cases r with | node i l r m => exact ⟨_,_,_,_,i,m,l,r⟩
  · rintro ⟨_,_,_,_,i,m,l,r⟩; exact .node i l r m

private theorem tests (f : F) :
    (∀ w, f.test .flex w = true ↔ Run f w) ∧
    (∀ a w, f.test (.below a) w = true ↔ Site a f w) := by
  induction f with
  | emp =>
    constructor
    · intro w; simp [F.test]; constructor
      · rintro rfl; exact .emp
      · intro h; cases h; rfl
    · intro a w; simp only [F.test,Bool.false_eq_true,false_iff]
      rintro ⟨_,_,_,_,i,_⟩; cases i
  | leaf b =>
    constructor
    · intro w; simp [F.test]; constructor
      · rintro rfl; exact .leaf
      · intro h; cases h; rfl
    · intro a w; simp only [F.test,Bool.false_eq_true,false_iff]
      rintro ⟨_,_,_,_,i,_⟩; cases i
  | par x y ix iy =>
    constructor
    · intro w; simp only [F.test,combine_iff,ix.1,iy.1]
      constructor
      · rintro ⟨_,_,m,p,q⟩; exact .par p q m
      · intro h; cases h with | par p q m => exact ⟨_,_,m,p,q⟩
    · intro a w
      simp only [F.test,Bool.or_eq_true,ix.2,iy.2]
      constructor
      · rintro (⟨_,_,_,_,i,t⟩|⟨_,_,_,_,i,t⟩)
        · exact ⟨_,_,_,_,.pl i,t⟩
        · exact ⟨_,_,_,_,.pr i,t⟩
      · rintro ⟨_,_,_,_,i,t⟩
        cases i with
        | pl j => exact .inl ⟨_,_,_,_,j,t⟩
        | pr j => exact .inr ⟨_,_,_,_,j,t⟩
  | node b x y ix iy =>
    have eq : ∀ a w, seek a b x.test y.test w = true ↔ Site a (.node b x y) w := by
      intro a w
      simp only [seek,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,rcombine_iff,
        ix.1,iy.1,ix.2,iy.2,siteNode]
    exact ⟨fun w => (eq b w).trans runNode.symm,eq⟩

theorem F.run_iff : f.test .flex w = true ↔ Run f w := (tests f).1 w

def queries (s : Ctx) : List Query := .plain :: .flex :: s.map .below
def domain (ws : List Ctx) : List Ctx := ws.flatMap sublists

def probes (s : Ctx) (ws : List Ctx) : List (Query × Ctx) :=
  (queries s).flatMap fun t => (domain ws).map (t, ·)

def key (s : Ctx) (ws : List Ctx) (f : F) : List Bool :=
  (probes s ws).map fun (t,w) => f.test t w

variable {ws : List Ctx}

theorem domain_mem (h : w ∈ ws) : w ∈ domain ws :=
  List.mem_flatMap.mpr ⟨w,h,mem_sublists.mpr (.refl _)⟩

theorem domain_down (h : w ∈ domain ws) (i : z.Sublist w) : z ∈ domain ws := by
  obtain ⟨v,vw,hv⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨v,vw,mem_sublists.mpr (i.trans (mem_sublists.mp hv))⟩

theorem key_eq : key s ws f = key s ws g ↔
    ∀ t ∈ queries s, ∀ w ∈ domain ws, f.test t w = g.test t w := by
  unfold key
  rw [List.map_inj_left]
  constructor
  · intro h t i w j
    exact h (t,w) (List.mem_flatMap.mpr ⟨t,i,List.mem_map.mpr ⟨w,j,rfl⟩⟩)
  · rintro H ⟨t,w⟩
    intro i
    obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp i
    obtain ⟨u,hu,e⟩ := List.mem_map.mp h
    cases e
    exact H _ hq _ hu

private theorem combine_eq {sp : Ctx → List (Ctx × Ctx)}
    (sub : ∀ l r, (l,r) ∈ sp w → Merge l r w)
    {t} (ht : t ∈ queries s) (hw : w ∈ domain ws)
    (h : key s ws x = key s ws f) (j : key s ws y = key s ws g) :
    combine sp (x.test t) (y.test t) w = combine sp (f.test t) (g.test t) w := by
  apply Bool.eq_iff_iff.mpr
  simp only [combine,List.any_eq_true,Prod.exists]
  apply exists_congr; intro l; apply exists_congr; intro r
  apply and_congr_right; intro hmem
  rw [key_eq.mp h t ht l (domain_down hw (sub l r hmem).subL),
      key_eq.mp j t ht r (domain_down hw (sub l r hmem).subR)]

theorem key_par (h : key s ws x = key s ws f) (j : key s ws y = key s ws g) :
    key s ws (.par x y) = key s ws (.par f g) := by
  apply key_eq.mpr
  intro t ht w hw
  cases t with
  | plain | flex => exact combine_eq (fun _ _ i => mem_splits.mp i) ht hw h j
  | below a => simp only [F.test,key_eq.mp h _ ht _ hw,key_eq.mp j _ ht _ hw]

theorem key_node (i : a ∈ s) (h : key s ws x = key s ws f) (j : key s ws y = key s ws g) :
    key s ws (.node a x y) = key s ws (.node a f g) := by
  apply key_eq.mpr
  intro t ht w hw
  have c := combine_eq (sp := rsplits) (fun _ _ e => (mem_rsplits.mp e).merge)
    (t := .flex) (by simp [queries]) hw h j
  have u : Query.below a ∈ queries s := by simp [queries,i]
  cases t with
  | plain => exact combine_eq (fun _ _ e => (mem_rsplits.mp e).merge) ht hw h j
  | flex => simp only [F.test,seek,c,key_eq.mp h _ u _ hw,key_eq.mp j _ u _ hw]
  | below b => simp only [F.test,seek,c,key_eq.mp h _ ht _ hw,key_eq.mp j _ ht _ hw]

end Ticket
