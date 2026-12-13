import Ticket.Merge

/-! A forest records the stable part of a normal proof, following Padovani.
A plain reading assigns its leaves to the variables used. A flexible reading
may replace any application by a descendant application of the same type. -/
namespace Ticket

inductive F where
  | emp
  | leaf (a : Ty)
  | par (x y : F)
  | node (a : Ty) (x y : F)
  deriving Inhabited, Repr

inductive Under (a : Ty) (x y : F) : F → Prop where
  | here : Under a x y (.node a x y)
  | pl {l r} : Under a x y l → Under a x y (.par l r)
  | pr {l r} : Under a x y r → Under a x y (.par l r)
  | nl {b l r} : Under a x y l → Under a x y (.node b l r)
  | nr {b l r} : Under a x y r → Under a x y (.node b l r)

inductive Plain : F → Ctx → Prop where
  | emp : Plain .emp []
  | leaf {a} : Plain (.leaf a) [a]
  | par {x y l r z} : Plain x l → Plain y r → Merge l r z → Plain (.par x y) z
  | node {a x y l r z} : Plain x l → Plain y r → RMerge l r z → Plain (.node a x y) z

inductive Run : F → Ctx → Prop where
  | emp : Run .emp []
  | leaf {a} : Run (.leaf a) [a]
  | par {x y l r z} : Run x l → Run y r → Merge l r z → Run (.par x y) z
  | node {a x y l r z u v} : Under a u v (.node a x y) →
      Run u l → Run v r → RMerge l r z → Run (.node a x y) z

def F.In (s : Ctx) : F → Prop
  | .emp => True
  | .leaf a => a ∈ s
  | .par x y => In s x ∧ In s y
  | .node a x y => a ∈ s ∧ In s x ∧ In s y

/-- Interpret an application label using the proof predicate P. The
original proof uses NF. A finite monitor can add its state to the label. -/
def F.Valid (P : Bool → Ctx → Ty → Nat → Prop) (n : Nat) (f : F) : Prop :=
  ∀ ⦃a x y⦄, Under a x y f → ∀ ⦃l r z⦄, Run x l → Run y r → RMerge l r z →
    ∃ m, m ≤ n ∧ P true z a m

variable {a b : Ty} {x y f : F} {l r z s : Ctx} {n m : Nat}

theorem Plain.run (p : Plain f z) : Run f z := by
  induction p with
  | emp => exact .emp
  | leaf => exact .leaf
  | par _ _ h u v => exact .par u v h
  | node _ _ h u v => exact .node .here u v h

theorem Run.apply (p : Run x l) (q : Run y r) (h : RMerge l r z) :
    Run (.node a x y) z := .node .here p q h

theorem Under.inside {u v : F} (h : Under a x y f)
    (i : Under b u v (.node a x y)) : Under b u v f := by
  induction h with
  | here => exact i
  | pl _ ih => exact .pl ih
  | pr _ ih => exact .pr ih
  | nl _ ih => exact .nl ih
  | nr _ ih => exact .nr ih

theorem Under.lift {u v : F} (h : Under a x y (.node a u v))
    (p : Run (.node a x y) z) : Run (.node a u v) z := by
  cases p with
  | node i p q e => exact .node (h.inside i) p q e

variable {P : Bool → Ctx → Ty → Nat → Prop}

theorem F.Valid.grow (h : F.Valid P n f) (le : n ≤ m) : F.Valid P m f := by
  intro a x y i l r z u v e
  obtain ⟨k, hk, p⟩ := h i u v e
  exact ⟨k, Nat.le_trans hk le, p⟩

/-- Removing the newest variable. The last condition is the lifting property:
any alternative reading of the remainder can use the same discharge. -/
structure Rem (P : Bool → Ctx → Ty → Nat → Prop) (s : Ctx) (n : Nat) (f : F) (a : Ty) (z : Ctx) (g : F) : Prop where
  alphabet : F.In s g
  valid : F.Valid P n g
  read : Plain g z
  lift : ∀ {w}, Run g w → Run f (a :: w)

theorem validPar (p : F.Valid P n x) (q : F.Valid P n y) : F.Valid P n (.par x y) := by
  intro a u v i
  cases i with
  | pl h => exact p h
  | pr h => exact q h

theorem discharge (p : Plain f (a :: z)) (hs : F.In s f) (hv : F.Valid P n f) :
    ∃ g, Rem P s n f a z g := by
  generalize ez : a :: z = w at p
  induction p generalizing z with
  | emp => contradiction
  | leaf =>
    cases ez
    exact ⟨.emp, trivial, (by intro _ _ _ i; cases i), .emp, by intro _ h; cases h; exact .leaf⟩
  | @par x y l r t u v e ih jh =>
    cases ez
    obtain ⟨sx,sy⟩ := hs
    have vx : F.Valid P n x := fun _ _ _ i => hv (.pl i)
    have vy : F.Valid P n y := fun _ _ _ i => hv (.pr i)
    cases e with
    | left d =>
      obtain ⟨g,h⟩ := ih sx vx rfl
      refine ⟨.par g y, ⟨h.alphabet,sy⟩, validPar h.valid vy, .par h.read v d, ?_⟩
      intro _ r
      cases r with | par p q m => exact .par (h.lift p) q (.left m)
    | right d =>
      obtain ⟨g,h⟩ := jh sy vy rfl
      refine ⟨.par x g, ⟨sx,h.alphabet⟩, validPar vx h.valid, .par u h.read d, ?_⟩
      intro _ r
      cases r with | par p q m => exact .par p (h.lift q) (.right m)
    | both d =>
      obtain ⟨g,h⟩ := ih sx vx rfl
      obtain ⟨g',h'⟩ := jh sy vy rfl
      refine ⟨.par g g', ⟨h.alphabet,h'.alphabet⟩, validPar h.valid h'.valid,
        .par h.read h'.read d, ?_⟩
      intro _ r
      cases r with | par p q m => exact .par (h.lift p) (h'.lift q) (.both m)
  | @node b x y l r t u v e ih jh =>
    cases ez
    obtain ⟨_,sx,sy⟩ := hs
    have vx : F.Valid P n x := fun _ _ _ i => hv (.nl i)
    have vy : F.Valid P n y := fun _ _ _ i => hv (.nr i)
    cases e with
    | right d =>
      obtain ⟨g,h⟩ := jh sy vy rfl
      refine ⟨.par x g, ⟨sx,h.alphabet⟩, validPar vx h.valid, .par u h.read d, ?_⟩
      intro _ r
      cases r with | par p q m => exact .apply p (h.lift q) (.right m)
    | both d =>
      obtain ⟨g,h⟩ := ih sx vx rfl
      obtain ⟨g',h'⟩ := jh sy vy rfl
      refine ⟨.par g g', ⟨h.alphabet,h'.alphabet⟩, validPar h.valid h'.valid,
        .par h.read h'.read d, ?_⟩
      intro _ r
      cases r with | par p q m => exact .apply (h.lift p) (h'.lift q) (.both m)

def Ty.subs : Ty → Ctx
  | .atom i => [.atom i]
  | .arr a b => (a ⟶ b) :: (a.subs ++ b.subs)

theorem Ty.self_mem (a : Ty) : a ∈ a.subs := by cases a <;> simp [subs]

def Closed (s : Ctx) : Prop := ∀ ⦃a b⦄, (a ⟶ b) ∈ s → a ∈ s ∧ b ∈ s

theorem Ty.closed (a : Ty) : Closed a.subs := by
  induction a with
  | atom i => intro a b h; simp [subs] at h
  | arr a b ia ib =>
    intro x y h
    simp only [subs, List.mem_cons, List.mem_append] at h ⊢
    rcases h with e|h|h
    · cases e
      exact ⟨.inr (.inl a.self_mem), .inr (.inr b.self_mem)⟩
    · exact ⟨.inr (.inl (ia h).1), .inr (.inl (ia h).2)⟩
    · exact ⟨.inr (.inr (ib h).1), .inr (.inr (ib h).2)⟩

theorem NF.target {k} (h : NF k z a n) (hs : Closed s) (hz : z ⊆ s) (hk : k = true) :
    a ∈ s := by
  induction h with
  | var => exact hz (by simp)
  | app _ _ e i _ => exact (hs (i (List.Subset.trans e.merge.subL.subset hz) rfl)).2
  | neu | lam => contradiction

/-- The flexible language of this witness only produces sequents that have
proofs at most as large as the given one. -/
structure Witness (P : Bool → Ctx → Ty → Nat → Prop) (s : Ctx) (k : Bool) (z : Ctx) (a : Ty) (n : Nat) (f : F) : Prop where
  alphabet : F.In s f
  valid : F.Valid P n f
  read : Plain f z
  realize : ∀ ⦃w⦄, Run f w → ∃ m, m ≤ n ∧ P k w a m

theorem NF.witness {k} (h : NF k z a n) (hs : Closed s) (hz : z ⊆ s) (ha : a ∈ s) :
    ∃ f, Witness NF s k z a n f := by
  induction h with
  | var =>
    refine ⟨.leaf _, ha, (by intro _ _ _ i; cases i), .leaf, ?_⟩
    intro _ p; cases p; exact ⟨_, Nat.le_refl _, .var⟩
  | @app a b l r z n m p q e ih jh =>
    have hl := List.Subset.trans e.merge.subL.subset hz
    have hr := List.Subset.trans e.merge.subR.subset hz
    have hf := p.target hs hl rfl
    obtain ⟨x,wx⟩ := ih hl hf
    obtain ⟨y,wy⟩ := jh hr (hs hf).1
    have v : F.Valid NF (n+m+1) (.node b x y) := by
      intro c u v i
      cases i with
      | nl i => exact wx.valid.grow (by omega) i
      | nr i => exact wy.valid.grow (by omega) i
      | here =>
        intro _ _ _ rx ry rm
        obtain ⟨_,hx,px⟩ := wx.realize rx
        obtain ⟨_,hy,py⟩ := wy.realize ry
        exact ⟨_, by omega, .app px py rm⟩
    refine ⟨.node b x y, ⟨ha,wx.alphabet,wy.alphabet⟩, v, .node wx.read wy.read e, ?_⟩
    intro _ rw
    cases rw with | node i rx ry rm => exact v i rx ry rm
  | @neu z a n p ih =>
    obtain ⟨x,hx⟩ := ih hz ha
    refine ⟨_, hx.alphabet, hx.valid.grow (by omega), hx.read, ?_⟩
    intro _ rw
    obtain ⟨m,hm,q⟩ := hx.realize rw
    exact ⟨_, Nat.succ_le_succ hm, .neu q⟩
  | @lam z a b n p ih =>
    obtain ⟨hx,hy⟩ := hs ha
    obtain ⟨f,hf⟩ := ih (List.cons_subset.mpr ⟨hx,hz⟩) hy
    obtain ⟨g,hg⟩ := discharge hf.read hf.alphabet hf.valid
    refine ⟨_, hg.alphabet, hg.valid.grow (by omega), hg.read, ?_⟩
    intro _ rw
    obtain ⟨m,hm,q⟩ := hf.realize (hg.lift rw)
    exact ⟨_, Nat.succ_le_succ hm, .lam q⟩

end Ticket
