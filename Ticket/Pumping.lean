import Ticket.Heavy

/-! A self-lift can be iterated. Conversely, in a derivation without
such a lift the branch obtained by following maximum costs from a leaf
upwards must fit in the controlled search tree. -/
namespace Ticket.Pump
open Boundary

variable {s : Ctx} {p q r : Point} {a b : Ty} {t n h : Nat}

theorem Gives.weaken (d : Gives s q n) (f : Fits p q) : Gives s p n := by
  obtain ⟨xs,c,u⟩ := d
  exact ⟨_,f.2.2.2.trans c,by rw [f.1,f.2.1,f.2.2.1]; exact u⟩

/-- A finite pump certificate consists of an exact starting derivation,
a nonempty path to a point with the same input and greater or equal
hole counts at the same support, and a possibly empty path to the root. -/
def Pumps (s : Ctx) (q : Point) :=
  ∃ p r n, Output s p.top p.mode p.target p.holes n ∧
    Path s p r ∧ Fits p r ∧ (r = q ∨ Path s r q)

theorem Pumps.lift (d : Pumps s p) (e : Edge s p q) : Pumps s q := by
  obtain ⟨t,r,n,g,h,f,v⟩ := d
  refine ⟨t,r,n,g,h,f,.inr ?_⟩
  rcases v with rfl | v
  · exact .one e
  · exact .next v e

theorem Pumps.unbounded (d : Pumps s q) (b : Nat) : ∃ n, b < n ∧ Gives s q n := by
  obtain ⟨p,r,n,g,u,f,v⟩ := d
  suffices t : ∃ m, b ≤ m ∧ Gives s p m by
    obtain ⟨_,l,z⟩ := t
    obtain ⟨_,e,j⟩ := u.lift _ z
    rcases v with rfl|v
    · exact ⟨_,Nat.lt_of_le_of_lt l e,j⟩
    obtain ⟨_,k,y⟩ := v.lift _ j
    exact ⟨_,Nat.lt_of_le_of_lt l (Nat.lt_trans e k),y⟩
  induction b with
  | zero => exact ⟨n,Nat.zero_le _,_,.refl _,g⟩
  | succ b ih =>
    obtain ⟨_,l,z⟩ := ih
    obtain ⟨_,e,j⟩ := u.lift _ z
    exact ⟨_,Nat.lt_of_le_of_lt l e,j.weaken f⟩

def Chain (s : Ctx) (q : Point) (n : Nat) :=
  ∃ t ts, n ≤ t ∧ cap s t ts ≤ cap s 0 [] ∧
    ∀ p ∈ ts, (∃ m, Output s p.top p.mode p.target p.holes m) ∧ (p = q ∨ Path s p q)

theorem extend (d : At s h q n) (cl : Closed s) (x : q.top ∈ s) (y : q.target ∈ s)
    (no : ¬ Pumps s q) (bnd : n ≤ rise t) {ts : Trail} (le : cap s t ts ≤ cap s 0 [])
    (old : ∀ p ∈ ts, (∃ m, Output s p.top p.mode p.target p.holes m) ∧ Path s p q) : Chain s q n := by
  have u : Layer s h q.top q.mode q.target q.holes n := d
  obtain ⟨sub,len⟩ := u.info cl y
  have bad (p) (i : p ∈ ts) (f : Fits p q) : False := by
    obtain ⟨⟨_,g⟩,v⟩ := old p i
    exact no ⟨p,q,_,g,v,f,.inl rfl⟩
  have i := admissible (q := q) ⟨x,y,sub⟩ (Nat.le_trans len bnd) bad
  refine ⟨_,q::ts,bnd,Nat.le_trans (cap_mono i) le,?_⟩
  intro p j
  rcases List.mem_cons.mp j with rfl|j
  · exact ⟨⟨_,u.output⟩,.inl rfl⟩
  · exact ⟨(old p j).1,.inr (old p j).2⟩

theorem chain (d : At s h q n) (cl : Closed s) (x : q.top ∈ s) (y : q.target ∈ s)
    (no : ¬ Pumps s q) : Chain s q n := by
  induction h generalizing q n with
  | zero => contradiction
  | succ h ih =>
    rcases heavy d cl x y with rfl | ⟨p,t,f,i,j,_,l,e⟩
    · exact extend d cl x y no (t := 0) (by decide) (ts := []) .refl (by simp)
    obtain ⟨m,ts,w,b,g⟩ := ih f i j (fun u => no (u.lift e))
    refine extend d cl x y no (Nat.le_trans l (rise_mono w)) b ?_
    intro r z
    obtain ⟨v,u⟩ := g r z
    refine ⟨v,?_⟩
    rcases u with rfl|u
    · exact .one e
    · exact .next u e

theorem large (cl : Closed s) (x : q.top ∈ s) (y : q.target ∈ s)
    (p : Output s q.top q.mode q.target q.holes n) (l : cap s 0 [] < n) : Pumps s q := by
  obtain ⟨h,d⟩ := p
  apply Classical.byContradiction
  intro no
  obtain ⟨t,ts,w,b,_⟩ := chain (q := q) (n := n) (h := h) d cl x y no
  exact Nat.not_lt_of_ge (Nat.le_trans w (Nat.le_trans (cap_ge s t ts) b)) l

/-- Only the root abstraction is outside the layer cost. -/
def cutoff (a : Ty) := cap a.subs 0 [] + 1

def RootPump (a : Ty) := ∃ x b, a = (x ⟶ b) ∧ Pumps a.subs ⟨x,false,b,[]⟩

theorem root_pump_iff (a : Ty) :
    RootPump a ↔ ∃ n, cutoff a < n ∧ NF false [] a n := by
  constructor
  · rintro ⟨x,b,e,u⟩
    obtain ⟨_,l,_,c,p⟩ := u.unbounded (cap a.subs 0 [])
    rw [c.nil] at p
    exact ⟨_,Nat.succ_lt_succ l,(closed_iff a.closed a.self_mem).mpr ⟨_,_,_,e,rfl,p⟩⟩
  · rintro ⟨n,l,f⟩
    obtain ⟨x,b,j,e,rfl,d⟩ := (closed_iff a.closed a.self_mem).mp f
    have g : (x ⟶ b) ∈ a.subs := e ▸ a.self_mem
    obtain ⟨i,h⟩ := a.closed g
    exact ⟨x,b,e,large a.closed i h d (Nat.lt_of_succ_lt_succ l)⟩

theorem pumping (a : Ty) : ¬ Listed (Inhabitant a) ↔ RootPump a := by
  rw [finite_inhabitants]
  constructor
  · intro inf
    apply (root_pump_iff a).mpr
    apply Classical.byContradiction
    intro no
    exact inf ⟨cutoff a,fun n f => Nat.le_of_not_gt fun l => no ⟨n,l,f⟩⟩
  · rintro ⟨x,b,e,u⟩ ⟨m,f⟩
    obtain ⟨j,l,_,c,p⟩ := u.unbounded m
    rw [c.nil] at p
    have g := f (j+1) ((closed_iff a.closed a.self_mem).mpr ⟨_,_,_,e,rfl,p⟩)
    omega

theorem threshold (a : Ty) :
    ¬ Listed (Inhabitant a) ↔ ∃ n, cutoff a < n ∧ NF false [] a n :=
  (pumping a).trans (root_pump_iff a)

def finite (a : Ty) := boundCheck a (cutoff a)

theorem finite_iff (a : Ty) : finite a = true ↔ Listed (Inhabitant a) := by
  rw [finite,boundCheck_iff]
  constructor
  · intro h
    exact (finite_inhabitants _).mpr ⟨_,h⟩
  · intro f n g
    exact Nat.le_of_not_gt fun l => (threshold _).mpr ⟨_,l,g⟩ f

theorem infinite_iff (a : Ty) : finite a = false ↔ ¬ Listed (Inhabitant a) := by
  rw [← Bool.not_eq_true,finite_iff]

theorem finite_shapes {α : Type} (o : Ty → α) (a : Ty) :
    finite a = true ↔ Listed (Language o a) :=
  (finite_iff a).trans (projection_finite o a)

def decision (a : Ty) : Decidable (Listed (Inhabitant a)) :=
  if h : finite a = true then isTrue ((finite_iff a).mp h)
  else isFalse fun p => h ((finite_iff a).mpr p)

/-- A concrete certificate for λf x. f^k x, k ≥ 1.
Each trip adds one neutral hole. The final abstraction fills them all. -/
theorem iterator_pump (a : Ty) : RootPump ((a ⟶ a) ⟶ a ⟶ a) := by
  let f := a ⟶ a
  let s := (f ⟶ f).subs
  have mem : (a ⟶ a) ∈ s := ((f ⟶ f).closed (f ⟶ f).self_mem).1
  have seed : Output s a false a [f] 4 :=
    ⟨4,Expand.neu (Expand.right mem (Expand.neu Expand.var))⟩
  have step : Path s ⟨a,false,a,[f]⟩ ⟨a,false,a,[f,f]⟩ :=
    .next (.one (.right mem)) .neu
  have cover : Covers [f] [f,f] := by
    refine ⟨by simp,fun b => ?_⟩
    simp only [List.count_cons]
    omega
  have useF : Output s f true f [] 1 := ⟨1,Expand.var⟩
  have finish : Path s ⟨a,false,a,[f,f]⟩ ⟨f,false,f,[]⟩ :=
    .one (.base (.hit useF (.hit useF .nil)))
  exact ⟨f,f,rfl,_,_,_,seed,step,⟨rfl,rfl,rfl,cover⟩,.inr finish⟩

end Ticket.Pump
