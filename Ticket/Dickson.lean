import Ticket.Cover

/-! A computable length and size bound for the increasing-cost branch.
At a fixed input, compare hole multiplicities with equal support by
Dickson's lemma. Search only the finitely many next lists allowed by
the quadratic growth bound. -/
namespace Ticket.Pump

structure Point where
  top : Ty
  mode : Bool
  target : Ty
  holes : Ctx
  deriving DecidableEq, Repr

abbrev Trail := List Point

variable {s : Ctx} {p q : Point} {ts : Trail} {n m : Nat}

def Good (s : Ctx) (p : Point) := p.top ∈ s ∧ p.target ∈ s ∧ p.holes ⊆ s

def Fits (p q : Point) := p.top = q.top ∧ p.mode = q.mode ∧ p.target = q.target ∧
  Covers p.holes q.holes

instance (xs ys : Ctx) : Decidable (Covers xs ys) := by
  have e : Covers xs ys ↔ (∀ a ∈ ys, a ∈ xs) ∧ ∀ a ∈ xs, xs.count a ≤ ys.count a := by
    constructor
    · exact fun h => ⟨fun _ j => h.1 j,fun a _ => h.2 a⟩
    · rintro ⟨i,j⟩
      refine ⟨fun {_} e => i _ e,fun a => ?_⟩
      by_cases k : a ∈ xs
      · exact j a k
      · rw [List.count_eq_zero.mpr k]; exact Nat.zero_le _
  exact decidable_of_iff' _ e

instance (p q : Point) : Decidable (Fits p q) := by unfold Fits; infer_instance

theorem counts (s : Ctx) :
    AF (fun xs ys : Ctx => ∀ b ∈ s, xs.count b ≤ ys.count b) := by
  induction s with
  | nil => exact fun _ => ⟨0,1,by decide,by simp⟩
  | cons b s ih =>
    apply AF.mono _ ((Blocks.afNat.pull (fun xs : Ctx => xs.count b)).inter ih)
    rintro _ _ ⟨u,v⟩ c j
    rcases List.mem_cons.mp j with rfl | j
    · exact u
    · exact v _ j

theorem pair (f : Nat → Point) (h : ∀ i, Good s (f i)) :
    ∃ i j, i < j ∧ Fits (f i) (f j) := by
  have a := AF.equalOn (fun i => (f i).top) s (fun i => (h i).1)
  have b := AF.equalOn (fun i => (f i).mode) [true,false] (by
    intro i; cases (f i).mode <;> simp)
  have c := AF.equalOn (fun i => (f i).target) s (fun i => (h i).2.1)
  have d := AF.finitelyManyTests s (fun i x => x ∉ (f i).holes)
  have e := (counts s).pull (fun i => (f i).holes)
  obtain ⟨i,j,l,u,v,w,g,t⟩ := (a.inter (b.inter (c.inter (d.inter e)))) id
  refine ⟨i,j,l,u,v,w,?_,?_⟩
  · intro x z
    exact Classical.byContradiction fun ne => g x ((h j).2.2 z) ne z
  · intro x
    by_cases z : x ∈ (f i).holes
    · exact t x ((h i).2.2 z)
    · rw [List.count_eq_zero.mpr z]; exact Nat.zero_le _

/-- One step up from a child of largest cost. -/
def rise (n : Nat) := (n+1)*(n+1)

theorem rise_mono (i : m ≤ n) : rise m ≤ rise n :=
  Nat.mul_le_mul (Nat.succ_le_succ i) (Nat.succ_le_succ i)

def pool (s : Ctx) (n : Nat) : Trail := s.flatMap fun a => s.flatMap fun b =>
  (words s n).flatMap fun xs => [⟨a,true,b,xs⟩, ⟨a,false,b,xs⟩]

def offers (s : Ctx) (n : Nat) (ts : Trail) :=
  (pool s (rise n)).filter fun q => ts.all fun p => !decide (Fits p q)

theorem admissible (g : Good s q) (l : q.holes.length ≤ rise n)
    (u : ∀ p ∈ ts, ¬ Fits p q) : q ∈ offers s n ts := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨_,g.1,List.mem_flatMap.mpr ⟨_,g.2.1,
    List.mem_flatMap.mpr ⟨_,mem_words g.2.2 l,?_⟩⟩⟩,?_⟩
  · obtain ⟨_,k,_,_⟩ := q
    cases k <;> simp
  · simpa [List.all_eq_true] using u

/-- Over-approximate offers for well-foundedness. Membership of the hole
letters is only needed for the multiplicity comparison. -/
def Adjoin (s : Ctx) (v u : Trail) :=
  ∃ n q, v = q::u ∧ q ∈ offers s n u

theorem words_letters {xs : Ctx} (i : xs ∈ words s n) : xs ⊆ s := by
  induction n generalizing xs with
  | zero => simp [words] at i; simp [i]
  | succ n ih =>
    rcases List.mem_cons.mp i with rfl | i
    · simp
    obtain ⟨a,j,d⟩ := List.mem_flatMap.mp i
    obtain ⟨_,e,rfl⟩ := List.mem_map.mp d
    exact List.cons_subset.mpr ⟨j,ih e⟩

theorem pool_good (i : q ∈ pool s n) : Good s q := by
  obtain ⟨a,j,d⟩ := List.mem_flatMap.mp i
  obtain ⟨b,k,d⟩ := List.mem_flatMap.mp d
  obtain ⟨xs,t,d⟩ := List.mem_flatMap.mp d
  simp only [List.mem_cons,List.not_mem_nil,or_false] at d
  rcases d with rfl|rfl <;> exact ⟨j,k,words_letters t⟩

theorem ends (s : Ctx) : WellFounded (Adjoin s) := by
  classical
  apply WellFounded.intro
  intro ts
  apply Classical.byContradiction
  intro bad
  let B := {v : Trail // ¬ Acc (Adjoin s) v}
  have step (x : B) :
      ∃ q, (∃ n, q ∈ offers s n x.val) ∧ ¬ Acc (Adjoin s) (q::x.val) := by
    apply Classical.byContradiction
    intro no
    apply x.property
    apply Acc.intro
    rintro _ ⟨n,q,rfl,i⟩
    exact Classical.byContradiction fun g => no ⟨q,⟨n,i⟩,g⟩
  let advance := fun x : B => (⟨Classical.choose (step x) :: x.val,
    (Classical.choose_spec (step x)).2⟩ : B)
  let seq : Nat → B := Nat.rec (motive := fun _ => B) ⟨ts,bad⟩ (fun _ => advance)
  let f := fun i => Classical.choose (step (seq i))
  have info (i) : Good s (f i) ∧ ∀ p ∈ (seq i).val, ¬ Fits p (f i) := by
    obtain ⟨_,u⟩ := (Classical.choose_spec (step (seq i))).1
    obtain ⟨j,k⟩ := List.mem_filter.mp u
    exact ⟨pool_good j,by simpa [List.all_eq_true,f] using k⟩
  have earlier (i j : Nat) (l : i < j) : f i ∈ (seq j).val := by
    induction l with
    | refl => exact List.mem_cons_self
    | step _ ih => exact List.mem_cons_of_mem _ ih
  obtain ⟨i,j,l,d⟩ := pair f (fun i => (info i).1)
  exact (info j).2 _ (earlier i j l) d

def cap (s : Ctx) (n : Nat) (ts : Trail) : Nat :=
  max n (Blocks.high ((offers s n ts).attach.map fun x => cap s (rise n) (x.val::ts)))
termination_by (ends s).wrap ts
decreasing_by exact (show Adjoin s _ _ from ⟨n,_,rfl,x.property⟩)

theorem cap_ge (s : Ctx) (n : Nat) (ts : Trail) : n ≤ cap s n ts := by
  rw [cap]; exact Nat.le_max_left _ _

theorem cap_mono (e : q ∈ offers s n ts) :
    cap s (rise n) (q::ts) ≤ cap s n ts := by
  conv => rhs; rw [cap]
  exact Nat.le_trans (Blocks.high_ge
    (List.mem_map.mpr ⟨⟨q,e⟩,List.mem_attach _ _,rfl⟩)) (Nat.le_max_right _ _)

end Ticket.Pump
