import Ticket.Blocks

/-! Search upwards from a leaf. The bound depends only on the type
alphabet and a finite set of permitted block patterns. -/
namespace Ticket.Blocks
variable {s : Ctx} {W : List Ctx} {h t : History} {q : Goal}

def palette (s : Ctx) (d : Nat) := s.flatMap fun b =>
  (words s d).flatMap fun z => [Goal.mk true z b, Goal.mk false z b]

def offers (s : Ctx) (W : List Ctx) (h : History) :=
  (palette s (2 ^ (h.length + 1))).filter fun q =>
    W.any (squeezes q.ctx) &&
    h.all (fun p => !((tag p == tag q) && squeezes q.ctx p.ctx))

theorem offered : q ∈ offers s W h ↔ q ∈ palette s (2 ^ (h.length+1)) ∧
    Narrow W q ∧ ∀ p ∈ h, ¬ Fits p q := by
  simp only [offers,List.mem_filter,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true,beq_iff_eq,squeezes_iff,Narrow,Fits]

theorem eligible (o : q.ok s) (b : q.ctx.length ≤ 2 ^ (h.length+1))
    (w : Narrow W q) (ne : ∀ p ∈ h, ¬ Fits p q) : q ∈ offers s W h := by
  refine offered.mpr ⟨?_,w,ne⟩
  refine List.mem_flatMap.mpr ⟨_,o.2,List.mem_flatMap.mpr ⟨_,mem_words o.1 b,?_⟩⟩
  obtain ⟨k,z,a⟩ := q
  cases k <;> simp

def Above (s : Ctx) (W : List Ctx) (t h : History) :=
  ∃ q, t = q::h ∧ q ∈ offers s W h

theorem ends (s : Ctx) (W : List Ctx) : WellFounded (Above s W) := by
  classical
  apply WellFounded.intro
  intro h
  apply Classical.byContradiction
  intro bad
  let B := {v : History // ¬ Acc (Above s W) v}
  have step (x : B) : ∃ q, q ∈ offers s W x.val ∧ ¬ Acc (Above s W) (q::x.val) := by
    apply Classical.byContradiction
    intro hn
    apply x.property
    apply Acc.intro
    rintro _ ⟨q,rfl,u⟩
    exact Classical.byContradiction (fun a => hn ⟨q,u,a⟩)
  let advance := fun x : B => (⟨Classical.choose (step x) :: x.val,
    (Classical.choose_spec (step x)).2⟩ : B)
  let seq : Nat → B := Nat.rec (motive := fun _ => B) ⟨h,bad⟩ (fun _ => advance)
  let f := fun i => Classical.choose (step (seq i))
  have e (i) := offered.mp (Classical.choose_spec (step (seq i))).1
  have earlier (i j : Nat) (l : i < j) : f i ∈ (seq j).val := by
    induction l with
    | refl => exact List.mem_cons_self
    | step _ ih => exact List.mem_cons_of_mem _ ih
  have u (i) : (f i).ty ∈ s := by
    obtain ⟨a,m,k⟩ := List.mem_flatMap.mp (e i).1
    obtain ⟨z,_,t⟩ := List.mem_flatMap.mp k
    rcases List.mem_cons.mp t with t|t
    · change f i = _ at t; rw [t]; exact m
    · have r : f i = _ := List.mem_singleton.mp t
      rw [r]; exact m
  obtain ⟨i,j,l,d⟩ := pair f u (fun i => (e i).2.1)
  exact (e j).2.2 _ (earlier i j l) d

def high : List Nat → Nat
  | [] => 0
  | x :: xs => max x (high xs)

theorem high_ge {n : Nat} {xs : List Nat} (i : n ∈ xs) : n ≤ high xs := by
  induction xs with
  | nil => cases i
  | cons x l ih =>
    rw [high]
    rcases List.mem_cons.mp i with rfl|i
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih i) (Nat.le_max_right _ _)

def cap (s : Ctx) (W : List Ctx) (h : History) : Nat :=
  max h.length (high ((offers s W h).attach.map fun x => cap s W (x.val :: h)))
termination_by (ends s W).wrap h
decreasing_by exact (show Above s W _ _ from ⟨_,rfl,x.property⟩)

theorem cap_ge (s : Ctx) (W : List Ctx) (h : History) : h.length ≤ cap s W h := by
  rw [cap]
  exact Nat.le_max_left _ _

theorem cap_mono (i : q ∈ offers s W h) : cap s W (q::h) ≤ cap s W h := by
  conv => rhs; rw [cap]
  apply Nat.le_trans _ (Nat.le_max_right _ _)
  exact high_ge (List.mem_map.mpr ⟨⟨q,i⟩,List.mem_attach _ _,rfl⟩)

end Ticket.Blocks
