import Ticket.AF

/-! Minimal bad sequences for relations that lift along children.
There is no assumption of reflexivity, transitivity, or finite branching. -/
namespace Ticket
namespace AF

variable {α : Type} {r : α → α → Prop}

theorem minimum {β : Type} (p : β → Prop) (m : β → Nat) (ex : ∃ x, p x) :
    ∃ x, p x ∧ ∀ y, p y → m x ≤ m y := by
  obtain ⟨x,h⟩ := ex
  induction x using (measure m).wf.induction with
  | h x ih =>
    by_cases e : ∃ y, p y ∧ m y < m x
    · obtain ⟨y,i,j⟩ := e
      exact ih y j i
    · exact ⟨x,h,fun y i => Nat.le_of_not_gt fun j => e ⟨y,i,j⟩⟩

private def Agree (n : Nat) (f g : Nat → α) : Prop := ∀ i, i < n → f i = g i

/-- At step n keep a bad extension of the current prefix minimizing the
rank at position n. Every finite part of the diagonal eventually stabilizes. -/
private theorem diagonal (rank : α → Nat) (bad : ¬ AF r) :
    ∃ f, Bad r f ∧ ∀ n g, Bad r g → Agree n f g → rank (f n) ≤ rank (g n) := by
  classical
  obtain ⟨u,hu⟩ := not_af_iff.mp bad
  let B := {v : Nat → α // Bad r v}
  have step (n : Nat) (v : B) : ∃ w : B, Agree n v.val w.val ∧
      ∀ t : B, Agree n v.val t.val → rank (w.val n) ≤ rank (t.val n) :=
    minimum (fun t : B => Agree n v.val t.val) (fun t => rank (t.val n)) ⟨v,fun _ _ => rfl⟩
  let g : Nat → B := Nat.rec (motive := fun _ => B) ⟨u,hu⟩
    (fun n v => Classical.choose (step n v))
  have spec (n : Nat) : Agree n (g n).val (g (n+1)).val ∧
      ∀ t : B, Agree n (g n).val t.val → rank ((g (n+1)).val n) ≤ rank (t.val n) :=
    Classical.choose_spec (step n (g n))
  let f := fun n => (g (n+1)).val n
  have stab (n : Nat) : Agree n f (g n).val := by
    intro i hi
    induction hi with
    | refl => rfl
    | @step n le ih => exact ih.trans ((spec n).1 i le)
  refine ⟨f,?_,?_⟩
  · intro i j h
    rw [stab (j+1) i (by omega),stab (j+1) j (by omega)]
    exact (g (j+1)).property i j h
  · intro n v hv e
    exact (spec n).2 ⟨v,hv⟩ fun i hi => (stab n i hi).symm.trans (e i hi)

theorem minimal (child : α → α → Prop) (rank : α → Nat)
    (smaller : ∀ ⦃x y⦄, child x y → rank x < rank y)
    (lift : ∀ ⦃a x y⦄, r a x → child x y → r a y) (h : ¬ AF r) :
    ∃ f : Nat → α, Bad r f ∧
      AF (fun x y : {x // ∃ i, child x (f i)} => r x.val y.val) := by
  classical
  obtain ⟨f,b,minimality⟩ := diagonal rank h
  refine ⟨f,b,?_⟩
  intro u
  apply Classical.byContradiction; intro hn
  have bad : ∀ i j, i < j → ¬ r (u i).val (u j).val :=
    fun i j h p => hn ⟨i,j,h,p⟩
  let parent := fun i => Classical.choose (u i).property
  have cp (i) : child (u i).val (f (parent i)) := Classical.choose_spec (u i).property
  obtain ⟨m,_,hm⟩ := minimum (fun _ : Nat => True) parent ⟨0,trivial⟩
  let n := parent m
  let g := fun i => if i < n then f i else (u (m+(i-n))).val
  have e : Agree n f g := fun i hi => (if_pos hi).symm
  have b' : Bad r g := by
    intro i j ij
    by_cases i' : i < n
    · rw [← e i i']
      by_cases j' : j < n
      · rw [← e j j']; exact b i j ij
      · simp only [g,if_neg j']
        exact fun p => b i _ (Nat.lt_of_lt_of_le i' (hm _ trivial)) (lift p (cp _))
    · have j' : ¬ j < n := by omega
      simp only [g,if_neg i',if_neg j']
      exact bad _ _ (by omega)
  have impossible := minimality n g b' e
  simp [g] at impossible
  exact (Nat.not_le_of_gt (smaller (cp m))) impossible

theorem higman (hr : AF r) : AF (Emb r) := by
  classical
  apply Classical.byContradiction; intro h
  let tail := fun (x y : List α) => ∃ a, y = a :: x
  have sl : ∀ ⦃x y⦄, tail x y → x.length < y.length := by
    rintro x y ⟨_,rfl⟩; simp
  have up : ∀ ⦃a x y⦄, Emb r a x → tail x y → Emb r a y := by
    rintro a x y e ⟨_,rfl⟩; exact .skip e
  obtain ⟨f,b,children⟩ := minimal tail List.length sl up h
  have form : ∀ i, ∃ p : α × List α, f i = p.1 :: p.2 := by
    intro i
    cases e : f i with
    | nil =>
      exfalso
      apply b i (i+1) (Nat.lt_succ_self _)
      rw [e]; exact .nil
    | cons a t => exact ⟨(a,t),rfl⟩
  let p := fun i => Classical.choose (form i)
  have ep (i) : f i = (p i).1 :: (p i).2 := Classical.choose_spec (form i)
  let q := fun i => (⟨(p i).2,i,(p i).1,ep i⟩ : {x // ∃ j, tail x (f j)})
  have good := (hr.pull (fun i => (p i).1)).inter (children.pull q)
  obtain ⟨i,j,hij,u,v⟩ := good id
  apply b i j hij
  rw [ep i, ep j]
  exact .cons u v

end AF
end Ticket
