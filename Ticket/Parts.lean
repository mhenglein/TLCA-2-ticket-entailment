import Ticket.Fit

namespace Ticket

def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => let t := sublists l; t ++ t.map (a :: ·)

theorem mem_sublists {α : Type} {x y : List α} : x ∈ sublists y ↔ x.Sublist y := by
  induction y generalizing x with
  | nil => simp [sublists]
  | cons a y ih =>
    rw [List.sublist_cons_iff]
    simp only [sublists,List.mem_append,List.mem_map,ih]
    exact or_congr_right ⟨fun ⟨t,h,e⟩ => ⟨t,e.symm,h⟩, fun ⟨t,e,h⟩ => ⟨t,h,e.symm⟩⟩

def words (s : Ctx) : Nat → List Ctx
  | 0 => [[]]
  | k+1 => [] :: s.flatMap fun a => (words s k).map (a :: ·)

variable {s z w l r v : Ctx} {x y f g : F} {k : Nat}

theorem mem_words (h : w ⊆ s) (m : w.length ≤ k) : w ∈ words s k := by
  induction k generalizing w with
  | zero => simp at m; simp [m,words]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons a w =>
      obtain ⟨i,j⟩ := List.cons_subset.mp h
      exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr
        ⟨a,i,List.mem_map.mpr ⟨w,ih j (by simpa using m),rfl⟩⟩))

theorem Merge.subset (e : Merge l r z) (u : l ⊆ s) (v : r ⊆ s) : z ⊆ s := by
  induction e with
  | nil => exact u
  | left _ ih =>
    obtain ⟨h,t⟩ := List.cons_subset.mp u
    exact List.cons_subset.mpr ⟨h,ih t v⟩
  | right _ ih =>
    obtain ⟨h,t⟩ := List.cons_subset.mp v
    exact List.cons_subset.mpr ⟨h,ih u t⟩
  | both _ ih =>
    obtain ⟨h,t⟩ := List.cons_subset.mp u
    exact List.cons_subset.mpr ⟨h,ih t (List.cons_subset.mp v).2⟩

theorem Plain.subset (h : Plain f z) (i : F.In s f) : z ⊆ s := by
  induction h with
  | emp => simp
  | leaf => exact List.cons_subset.mpr ⟨i,by simp⟩
  | par _ _ e u v => exact e.subset (u i.1) (v i.2)
  | node _ _ e u v => exact e.merge.subset (u i.2.1) (v i.2.2)

noncomputable def profile (s w : Ctx) : List Ctx := by
  classical
  exact (words s (s.length+1)).filter fun t => decide (Reduced t ∧ t.Sublist w)

theorem profile_mem (s w : Ctx) : profile s w ∈ sublists (words s (s.length+1)) :=
  mem_sublists.mpr List.filter_sublist

theorem profile_tests (e : profile s v = profile s w) (i : v ⊆ s) : Tests (s.length+1) v w := by
  classical
  intro t d m h
  have g : t ∈ profile s v :=
    List.mem_filter.mpr ⟨mem_words (List.Subset.trans h.subset i) m,decide_eq_true ⟨d,h⟩⟩
  rw [e] at g
  exact (of_decide_eq_true (List.mem_filter.mp g).2).2

/-- Equal finite sets of profiles give spare readings. -/
def Spare (f g : F) : Prop :=
  ∀ ⦃w⦄, Plain f w → ∃ v, Run g v ∧ v.Sublist w

theorem spare_of_profiles (ig : F.In s g)
    (h : ∀ p ∈ sublists (words s (s.length+1)),
      (∃ w, Plain f w ∧ profile s w = p) → ∃ v, Plain g v ∧ profile s v = p) :
    Spare f g := by
  intro w pw
  obtain ⟨v,pv,e⟩ := h _ (profile_mem s w) ⟨w,pw,rfl⟩
  exact reducedWeak s g ig.tags pv (profile_tests e (pv.subset ig))

def F.parts : F → List F
  | .emp => []
  | .leaf a => [.leaf a]
  | .par x y => x.parts ++ y.parts
  | .node a x y => [.node a x y]

inductive Span (p : F → Ctx → Prop) : List F → Ctx → Prop where
  | nil : Span p [] []
  | cons {x xs l r z} : p x l → Span p xs r → Merge l r z → Span p (x :: xs) z

variable {p : F → Ctx → Prop} {xs ys : List F}

theorem Span.join (u : Span p xs l) (v : Span p ys r) (e : Merge l r z) :
    Span p (xs ++ ys) z := by
  induction u generalizing z with
  | nil => rw [← e.swap.nilR]; exact v
  | cons i _ h ih =>
    obtain ⟨_,m,n⟩ := h.assoc e
    exact .cons i (ih m) n

theorem Span.split (h : Span p (xs ++ ys) z) :
    ∃ l r, Span p xs l ∧ Span p ys r ∧ Merge l r z := by
  induction xs generalizing z with
  | nil => exact ⟨[],z,.nil,h,(Merge.empty _).swap⟩
  | cons a t ih =>
    cases h with
    | cons u v e =>
      obtain ⟨l,r,pl,pr,d⟩ := ih v
      obtain ⟨_,g,j⟩ := d.swap.assoc e.swap
      exact ⟨_,_,.cons u pl g.swap,pr,j.swap⟩

theorem Plain.span (h : Plain f z) : Span Plain f.parts z := by
  induction h with
  | emp => exact .nil
  | leaf => exact .cons .leaf .nil (Merge.empty _)
  | par _ _ e u v => exact u.join v e
  | node u v e => exact .cons (.node u v e) .nil (Merge.empty _)

theorem Span.single (h : Span p [f] w) : p f w := by
  cases h with
  | cons u v e => cases v; rw [← e.nilR]; exact u

theorem Span.run (h : Span Run f.parts w) : Run f w := by
  induction f generalizing w with
  | emp => cases h; exact .emp
  | leaf | node => exact h.single
  | par x y i j =>
    obtain ⟨_,_,p,q,e⟩ := Span.split h
    exact .par (i p) (j q) e

def Sim (f g : F) : Prop := ∀ ⦃w⦄, Plain f w → Run g w

theorem Sim.refl (f : F) : Sim f f := fun _ p => p.run

theorem Sim.node {a : Ty} {u v : F} (i : Sim x u) (j : Sim y v) :
    Sim (.node a x y) (.node a u v) := by
  intro _ h
  cases h with | node p q e => exact .apply (i p) (j q) e

end Ticket
