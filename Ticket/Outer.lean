import Ticket.Window

/-! A bounded certificate may assume that the outer abstractions are present.
Adding missing arguments in this way does not require an eta rule in Prov. -/
namespace Ticket.Boundary

def result : Ty → Ty
  | .atom i => .atom i
  | .arr _ b => result b

theorem result_atomic (x : Ty) : (result x).order = 0 := by
  induction x with
  | atom => rfl
  | arr _ _ _ ih => exact ih

variable {α : Type} {o : Ty → α} {z : Ctx} {a b : Ty} {t : Shape α}

theorem open_one (h : Builds o t false z (a ⟶ b)) :
    ∃ u, Builds o u false (a::z) b ∧
      t.height ≤ u.height+1 ∧ u.height+1 ≤ t.height+3 := by
  cases h with
  | lam h => exact ⟨_,h,by simp [Shape.height],by rw [Shape.height]; omega⟩
  | @neu _ _ s h =>
    have pos := s.positive
    refine ⟨_,.neu (.app h (.neu .var) (.right (Merge.empty z))),?_,?_⟩
    · simp only [Shape.height]; omega
    · simp only [Shape.height]; omega

theorem open_outer (h : Builds o t false z a) :
    ∃ u, Builds o u false (binders a ++ z) (result a) ∧
      t.height ≤ u.height + (binders a).length ∧
      u.height + (binders a).length ≤ t.height + 3 * (binders a).length := by
  induction a generalizing z t with
  | atom => exact ⟨_,h,Nat.le_refl _,Nat.le_refl _⟩
  | arr a b _ ih =>
    obtain ⟨u,g,i,j⟩ := open_one h
    obtain ⟨v,f,k,l⟩ := ih g
    simp only [binders,result,List.append_assoc,List.singleton_append,List.length_append,
      List.length_singleton]
    exact ⟨_,f,by omega,by omega⟩

theorem close_outer (h : Builds o t false (binders a ++ z) (result a)) :
    ∃ u, Builds o u false z a ∧ u.height = t.height + (binders a).length := by
  induction a generalizing z with
  | atom => exact ⟨_,h,rfl⟩
  | arr x y _ ih =>
    simp only [binders,result,List.append_assoc,List.singleton_append] at h
    obtain ⟨u,g,i⟩ := ih h
    exact ⟨_,.lam g,by simp [Shape.height,i,binders,Nat.add_assoc]⟩

def Body (o : Ty → α) (a : Ty) (lo : Nat) : Prop :=
  ∃ t, Builds o t false (binders a) (result a) ∧
    lo < t.height + (binders a).length ∧
    t.height + (binders a).length ≤ 2 * heightLimit a + 3 * (binders a).length

theorem open_bound (o : Ty → α) {lo : Nat} (e : lo ≤ heightLimit a)
    (p : window (heightLimit a + lo) (goalOf a) lo = true) : Body o a lo := by
  obtain ⟨t,h,i,j⟩ := window_sound o p
  change Builds o t false [] a at h
  obtain ⟨u,g,k,l⟩ := open_outer h
  rw [List.append_nil] at g
  exact ⟨_,g,by omega,by omega⟩

theorem close_bound {lo : Nat} (h : Body o a lo) :
    ∃ t, Language o a t ∧ lo < t.height := by
  obtain ⟨t,g,i,_⟩ := h
  obtain ⟨u,p,j⟩ := close_outer (a := a) (z := []) (by simpa using g)
  exact ⟨_,p,by omega⟩

theorem body_iff (o : Ty → α) (low : a.order ≤ 2) :
    (Body o a 0 ↔ Prov a) ∧ (Body o a (heightLimit a) ↔ ¬ Listed (Language o a)) := by
  constructor
  · constructor
    · intro h
      obtain ⟨_,p,_⟩ := close_bound h
      exact (language_iff o _).mp ⟨_,p⟩
    · intro p
      exact open_bound o (Nat.zero_le _) ((inhabitedLow_iff low).mpr p)
  · constructor
    · intro h f
      obtain ⟨t,p,i⟩ := close_bound h
      exact Nat.not_lt_of_ge ((listed_height o low).mp f t p) i
    · intro p
      exact open_bound o (Nat.le_refl _) ((infiniteLow_iff o low).mpr p)

end Ticket.Boundary
