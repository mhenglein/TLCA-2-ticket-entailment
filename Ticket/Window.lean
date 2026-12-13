import Ticket.Finiteness

/-! A second search for the low orders. A window asks for a proof taller
than a lower threshold and no taller than the fuel. It guesses one long
branch and requires the other child to be provable within the fuel. -/
namespace Ticket.Boundary

def window : Nat → Goal → Nat → Bool
  | 0, _, _ => false
  | n+1, q, lo => (rules q).any fun
    | [] => lo == 0
    | [p] => window n p (lo-1)
    | [p,r] => (window n p (lo-1) && window n r 0) ||
        (window n p 0 && window n r (lo-1))
    | _ => false

variable {α : Type} {o : Ty → α} {t : Shape α} {k : Bool} {z : Ctx}
  {a root : Ty} {q : Goal} {n lo : Nat}

theorem window_sound (o : Ty → α) (h : window n q lo = true) :
    ∃ t, Builds o t q.k q.ctx q.ty ∧ lo < t.height ∧ t.height ≤ n := by
  induction n generalizing q lo with
  | zero => cases h
  | succ n ih =>
    rw [window,List.any_eq_true] at h
    obtain ⟨ps,d,h⟩ := h
    match ps with
    | [] =>
      obtain ⟨_,rfl⟩ := rule_zero d
      have e : lo = 0 := beq_iff_eq.mp h
      exact ⟨_,.var,by rw [e,Shape.height]; decide,Nat.succ_pos _⟩
    | [p] =>
      obtain ⟨t,ht,i,j⟩ := ih (q := p) (lo := lo-1) h
      rcases rule_one d with ⟨_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩
      · exact ⟨_,.neu ht,by rw [Shape.height]; omega,Nat.succ_le_succ j⟩
      · exact ⟨_,.lam ht,by rw [Shape.height]; omega,Nat.succ_le_succ j⟩
    | [p,r] =>
      change (window n p (lo-1) && window n r 0 ||
        window n p 0 && window n r (lo-1)) = true at h
      obtain ⟨_,_,_,_,_,rfl,rfl,rfl,e⟩ := rule_two d
      simp only [Bool.or_eq_true,Bool.and_eq_true] at h
      rcases h with ⟨hp,hr⟩|⟨hp,hr⟩ <;>
        obtain ⟨t,ht,i,j⟩ := ih hp <;>
        obtain ⟨u,hu,l,m⟩ := ih hr <;>
        exact ⟨_,.app ht hu e,by rw [Shape.height]; omega,by rw [Shape.height]; omega⟩
    | _::_::_::_ => cases h

theorem window_complete (p : Builds o t k z a) (l : lo < t.height) (u : t.height ≤ n) :
    window n ⟨k,z,a⟩ lo = true := by
  induction n generalizing t k z a lo with
  | zero => omega
  | succ n ih =>
    rw [window,List.any_eq_true]
    cases p with
    | var =>
      rw [Shape.height] at l
      exact ⟨_,rule_var _,beq_iff_eq.mpr (show lo = 0 by omega)⟩
    | @neu _ _ v h =>
      have vp := v.positive
      rw [Shape.height] at l u
      exact ⟨_,rule_neu _ _,ih h (lo := lo-1) (by omega) (by omega)⟩
    | @lam _ _ _ v h =>
      have vp := v.positive
      rw [Shape.height] at l u
      exact ⟨_,rule_lam _ _ _,ih h (lo := lo-1) (by omega) (by omega)⟩
    | @app d _ lft r _ v w f g e =>
      refine ⟨_,rule_app f.normal e,?_⟩
      rw [Shape.height] at l u
      have i := v.positive
      have j := w.positive
      change (window n ⟨true,lft,d ⟶ a⟩ (lo-1) && window n ⟨false,r,d⟩ 0 ||
        window n ⟨true,lft,d ⟶ a⟩ 0 && window n ⟨false,r,d⟩ (lo-1)) = true
      rw [Bool.or_eq_true]
      by_cases d : lo-1 < v.height
      · exact .inl (Bool.and_eq_true_iff.mpr ⟨ih f d (by omega),ih g j (by omega)⟩)
      · exact .inr (Bool.and_eq_true_iff.mpr
          ⟨ih f i (by omega),ih g (lo := lo-1) (by omega) (by omega)⟩)

theorem short_proof (o : Ty → α) (low : root.order ≤ 2)
    (sm : Small root ⟨k,z,a⟩) (p : NF k z a n) :
    ∃ u, Builds o u k z a ∧ u.height ≤ heightLimit root := by
  obtain ⟨m,g,e⟩ := AF.minimum (NF k z a) id ⟨n,p⟩
  obtain ⟨u,h,rfl⟩ := from_normal o g
  exact ⟨_,h,height_small low sm h (hi := false) ⟨g,e,fun _ => rfl⟩⟩

/-- Keep the first lo edges of a long branch. Shorten everything else. -/
theorem shorten (low : root.order ≤ 2) (sm : Small root ⟨k,z,a⟩)
    (p : Builds o t k z a) (l : lo < t.height) :
    ∃ u, Builds o u k z a ∧ lo < u.height ∧ u.height ≤ lo + heightLimit root := by
  induction lo generalizing k z a t with
  | zero =>
    obtain ⟨u,h,e⟩ := short_proof o low sm p.normal
    exact ⟨_,h,u.positive,by omega⟩
  | succ lo ih =>
    cases p with
    | var => rw [Shape.height] at l; omega
    | neu p =>
      rw [Shape.height] at l
      obtain ⟨u,h,i,j⟩ := ih sm.neu p (by omega)
      exact ⟨_,.neu h,by rw [Shape.height]; omega,by rw [Shape.height]; omega⟩
    | lam p =>
      rw [Shape.height] at l
      obtain ⟨u,h,i,j⟩ := ih sm.lam p (by omega)
      exact ⟨_,.lam h,by rw [Shape.height]; omega,by rw [Shape.height]; omega⟩
    | @app _ _ _ _ _ v w f g e =>
      rw [Shape.height] at l
      obtain ⟨sf,sg⟩ := sm.app low f.normal e
      by_cases d : lo < v.height
      · obtain ⟨u,h,i,j⟩ := ih sf f d
        obtain ⟨r,x,y⟩ := short_proof o low sg g.normal
        exact ⟨_,.app h x e,by rw [Shape.height]; omega,by rw [Shape.height]; omega⟩
      · obtain ⟨u,h,i,j⟩ := ih sg g (by omega)
        obtain ⟨r,x,y⟩ := short_proof o low sf f.normal
        exact ⟨_,.app x h e,by rw [Shape.height]; omega,by rw [Shape.height]; omega⟩

def inhabitedLow (a : Ty) := window (heightLimit a) (goalOf a) 0
def infiniteLow (a : Ty) := window (heightLimit a + heightLimit a) (goalOf a) (heightLimit a)

theorem inhabitedLow_iff (low : root.order ≤ 2) : inhabitedLow root = true ↔ Prov root := by
  constructor
  · intro h
    obtain ⟨t,g,_⟩ := window_sound id h
    exact (language_iff id root).mp ⟨_,g⟩
  · intro p
    obtain ⟨n,h⟩ := p.normal
    obtain ⟨u,g,e⟩ := short_proof id low (small_root root) h
    exact window_complete g u.positive e

theorem infiniteLow_iff (o : Ty → α) (low : root.order ≤ 2) :
    infiniteLow root = true ↔ ¬ Listed (Language o root) := by
  rw [listed_height o low]
  constructor
  · intro h f
    obtain ⟨t,p,i,_⟩ := window_sound o h
    exact Nat.not_lt_of_ge (f t p) i
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro t p
    apply Nat.le_of_not_gt
    intro gt
    obtain ⟨_,u,l,w⟩ := shorten low (small_root root) p gt
    exact no (window_complete u l w)

end Ticket.Boundary
