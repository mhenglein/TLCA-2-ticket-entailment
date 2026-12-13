import Ticket.ChainBound

/-! In a largest permitted proof every child is largest at its own
starting stack. Follow the child with more nodes at a binary rule. -/
namespace Ticket.Blocks
open Boundary
variable {W : List Ctx} {a b : Ty} {k : Bool} {s v w z : Ctx} {t : Shape Ty}

theorem push_step (m : v ∈ stacks W (.lam a b t)) (d : Squeeze w v) :
    ∃ u, u ∈ stacks W t ∧ Squeeze (a::w) u ∧
      ∀ r, u ∈ stacks W r → v ∈ stacks W (.lam a b r) := by
  obtain ⟨j,m⟩ := pass_lam.mp m
  rcases m with i|⟨h,i⟩
  · exact ⟨_,i,.keep d,fun _ e => pass_lam.mpr ⟨j,.inl e⟩⟩
  · obtain ⟨q,rfl⟩ := List.head?_eq_some_iff.mp h
    exact ⟨_,i,.share d,fun _ e => pass_lam.mpr ⟨j,.inr ⟨rfl,e⟩⟩⟩

theorem chain (cl : Closed s) (p : Builds id t k z a)
    (f : v ∈ stacks W t) (sub : z.Sublist w) (d : Squeeze w v)
    (ok : (Goal.mk k z a).ok s) (big : MaxAt W v k z a t.nodes) :
    Chain s W t.nodes := by
  induction p generalizing v w with
  | var =>
    exact extend_chain .var f sub d ok big (Nat.lt_succ_self _) (Nat.le_refl _) (empty_chain _ _)
  | @neu z a t p ih =>
    have u : MaxAt W v true z a t.nodes := by
      intro r g e
      exact Nat.le_of_succ_le_succ (big _ (.neu g) e)
    exact extend_chain (.neu p) f sub d ok big (Nat.lt_succ_self _)
      (by simp only [Shape.nodes]; omega) (ih f sub d ⟨ok.1,ok.2⟩ u)
  | @lam z a b t p ih =>
    obtain ⟨v',m,k,lift⟩ := push_step f d
    have u : MaxAt W v' false (a::z) b t.nodes := by
      intro r g e
      exact Nat.le_of_succ_le_succ (big _ (.lam g) (lift _ e))
    obtain ⟨i,j⟩ := cl (a := a) (b := b) ok.2
    have e : (a::z) ⊆ s := List.cons_subset.mpr ⟨i,ok.1⟩
    exact extend_chain (.lam p) f sub d ok big (Nat.lt_succ_self _)
      (by simp only [Shape.nodes]; omega) (ih m (sub.cons_cons a) k ⟨e,j⟩ u)
  | @app a b l r z t u p g e ih jh =>
    obtain ⟨x,y⟩ := pass_app.mp f
    have lz := e.merge.subL
    have rz := e.merge.subR
    have i := List.Subset.trans lz.subset ok.1
    have j := List.Subset.trans rz.subset ok.1
    have k := p.normal.target cl i rfl
    by_cases h : u.nodes ≤ t.nodes
    · have mx : MaxAt W v true l (a ⟶ b) t.nodes := by
        intro s' p' v'
        have c := big _ (.app p' g e) (pass_app.mpr ⟨v',y⟩)
        simp only [Shape.nodes] at c
        omega
      exact extend_chain (.app p g e) f sub d ok big
        (by simp only [Shape.nodes]; omega) (by simp only [Shape.nodes]; omega)
        (ih x (lz.trans sub) d ⟨i,k⟩ mx)
    · have mx : MaxAt W v false r a u.nodes := by
        intro s' g' v'
        have c := big _ (.app p g' e) (pass_app.mpr ⟨x,v'⟩)
        simp only [Shape.nodes] at c
        omega
      exact extend_chain (.app p g e) f sub d ok big
        (by simp only [Shape.nodes]; omega) (by simp only [Shape.nodes]; omega)
        (jh y (rz.trans sub) d ⟨j,(cl k).1⟩ mx)

def cutoff (a : Ty) (W : List Ctx) := 2 ^ cap (alphabet a.subs W) (W.flatMap sublists) []

theorem max_bound (p : Slice W a t) (big : ∀ r, Slice W a r → r.nodes ≤ t.nodes) :
    t.nodes < cutoff a W := by
  obtain ⟨u,m⟩ := p
  obtain ⟨h,r,l,_⟩ := chain a.closed u m (.refl _) .nil ⟨by simp,a.self_mem⟩
    (fun r d k => big r ⟨d,k⟩)
  exact Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) (Nat.le_trans (cap_ge _ _ h) r))

end Ticket.Blocks
