import Ticket.Pack

/-! Compile an actual bounded proof into a checked book. Unmarked claims
with the same key are interchangeable. The proof may be much larger. -/
namespace Ticket.Certificate
open Boundary

variable {a b : Ty} {k : Bool} {z : Ctx} {e s : Scope} {x : Pos}
   {t : Shape Ty} {lo : Nat}

theorem root_small (a : Ty) : Small a ⟨false,binders a,result a⟩ := by
  have aux (b : Ty) : result b ∈ b.spine := by
    induction b with
    | atom => exact Ty.mem_spine _
    | arr u v _ ih => exact List.mem_cons_of_mem _ ih
  have nil : binders (result a) = [] := by
    have i := result_atomic a
    cases he : result a with
    | atom => rfl
    | arr => rw [he,Ty.order] at i; omega
  refine ⟨spine_sub a.self_mem (aux a),?_⟩
  simp [nil]

theorem assemble (low : a.order ≤ 2) (p : Builds id t k z b)
    (ok : Small a ⟨k,z,b⟩) (body : k = true ∨ b.order = 0)
    (h : types e = z) (sub : e.Sublist (outer a)) (need : s.Sublist e)
    (ht : t.height ≤ limit a) :
    ∃ x, e.head? = some x ∧ Packed a ⟨k,b,x,t.height,s⟩ := by
  induction p generalizing e s with
  | @var y =>
    match e with
    | [] => contradiction
    | x :: xs =>
      have g := List.cons.inj h
      have eq : xs = [] := by
        have i : types xs = [] := g.2
        simpa [types] using i
      subst xs
      have v := sub.mem List.mem_cons_self
      exact ⟨x,rfl,pack_base ⟨ok.1,v,ht,need.trans sub⟩
        ⟨rfl,g.1.symm,rfl,v,need.subset⟩⟩
  | lam => simp [Ty.order] at body
  | @neu _ y t p ih =>
    rw [Shape.height] at ht
    obtain ⟨x,i,j⟩ := ih ok.neu (.inl rfl) h sub need (by omega)
    exact ⟨x,i,pack_up (l := ⟨true,y,x,t.height,s⟩) ⟨ok.1,sub.mem (List.mem_of_mem_head? (by simp [i])),ht,need.trans sub⟩
      ⟨rfl,rfl,rfl,rfl,rfl,List.Subset.refl _⟩ rfl j⟩
  | @app u v l r w t f fn arg cover ih jh =>
    rw [Shape.height] at ht
    obtain ⟨lf,rg⟩ := ok.app low fn.normal cover
    obtain ⟨l',r',split,hl,hr⟩ := ordered_exists cover h
    obtain ⟨ds,es,il,ir,both,len⟩ := distribute need split
    have ua : u.order = 0 := by
      obtain ⟨y,o,j⟩ := fn.normal.head rfl
      have ord := Nat.le_trans (spine_order j) (binder_low low (lf.context.mem o))
      rw [Ty.order] at ord
      omega
    obtain ⟨x,i,p⟩ := ih lf (.inl rfl) hl (split.sublists.1.trans sub) il (by omega)
    obtain ⟨y,j,q⟩ := jh rg (.inr ua) hr (split.sublists.2.trans sub) ir (by omega)
    obtain ⟨l₁,rfl⟩ := List.head?_eq_some_iff.mp i
    obtain ⟨r₁,rfl⟩ := List.head?_eq_some_iff.mp j
    have le := (newest_iff (descending a) (split.sublists.1.trans sub)
      (split.sublists.2.trans sub)).mpr ⟨_,sub,split⟩
    have m := (split.sublists.2.trans sub).mem List.mem_cons_self
    exact ⟨y,split.newest,pack_join (l := ⟨true,u ⟶ v,x,t.height,ds⟩)
      (r := ⟨false,u,y,f.height,es⟩) ⟨ok.1,m,ht,need.trans sub⟩
      ⟨rfl,rfl,rfl,rfl,le,rfl,rfl,both⟩ len p q⟩

end Ticket.Certificate
