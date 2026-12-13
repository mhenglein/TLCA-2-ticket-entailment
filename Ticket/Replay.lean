import Ticket.Generated
import Ticket.Sound

/-! Every explicit discharge supports the same replacement argument
as the existential witness used in the search. -/
namespace Ticket
variable {a : Ty} {f g : F} {z s : Ctx} {k : Bool} {n : Nat}

theorem Peel.lift (p : Peel a f z g) {w : Ctx} (r : Run g w) : Run f (a::w) := by
  induction p generalizing w with
  | leaf => cases r; exact .leaf
  | left _ _ _ ih =>
    cases r with | par u v d => exact .par (ih u) v (.left d)
  | right _ _ _ ih =>
    cases r with | par u v d => exact .par u (ih v) (.right d)
  | both _ _ _ ih jh =>
    cases r with | par u v d => exact .par (ih u) (jh v) (.both d)
  | nodeR _ _ _ ih =>
    cases r with | par u v d => exact .apply u (ih v) (.right d)
  | nodeB _ _ _ ih jh =>
    cases r with | par u v d => exact .apply (ih u) (jh v) (.both d)

theorem Peel.rem (p : Peel a f z g) (i : F.In s f) (v : F.Valid NF n f) :
    Rem NF s n f a z g := by
  have h : F.In s g ∧ F.Valid NF n g := by
    induction p with
    | leaf => exact ⟨trivial,by intro _ _ _ u; cases u⟩
    | left _ _ _ ih =>
      obtain ⟨j,d⟩ := ih i.1 (fun _ _ _ u => v (.pl u))
      exact ⟨⟨j,i.2⟩,validPar d (fun _ _ _ u => v (.pr u))⟩
    | right _ _ _ ih =>
      obtain ⟨j,d⟩ := ih i.2 (fun _ _ _ u => v (.pr u))
      exact ⟨⟨i.1,j⟩,validPar (fun _ _ _ u => v (.pl u)) d⟩
    | both _ _ _ ih jh =>
      obtain ⟨j,d⟩ := ih i.1 (fun _ _ _ u => v (.pl u))
      obtain ⟨l,e⟩ := jh i.2 (fun _ _ _ u => v (.pr u))
      exact ⟨⟨j,l⟩,validPar d e⟩
    | nodeR _ _ _ ih =>
      obtain ⟨j,d⟩ := ih i.2.2 (fun _ _ _ u => v (.nr u))
      exact ⟨⟨i.2.1,j⟩,validPar (fun _ _ _ u => v (.nl u)) d⟩
    | nodeB _ _ _ ih jh =>
      obtain ⟨j,d⟩ := ih i.2.1 (fun _ _ _ u => v (.nl u))
      obtain ⟨l,e⟩ := jh i.2.2 (fun _ _ _ u => v (.nr u))
      exact ⟨⟨j,l⟩,validPar d e⟩
  exact ⟨h.1,h.2,p.plain,p.lift⟩

theorem Generated.witness (h : Generated k z a n f) (hs : Closed s)
    (hz : z ⊆ s) (ha : a ∈ s) : Witness NF s k z a n f := by
  induction h with
  | var =>
    refine ⟨ha,(by intro _ _ _ i; cases i),.leaf,?_⟩
    intro _ r
    cases r
    exact ⟨_,Nat.le_refl _,.var⟩
  | @app a b l r z n m f g p _ e ih jh =>
    have hl := List.Subset.trans e.merge.subL.subset hz
    have ht := p.normal.target hs hl rfl
    have x := ih hl ht
    have y := jh (List.Subset.trans e.merge.subR.subset hz) (hs ht).1
    have v : F.Valid NF (n+m+1) (.node b f g) := by
      intro c u v i
      cases i with
      | nl j => exact x.valid.grow (by omega) j
      | nr j => exact y.valid.grow (by omega) j
      | here =>
        intro _ _ _ l r d
        obtain ⟨_,i,p⟩ := x.realize l
        obtain ⟨_,j,g⟩ := y.realize r
        exact ⟨_,by omega,.app p g d⟩
    refine ⟨⟨ha,x.alphabet,y.alphabet⟩,v,.node x.read y.read e,?_⟩
    intro _ rw
    cases rw with | node i u w d => exact v i u w d
  | neu _ ih =>
    have w := ih hz ha
    refine ⟨w.alphabet,w.valid.grow (by omega),w.read,?_⟩
    intro _ r
    obtain ⟨_,i,p⟩ := w.realize r
    exact ⟨_,Nat.succ_le_succ i,.neu p⟩
  | lam _ d ih =>
    obtain ⟨hx,hy⟩ := hs ha
    have w := ih (List.cons_subset.mpr ⟨hx,hz⟩) hy
    have r := d.rem w.alphabet w.valid
    refine ⟨r.alphabet,r.valid.grow (by omega),r.read,?_⟩
    intro _ t
    obtain ⟨_,i,p⟩ := w.realize (r.lift t)
    exact ⟨_,Nat.succ_le_succ i,.lam p⟩

theorem close_alphabet (z : Ctx) (a : Ty) :
    z ⊆ (close z a).subs ∧ a ∈ (close z a).subs := by
  induction z generalizing a with
  | nil => exact ⟨by simp,Ty.self_mem _⟩
  | cons x z ih =>
    obtain ⟨u,i⟩ := ih (x ⟶ a)
    have g := (close z (x ⟶ a)).closed i
    exact ⟨List.cons_subset.mpr ⟨g.1,u⟩,g.2⟩

theorem Generated.forClosure (h : Generated k z a n f) :
    Witness NF (close z a).subs k z a n f :=
  h.witness (close z a).closed (close_alphabet z a).1 (close_alphabet z a).2

end Ticket
