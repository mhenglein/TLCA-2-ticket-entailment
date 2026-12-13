import Ticket.Slice
import Ticket.Boundary

/-! A syntactic fragment. After the initial abstractions, every new
binder has the same domain. Its multiplicity is unrestricted. -/
namespace Ticket.Blocks
open Boundary

def Uniform (B : Ctx) (p : Ty) :=
  ∀ x ∈ p::B, ∀ y ∈ binders x, ∀ r ∈ binders y, r = p

def family (B : Ctx) (p : Ty) := sublists B ++ (sublists B).map (p :: ·)

variable {B v z : Ctx} {p x a b : Ty} {k : Bool} {t : Shape Ty}

theorem inner_mem (h : v.Sublist B) : v ∈ family B p :=
  List.mem_append.mpr (.inl (mem_sublists.mpr h))

theorem inner_push (i : v ∈ family B p) :
    p::v ∈ family B p ∨ v.head? = some p := by
  rcases List.mem_append.mp i with i|i
  · exact .inl (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,i,rfl⟩)))
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp i
    exact .inr rfl

theorem spine_binder (i : (a ⟶ b) ∈ x.spine) : a ∈ binders x := by
  induction x with
  | atom => simp [Ty.spine] at i
  | arr x y _ ih =>
    rw [Ty.spine,List.mem_cons] at i
    rw [binders,List.mem_append]
    rcases i with h|h
    · cases h; exact .inr (.head _)
    · exact .inl (ih h)

def Phase (B : Ctx) (p : Ty) (v : Ctx) (k : Bool) (a : Ty) :=
  k = true ∨ (binders a ++ v).Sublist B ∨ ∀ r ∈ binders a, r = p

theorem passes (uniform : Uniform B p) (h : Builds id t k z a)
    (c : z ⊆ p::B) (i : v ∈ family B p) (m : Phase B p v k a) :
    v ∈ stacks (family B p) t := by
  induction h generalizing v with
  | var => exact i
  | neu _ ih => exact ih c i (.inl rfl)
  | @app a b l r z t u h _ e ih jh =>
    have j := List.Subset.trans e.merge.subL.subset c
    obtain ⟨x,o,d⟩ := h.normal.head rfl
    exact pass_app.mpr ⟨ih j i (.inl rfl),jh (List.Subset.trans e.merge.subR.subset c)
      i (.inr (.inr (uniform x (j o) a (spine_binder d))))⟩
  | @lam z a b t _ ih =>
    apply pass_lam.mpr
    refine ⟨i,?_⟩
    rcases m with h|h|h
    · contradiction
    · simp only [binders,List.append_assoc,List.singleton_append] at h
      have u := (List.sublist_append_right _ _).trans h
      have j : a ∈ B := u.subset (.head _)
      exact .inl (ih (List.cons_subset.mpr ⟨.tail _ j,c⟩) (inner_mem u) (.inr (.inl h)))
    · rw [binders] at h
      have e : a = p := h a (List.mem_append.mpr (.inr (.head _)))
      subst a
      have u : ∀ r ∈ binders b, r = p :=
        fun r k => h r (List.mem_append.mpr (.inl k))
      have l : p::z ⊆ p::B := List.cons_subset.mpr ⟨.head _,c⟩
      rcases inner_push i with j|j
      · exact .inl (ih l j (.inr (.inr u)))
      · exact .inr ⟨j,ih l i (.inr (.inr u))⟩

theorem uniform_included {a p : Ty} (h : Uniform (binders a) p) :
    included (family (binders a) p) a = true :=
  included_iff.mpr (fun _ t => passes h t (by simp) (inner_mem (List.nil_sublist _))
    (.inr (.inl (by simp))))

def single (a p : Ty) := finiteSlice (family (binders a) p) a

theorem single_iff {a p : Ty} (h : Uniform (binders a) p) :
    single a p = true ↔ Listed (Inhabitant a) :=
  included_finite (uniform_included h)

theorem counter_uniform : Uniform (binders Counter.A) Counter.p := by
  simp [Uniform,Counter.A,Counter.F,Counter.G,Counter.p,binders]

theorem beyond_two :
    Counter.A.order = 3 ∧
    (single Counter.A Counter.p = true ↔ Listed (Inhabitant Counter.A)) :=
  ⟨Counter.order_three,single_iff counter_uniform⟩

end Ticket.Blocks
