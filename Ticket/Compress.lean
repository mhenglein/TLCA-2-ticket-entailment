import Ticket.Compile

/-! Only the four fields of an unmarked row matter. Intersect the
polynomial universe of these rows and the charged rows with the book.
No requirements or justifications change under this operation. -/
namespace Ticket.Certificate
open Boundary

def keys (a : Ty) : Book :=
  a.subs.flatMap (fun b => (outer a).flatMap (fun x =>
    (List.range (limit a + 1)).flatMap (fun h =>
      [⟨true,b,x,h,[]⟩,⟨false,b,x,h,[]⟩])))

def budget (a : Ty) :=
  a.subs.length * ((binders a).length * ((limit a + 1) * 2)) +
    limit a * (binders a).length

variable {a : Ty} {q : Claim} {db es : Book} {lo : Nat}

theorem keys_length (a : Ty) : (keys a).length =
    a.subs.length * ((binders a).length * ((limit a + 1) * 2)) := by
  have h : (keys a).length =
      a.subs.length * ((outer a).length * ((List.range (limit a+1)).length * 2)) := by
    unfold keys
    apply flat_length
    intro b
    apply flat_length
    intro x
    apply flat_length
    intro n
    rfl
  simpa only [outer,number_length,List.length_range] using h

theorem in_keys (h : BoundedRow a q) (g : q.need = []) : q ∈ keys a := by
  obtain ⟨k,b,x,t,l⟩ := q
  change l = [] at g
  subst l
  refine List.mem_flatMap.mpr ⟨b,h.1,List.mem_flatMap.mpr ⟨x,h.2.1,
    List.mem_flatMap.mpr ⟨t,List.mem_range.mpr (Nat.lt_succ_of_le h.2.2.1),?_⟩⟩⟩
  cases k <;> simp

theorem compress (p : Packed a q) :
    ∃ db, q ∈ db ∧ db.length ≤ budget a ∧
      ∀ r ∈ db, BoundedRow a r ∧ Step (outer a) db r := by
  obtain ⟨ds,es,i,c,g⟩ := p
  let xs := (keys a ++ es).filter (fun y => decide (y ∈ ds))
  have eq : ds ⊆ xs := by
    intro v j
    obtain ⟨u,_,d⟩ := c _ j
    exact List.mem_filter.mpr
      ⟨List.mem_append.mpr (d.imp_left (in_keys u)),decide_eq_true j⟩
  refine ⟨xs,eq i,?_,?_⟩
  · obtain ⟨_,_,lt,sub⟩ := (c _ i).1
    have b := sub.length_le
    rw [outer,number_length] at b
    apply Nat.le_trans (List.length_filter_le _ _)
    rw [List.length_append,keys_length,budget]
    exact Nat.add_le_add (Nat.le_refl _) (Nat.le_trans g (Nat.mul_le_mul lt b))
  · intro r j
    obtain ⟨h,l,_⟩ := c r (of_decide_eq_true (List.mem_filter.mp j).2)
    exact ⟨h,l.grow eq⟩

theorem check_complete (low : a.order ≤ 2) (h : Boundary.Body id a lo) :
    ∃ db : Book, db.length ≤ budget a ∧ (∀ q ∈ db, BoundedRow a q) ∧
      check a lo db = true := by
  obtain ⟨t,p,i,j⟩ := h
  obtain ⟨x,_,d⟩ := assemble (s := outer a) low p (root_small a)
    (.inr (result_atomic a)) (number_types _) (.refl _) (.refl _)
    (Nat.le_trans (Nat.le_add_right _ _) j)
  obtain ⟨db,m,k,u⟩ := compress d
  exact ⟨db,k,fun r v => (u r v).1,decide_eq_true
    ⟨fun r v => (u r v).2,_,m,rfl,rfl,List.Subset.refl _,i,j⟩⟩

def Certified (a : Ty) (lo : Nat) :=
  ∃ db : Book, db.length ≤ budget a ∧ (∀ q ∈ db, BoundedRow a q) ∧ check a lo db = true

theorem certified_iff (low : a.order ≤ 2) : Certified a lo ↔ Boundary.Body id a lo := by
  constructor
  · rintro ⟨_,_,_,i⟩
    exact check_sound i
  · exact check_complete low

theorem certificates (low : a.order ≤ 2) :
    (Certified a 0 ↔ Prov a) ∧ (Certified a (heightLimit a) ↔ ¬ Listed (Inhabitant a)) := by
  rw [certified_iff low,certified_iff low,projection_finite id]
  exact body_iff id low

end Ticket.Certificate
