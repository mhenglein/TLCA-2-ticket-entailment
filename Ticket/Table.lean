import Ticket.Window
import Ticket.Regular

/-! Two tables suffice at each depth. The first lists goals with any proof
in the height budget. The second also enforces the lower threshold. -/
namespace Ticket.Boundary
variable {q p r : Goal} {root a b : Ty} {l z : Ctx} {lo n : Nat} {ps : List Goal}

theorem domain_spine (h : a ∈ domains l b) : ∃ x ∈ l, (a ⟶ b) ∈ x.spine := by
  obtain ⟨t,i,e⟩ := List.mem_filterMap.mp h
  obtain ⟨x,j,d⟩ := List.mem_flatMap.mp i
  cases t with
  | atom => cases e
  | arr u v =>
    by_cases eq : v = b
    · simp [eq] at e
      subst u v
      exact ⟨_,j,d⟩
    · simp [eq] at e

theorem spine_sub (i : a ∈ root.subs) (j : b ∈ a.spine) : b ∈ root.subs := by
  induction a with
  | atom => simp [Ty.spine] at j; rwa [j]
  | arr u v _ ih =>
    rw [Ty.spine,List.mem_cons] at j
    rcases j with rfl|j
    · exact i
    · exact ih (root.closed i).2 j

theorem Small.premise (h : Small root q) (low : root.order ≤ 2)
    (i : ps ∈ rules q) (j : p ∈ ps) : Small root p := by
  obtain ⟨k,z,b⟩ := q
  cases k with
  | false =>
    cases b with
    | atom =>
      simp [rules] at i
      subst ps
      simp at j
      subst p
      exact h.neu
    | arr =>
      simp [rules] at i
      rcases i with rfl|rfl <;> simp at j <;> subst p
      · exact h.lam
      · exact h.neu
  | true =>
    rcases rule_neutral.mp i with ⟨_,rfl⟩|⟨l,r,e,a,d,rfl⟩
    · cases j
    obtain ⟨x,g,f⟩ := domain_spine d
    have left := e.merge.subL.trans h.context
    have mem := left.subset g
    have ty := spine_sub (binder_sub mem) f
    have order := Nat.le_trans (spine_order f) (binder_low low mem)
    rw [Ty.order] at order
    simp at j
    rcases j with rfl|rfl
    · exact ⟨ty,left⟩
    · refine ⟨(root.closed ty).1,?_⟩
      cases a with
      | atom => exact e.merge.subR.trans h.context
      | arr => rw [Ty.order] at order; omega

def passes (lo : Nat) (any tall : List Goal) : List Goal → Bool
  | [] => lo == 0
  | [p] => decide (p ∈ tall)
  | [p,r] => decide ((p ∈ tall ∧ r ∈ any) ∨ (p ∈ any ∧ r ∈ tall))
  | _ => false

def layer (root : Ty) (lo : Nat) (any tall : List Goal) :=
  (pool root).filter fun q => (rules q).any (passes lo any tall)

/-- Reuse the same list when the lower threshold is zero. -/
def rows (root : Ty) : Nat → Nat → List Goal × List Goal
  | 0, _ => ([],[])
  | n+1, lo =>
    let (any,tall) := rows root n (lo-1)
    let next := layer root 0 any any
    (next, if lo = 0 then next else layer root lo any tall)

def Agrees (root : Ty) (n lo : Nat) (xs : List Goal) : Prop :=
  ∀ q, Small root q → (q ∈ xs ↔ window n q lo = true)

theorem layer_iff (low : root.order ≤ 2) {any tall : List Goal}
    (ha : Agrees root n 0 any) (ht : Agrees root n (lo-1) tall) :
    Agrees root (n+1) lo (layer root lo any tall) := by
  intro q sm
  rw [layer,List.mem_filter,and_iff_right sm.mem,window,List.any_eq_true,List.any_eq_true]
  apply exists_congr
  intro ps
  apply and_congr_right
  intro i
  have w {p : Goal} (j : p ∈ ps) : Small root p := sm.premise low i j
  match ps with
  | [] => exact Iff.rfl
  | [p] =>
    change decide (p ∈ tall) = true ↔ _
    rw [decide_eq_true_eq]
    exact ht _ (w List.mem_cons_self)
  | [p,r] =>
    have u := w List.mem_cons_self
    have v := w (List.mem_cons_of_mem _ List.mem_cons_self)
    change decide ((p ∈ tall ∧ r ∈ any) ∨ (p ∈ any ∧ r ∈ tall)) = true ↔
      (window n p (lo-1) && window n r 0 || window n p 0 && window n r (lo-1)) = true
    rw [decide_eq_true_eq,ht _ u,ha _ v,ha _ u,ht _ v,Bool.or_eq_true,
      Bool.and_eq_true,Bool.and_eq_true]
  | _::_::_::_ => exact Iff.rfl

theorem rows_spec (low : root.order ≤ 2) (n lo : Nat) :
    Agrees root n 0 (rows root n lo).1 ∧ Agrees root n lo (rows root n lo).2 := by
  induction n generalizing lo with
  | zero => simp [Agrees,rows,window]
  | succ n ih =>
    obtain ⟨a,t⟩ := ih (lo-1)
    have i := layer_iff (lo := 0) low a a
    rw [rows]
    refine ⟨i,?_⟩
    by_cases h : lo = 0
    · subst lo
      exact i
    · simp only [if_neg h]
      exact layer_iff low a t

def answers (root : Ty) : Bool × Bool :=
  let h := heightLimit root
  let s := rows root (h+h) h
  (decide (goalOf root ∈ s.1), decide (goalOf root ∈ s.2))

theorem answers_iff {α : Type} (o : Ty → α) (low : root.order ≤ 2) :
    ((answers root).1 = true ↔ Prov root) ∧
    ((answers root).2 = true ↔ ¬ Listed (Language o root)) := by
  let h := heightLimit root
  obtain ⟨i,j⟩ := rows_spec low (h+h) h
  simp only [answers,decide_eq_true_eq]
  rw [i _ (small_root root),j _ (small_root root)]
  refine ⟨⟨fun y => ?_,fun p => ?_⟩,infiniteLow_iff o low⟩
  · obtain ⟨_,u,_⟩ := window_sound id y
    exact (language_iff id root).mp ⟨_,u⟩
  · obtain ⟨_,u⟩ := p.normal
    obtain ⟨t,v,b⟩ := short_proof id low (small_root root) u
    exact window_complete v t.positive (Nat.le_trans b (Nat.le_add_right _ _))

/-- Inhabited and infinitely many shapes. Return no verdict above order two. -/
def classify (root : Ty) : Option (Bool × Bool) :=
  if root.order ≤ 2 then some (answers root) else none

theorem classify_spec {α : Type} (o : Ty → α) (root : Ty) :
    match classify root with
    | none => 2 < root.order
    | some (yes,inf) => root.order ≤ 2 ∧ (yes = true ↔ Prov root) ∧
        (inf = true ↔ ¬ Listed (Language o root)) := by
  by_cases h : root.order ≤ 2
  · rw [classify,if_pos h]; exact ⟨h,answers_iff o h⟩
  · rw [classify,if_neg h]; exact Nat.lt_of_not_ge h

end Ticket.Boundary
