import Ticket.Slots
import Ticket.Generator

/-! The local verifier as a fixed bounded formula over guessed bits. -/
namespace Ticket.Complexity
open Certificate Boundary

theorem cellsP : P cells := by
  unfold cells budget keys limit heightLimit outer
  list_program

theorem scopeP : P outer := by unfold outer; list_program
theorem limitP : P limit := by unfold limit heightLimit; list_program
theorem threshP : P heightLimit := by unfold heightLimit; list_program

theorem all_rows {a : Ty} {g : Guess} {R : Claim → Prop} :
    (∀ q ∈ readBook a g, R q) ↔
    ∀ c ∈ cells a, g (.inl c) = true → R (readRow a g c) := by
  simp only [readBook,List.forall_mem_map,List.mem_filter,and_imp]

theorem some_row {a : Ty} {g : Guess} {R : Claim → Prop} :
    (∃ q ∈ readBook a g, R q) ↔
    ∃ c ∈ cells a, g (.inl c) = true ∧ R (readRow a g c) := by
  constructor
  · rintro ⟨q,i,h⟩
    obtain ⟨c,j,k,rfl⟩ := readBook_mem.mp i
    exact ⟨c,j,k,h⟩
  · rintro ⟨c,j,k,h⟩
    exact ⟨_,readBook_mem.mpr ⟨c,j,k,rfl⟩,h⟩

section
variable {X V Y : Type} [Data X] [Data V] [Data Y]

theorem FO.equal [DecidableEq Y] {a b : X → Y} (h : P a) (j : P b) :
    FO V (fun x _ => a x = b x) := FO.test (h.eq j)

theorem FO.le {a b : X → Nat} (h : P a) (j : P b) :
    FO V (fun x _ => a x ≤ b x) := FO.test (h.le j)

theorem FO.lt {a b : X → Nat} (h : P a) (j : P b) :
    FO V (fun x _ => a x < b x) := FO.test (h.lt j)

theorem FO.mem [DecidableEq Y] {a : X → Y} {xs : X → List Y} (h : P a) (j : P xs) :
    FO V (fun x _ => a x ∈ xs x) := by
  have k : FO V (fun x g => ∃ y ∈ xs x, (fun _ : V → Bool => y = a x) g) := by
    apply FO.ex j
    exact FO.equal P.input.snd (h.comp P.input.fst)
  exact k.equiv fun _ _ => by simp

end

macro "bounded_formula" : tactic =>
  `(tactic| (repeat' with_reducible first
    | apply FO.all
    | apply FO.ex
    | apply FO.conj
    | apply FO.disj
    | apply FO.imp
    | apply FO.bit
    | apply FO.equal
    | apply FO.mem
    | apply FO.le
    | apply FO.lt
    | apply P.comp cellsP
    | apply P.comp scopeP
    | apply P.comp limitP
    | apply P.comp threshP)
    <;> list_program)

set_option maxHeartbeats 1200000 in
theorem acceptsFO {lo : Ty → Nat} (hl : P lo) :
    FO Address (fun a g => Accepts a (lo a) (readBook a g)) := by
  simp only [Accepts,Certificate.Step,all_rows,some_row,Certificate.Base,Certificate.Up,Certificate.Join,GoalRow,readRow,List.subset_def,
    List.mem_filter,List.mem_append,List.mem_singleton,and_imp]
  bounded_formula
  all_goals exact hl.comp P.input.fst

end Ticket.Complexity
