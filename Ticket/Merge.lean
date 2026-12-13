import Ticket.Core

namespace Ticket
variable {l r z w : Ctx} {a b : Ty}

theorem Merge.swap (h : Merge l r z) : Merge r l z := by
  induction h with
  | nil => exact .nil
  | left _ ih => exact .right ih
  | right _ ih => exact .left ih
  | both _ ih => exact .both ih

theorem Merge.subL (h : Merge l r z) : l.Sublist z := by
  induction h with
  | nil => exact .slnil
  | left _ ih | both _ ih => exact ih.cons_cons _
  | right _ ih => exact ih.cons _

theorem Merge.subR (h : Merge l r z) : r.Sublist z := h.swap.subL

theorem Merge.empty (l : Ctx) : Merge l [] l := by
  induction l with
  | nil => exact .nil
  | cons _ _ ih => exact .left ih

theorem Merge.absorb (h : l.Sublist z) : Merge z l z := by
  induction h with
  | slnil => exact .nil
  | cons _ _ ih => exact .left ih
  | cons_cons _ _ ih => exact .both ih

theorem Merge.nilR (h : Merge l [] z) : l = z := by
  induction l generalizing z with
  | nil => cases h; rfl
  | cons _ _ ih => cases h with | left e => rw [ih e]

theorem Merge.union (hl : l.Sublist w) (hr : r.Sublist w) :
    ∃ z, Merge l r z ∧ z.Sublist w := by
  induction hl generalizing r with
  | slnil => cases hr; exact ⟨[], .nil, .slnil⟩
  | cons a _ ih =>
    cases hr with
    | cons _ h =>
      obtain ⟨_, h₁, h₂⟩ := ih h
      exact ⟨_, h₁, h₂.cons _⟩
    | cons_cons _ h =>
      obtain ⟨_, h₁, h₂⟩ := ih h
      exact ⟨_, .right h₁, h₂.cons_cons _⟩
  | cons_cons a _ ih =>
    cases hr with
    | cons _ h =>
      obtain ⟨_, h₁, h₂⟩ := ih h
      exact ⟨_, .left h₁, h₂.cons_cons _⟩
    | cons_cons _ h =>
      obtain ⟨_, h₁, h₂⟩ := ih h
      exact ⟨_, .both h₁, h₂.cons_cons _⟩

theorem Merge.assoc (h : Merge l r z) {u : Ctx} (g : Merge z u w) :
    ∃ t, Merge r u t ∧ Merge l t w := by
  induction g generalizing l r with
  | nil => cases h; exact ⟨_, .nil, .nil⟩
  | right _ ih =>
    obtain ⟨_, p, q⟩ := ih h
    exact ⟨_, .right p, .right q⟩
  | left _ ih =>
    cases h with
    | left e =>
      obtain ⟨_, p, q⟩ := ih e
      exact ⟨_, p, .left q⟩
    | right e =>
      obtain ⟨_, p, q⟩ := ih e
      exact ⟨_, .left p, .right q⟩
    | both e =>
      obtain ⟨_, p, q⟩ := ih e
      exact ⟨_, .left p, .both q⟩
  | both _ ih =>
    cases h with
    | left e =>
      obtain ⟨_, p, q⟩ := ih e
      exact ⟨_, .right p, .both q⟩
    | right e =>
      obtain ⟨_, p, q⟩ := ih e
      exact ⟨_, .both p, .right q⟩
    | both e =>
      obtain ⟨_, p, q⟩ := ih e
      exact ⟨_, .both p, .both q⟩

/-- Enumerate every cover by two sublists. Try assigning a position to
the right first, so early covers leave more hypotheses for the argument.
The remaining choices give it to the function alone or to both sides. -/
def splits : Ctx → List (Ctx × Ctx)
  | [] => [([], [])]
  | a :: z => (splits z).flatMap fun (l,r) => [(l,a::r),(a::l,r),(a::l,a::r)]

theorem mem_splits : (l,r) ∈ splits z ↔ Merge l r z := by
  constructor
  · induction z generalizing l r with
    | nil => simp [splits]; rintro rfl rfl; exact .nil
    | cons a z ih =>
      simp only [splits, List.mem_flatMap, Prod.exists, List.mem_cons, List.not_mem_nil, or_false]
      rintro ⟨x,y,h,e|e|e⟩ <;> cases e
      · exact .right (ih h)
      · exact .left (ih h)
      · exact .both (ih h)
  · intro h
    induction h with
    | nil => simp [splits]
    | left _ ih => exact List.mem_flatMap.mpr ⟨_, ih, by simp⟩
    | right _ ih => exact List.mem_flatMap.mpr ⟨_, ih, by simp⟩
    | both _ ih => exact List.mem_flatMap.mpr ⟨_, ih, by simp⟩

def rsplits : Ctx → List (Ctx × Ctx)
  | [] => [([], [])]
  | a :: z => (splits z).flatMap fun (l,r) => [(l,a::r),(a::l,a::r)]

theorem mem_rsplits : (l,r) ∈ rsplits z ↔ RMerge l r z := by
  constructor
  · cases z with
    | nil => simp [rsplits]; rintro rfl rfl; exact .nil
    | cons a z =>
      simp only [rsplits, List.mem_flatMap, Prod.exists, List.mem_cons, List.not_mem_nil, or_false]
      rintro ⟨x,y,h,e|e⟩ <;> cases e
      · exact .right (mem_splits.mp h)
      · exact .both (mem_splits.mp h)
  · intro h
    cases h with
    | nil => simp [rsplits]
    | right e => exact List.mem_flatMap.mpr ⟨_, mem_splits.mpr e, by simp⟩
    | both e => exact List.mem_flatMap.mpr ⟨_, mem_splits.mpr e, by simp⟩

end Ticket
