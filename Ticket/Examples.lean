import Ticket.Search

/-! Two proof-level examples. The second replays Branden Fitelson's
15-line condensed-detachment certificate in §3 of the companion paper
archived at https://doi.org/10.5281/zenodo.25103088. Each use of a previous
line has fresh implicit type arguments. Lean checks the instantiations. -/
namespace Ticket.Examples

theorem identity (a : Ty) : decideTicket (a ⟶ a) = true := complete .i

/-- A variable cannot simply be left unused. Both hypotheses here are atomic. -/
theorem noDiscard (i j : Nat) :
    decideTicket (.atom i ⟶ .atom j ⟶ .atom i) = false := by
  apply (negative_iff _).mpr
  intro h
  obtain ⟨_,p⟩ := h.normal
  cases p with
  | neu u => obtain ⟨_,e,_⟩ := u.head rfl; cases e
  | lam p =>
    cases p with
    | neu u =>
      obtain ⟨x,e,d⟩ := u.head rfl
      simp at e; subst x; simp [Ty.spine] at d
    | lam p =>
      cases p with
      | neu u =>
        cases u with
        | app f _ m =>
          obtain ⟨x,e,d⟩ := f.head rfl
          have a := m.merge.subL.subset e
          simp at a
          rcases a with rfl|rfl <;> simp [Ty.spine] at d

section
variable {a b c d e : Ty}

private theorem line4 : Prov ((((a ⟶ b) ⟶ c ⟶ b) ⟶ d) ⟶ (c ⟶ a) ⟶ d) :=
  .mp .bp .bp
private theorem line5 : Prov ((a ⟶ ((b ⟶ c) ⟶ d ⟶ c) ⟶ e) ⟶ a ⟶ (d ⟶ b) ⟶ e) :=
  .mp .b line4
private theorem line6 : Prov (((a ⟶ b) ⟶ c) ⟶ (a ⟶ d) ⟶ (d ⟶ b) ⟶ c) :=
  .mp line5 .b
private theorem line7 :
    Prov ((((a ⟶ b) ⟶ (b ⟶ c) ⟶ d) ⟶ e) ⟶ ((a ⟶ c) ⟶ d) ⟶ e) :=
  .mp .bp line6
private theorem line8 : Prov (((a ⟶ b) ⟶ a) ⟶ (a ⟶ b) ⟶ b) :=
  .mp line4 .w
private theorem line9 : Prov ((a ⟶ a ⟶ b) ⟶ ((a ⟶ b) ⟶ b) ⟶ b) :=
  .mp line4 line8
private theorem line10 : Prov (((a ⟶ a) ⟶ b) ⟶ (((a ⟶ a) ⟶ b) ⟶ b) ⟶ b) :=
  .mp line7 line9
private theorem line11 :
    Prov (((a ⟶ a) ⟶ b) ⟶ (b ⟶ c) ⟶ (((a ⟶ a) ⟶ c) ⟶ c) ⟶ c) :=
  .mp line6 line10
private theorem line12 :
    Prov ((a ⟶ b) ⟶ ((a ⟶ b) ⟶ c) ⟶ (((b ⟶ b) ⟶ c) ⟶ c) ⟶ c) :=
  .mp line4 line11
private theorem line13 :
    Prov (((((a ⟶ b) ⟶ c) ⟶ (((b ⟶ b) ⟶ c) ⟶ c) ⟶ c) ⟶ d) ⟶ (a ⟶ b) ⟶ d) :=
  .mp .bp line12
private theorem line14 :
    Prov ((((a ⟶ b) ⟶ c) ⟶ d) ⟶
      ((((a ⟶ b) ⟶ e) ⟶ (((b ⟶ b) ⟶ e) ⟶ e) ⟶ e) ⟶ c) ⟶ d) :=
  .mp .bp line13
theorem line15 :
    Prov ((a ⟶ b) ⟶ ((((a ⟶ b) ⟶ c) ⟶ (((b ⟶ b) ⟶ c) ⟶ c) ⟶ c) ⟶ d) ⟶
      (((b ⟶ b) ⟶ d) ⟶ d) ⟶ d) :=
  .mp line13 line14
end

def Z (a c d : Ty) : Ty :=
  let k := c ⟶ c
  let s := k ⟶ d
  let r := s ⟶ (s ⟶ d) ⟶ d
  k ⟶ (r ⟶ a) ⟶ ((k ⟶ a) ⟶ a) ⟶ a

theorem provZ (a c d : Ty) : Prov (Z a c d) :=
  line15 (a := c) (b := c) (c := d) (d := a)

theorem acceptZ (a c d : Ty) : decideTicket (Z a c d) = true := complete (provZ a c d)

end Ticket.Examples
