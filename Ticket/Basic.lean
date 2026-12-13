import Ticket.Core

namespace Ticket

/-! Direct normal inhabitants for the four axiom schemes.  These are the
    usual beta-normal forms of I, B, B' and W. -/

theorem normI (a : Ty) : ∃ n, NF false [] (a ⟶ a) n :=
  ⟨3, .lam (.neu .var)⟩

theorem normB (a b c : Ty) : ∃ n, NF false []
    ((a ⟶ b) ⟶ (c ⟶ a) ⟶ c ⟶ b) n := by
  let gx : NF true [c, c ⟶ a] a 4 :=
    .app (.var) (.neu .var) (.right (.left .nil))
  let fgx : NF false [c, c ⟶ a, a ⟶ b] b 8 :=
    .neu (.app (.var) (.neu gx) (.right (.right (.left .nil))))
  exact ⟨11, .lam (.lam (.lam fgx))⟩

theorem normBp (a b c : Ty) : ∃ n, NF false []
    ((a ⟶ b) ⟶ (b ⟶ c) ⟶ a ⟶ c) n := by
  let m : Merge [b ⟶ c] [a ⟶ b] [b ⟶ c, a ⟶ b] :=
    .left (.right .nil)
  let rm : RMerge [b ⟶ c] [a, a ⟶ b] [a, b ⟶ c, a ⟶ b] :=
    .right m
  let fx : NF true [a, a ⟶ b] b 4 :=
    .app (.var) (.neu .var) (.right (.left .nil))
  let gfx : NF false [a, b ⟶ c, a ⟶ b] c 8 :=
    .neu (.app (.var) (.neu fx) rm)
  exact ⟨11, .lam (.lam (.lam gfx))⟩

theorem normW (a b : Ty) : ∃ n, NF false []
    ((a ⟶ a ⟶ b) ⟶ a ⟶ b) n := by
  let hx : NF true [a, a ⟶ a ⟶ b] (a ⟶ b) 4 :=
    .app (.var) (.neu .var) (.right (.left .nil))
  let hxx : NF false [a, a ⟶ a ⟶ b] b 8 :=
    .neu (.app hx (.neu .var) (.both (.left .nil)))
  exact ⟨10, .lam (.lam hxx)⟩

end Ticket
