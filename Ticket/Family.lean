import Ticket.Constraints

/-! A family with a fixed type and an unbounded minimum as the
application threshold increases. -/
namespace Ticket.Monitor

def iterator (p : Nat) : Ty :=
  let f := Ty.atom p ⟶ Ty.atom p
  f ⟶ f

variable {b p n : Nat} {k : Bool} {z : Ctx} {a : Ty} {i : Fin (b+1)}

/-- One application contributes its own node, an argument variable and
a change of mode. There may also be abstraction nodes. -/
theorem cost (u : (atLeast b).Deriv k z a i n) :
    3 * i.val + (if k then 1 else 2) ≤ n := by
  induction u with
  | var => simp [atLeast]
  | neu _ h => simp [atLeast] at * <;> omega
  | lam _ h => simp [atLeast] at * <;> omega
  | app _ _ _ l r => simp [atLeast] at * <;> omega

theorem iterator_cost (h : (atLeast b).Accepts (iterator p) n) :
    (if b = 0 then 3 else 3*b+4) ≤ n := by
  obtain ⟨i,f,t⟩ := h
  have e : i.val = b := by simpa [atLeast] using f
  unfold iterator at t
  cases t with
  | neu u => obtain ⟨_,m,_⟩ := u.forget.head rfl; cases m
  | lam u =>
    cases u with
    | lam v =>
      have l := cost v
      simp [atLeast] at e l
      split <;> omega
    | neu v =>
      cases v with
      | var => simp [atLeast] at e; split <;> omega
      | app fn _ r =>
        obtain ⟨x,m,w⟩ := fn.forget.head rfl
        have g := r.merge.subL.subset m
        simp only [List.mem_singleton] at g
        subst x
        simp [Ty.spine] at w

/-- The body f^(n+1) x. The first application uses distinct inputs.
Each further application shares f across both children. -/
private theorem iterate_body (p b n : Nat) :
    ∃ i : Fin (b+1), i.val = min b (n+1) ∧
      (atLeast b).Deriv false [.atom p, .atom p ⟶ .atom p] (.atom p) i (3*(n+1)+2) := by
  induction n with
  | zero =>
    refine ⟨_,?_,.neu (.app (n := 1) (m := 2) .var (.neu .var) (.right (.left .nil)))⟩
    rfl
  | succ n ih =>
    obtain ⟨i,e,u⟩ := ih
    rw [show 3 * (n.succ + 1) + 2 = (1 + (3 * (n+1) + 2) + 1) + 1 by omega]
    refine ⟨_,?_,.neu (.app .var u (.right (.both .nil)))⟩
    simp only [atLeast]
    omega

theorem iterator_attained (p b : Nat) :
    (atLeast b).Accepts (iterator p) (if b = 0 then 3 else 3*b+4) := by
  cases b with
  | zero =>
    refine ⟨_,?_,.lam (.neu .var)⟩
    rfl
  | succ b =>
    obtain ⟨i,e,u⟩ := iterate_body p (b+1) b
    rw [if_neg (Nat.succ_ne_zero _)]
    refine ⟨_,?_,.lam (.lam u)⟩
    simpa [atLeast] using e

theorem iterator_minimum (p b : Nat) :
    ∃ c, (atLeast b).synth (iterator p) = some c ∧
      c.nodes = (if b = 0 then 3 else 3*b+4) := by
  obtain ⟨c,e,h⟩ := synth_bound (iterator_attained p b)
  have l := iterator_cost (verify_sound (synth_correct e).1)
  exact ⟨c,e,Nat.le_antisymm h l⟩

end Ticket.Monitor
