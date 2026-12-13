import Ticket.Merge

/-! Discharge every used variable, starting with the newest one.
This is the list version of Padovani's Lemmas 1.8-1.10. -/
namespace Ticket

def close : Ctx → Ty → Ty
  | [], a => a
  | x :: xs, a => close xs (x ⟶ a)

section
variable {a b c : Ty} {l r z : Ctx}

theorem liftArrow (h : Prov (a ⟶ b)) (z : Ctx) :
    Prov (close z a ⟶ close z b) := by
  induction z generalizing a b with
  | nil => exact h
  | cons x z ih => exact ih (Prov.mp .b h)

private theorem orient (m : Merge l r z) : RMerge l r z ∨ RMerge r l z := by
  cases m with
  | nil => exact .inl .nil
  | left h => exact .inr (.right h.swap)
  | right h => exact .inl (.right h)
  | both h => exact .inl (.both h)

private theorem joinRight (m : Merge l r z)
    (ih : ∀ {x y : Ctx} {s t : Ty}, RMerge x y z →
      Prov (close x (s ⟶ t)) → Prov (close y s) → Prov (close z t))
    (f : Prov (close l (a ⟶ b))) (u : Prov (close r (c ⟶ a))) :
    Prov (close z (c ⟶ b)) := by
  rcases orient m with h|h
  · exact ih h (.mp (liftArrow .b _) f) u
  · exact ih h (.mp (liftArrow .bp _) u) f

theorem joinArrow (m : RMerge l r z)
    (f : Prov (close l (a ⟶ b))) (u : Prov (close r a)) :
    Prov (close z b) := by
  induction z generalizing l r a b with
  | nil => cases m; exact .mp f u
  | cons c z ih =>
    cases m with
    | right e => exact joinRight e (fun h => ih h) f u
    | both e =>
      have g : Prov (close _ ((a ⟶ b) ⟶ c ⟶ b)) :=
        Prov.mp (liftArrow .bp _) u
      exact .mp (liftArrow .w z) (joinRight e.swap (fun h => ih h) g f)

theorem NF.sound {k n} (h : NF k z a n) : Prov (close z a) := by
  induction h with
  | var => exact .i
  | app _ _ m ihf ihu => exact joinArrow m ihf ihu
  | neu _ ih | lam _ ih => exact ih

end
inductive CL where
  | i | b | bp | w
  | app : CL → CL → CL
  deriving Repr

inductive Has : CL → Ty → Prop where
  | i {a} : Has .i (a ⟶ a)
  | b {a b c} : Has .b ((a ⟶ b) ⟶ (c ⟶ a) ⟶ c ⟶ b)
  | bp {a b c} : Has .bp ((a ⟶ b) ⟶ (b ⟶ c) ⟶ a ⟶ c)
  | w {a b} : Has .w ((a ⟶ a ⟶ b) ⟶ a ⟶ b)
  | app {s t a b} : Has s (a ⟶ b) → Has t a → Has (.app s t) b

theorem prov_iff_has {a : Ty} : Prov a ↔ ∃ t, Has t a := by
  constructor
  · intro h
    induction h with
    | i => exact ⟨_, .i⟩
    | b => exact ⟨_, .b⟩
    | bp => exact ⟨_, .bp⟩
    | w => exact ⟨_, .w⟩
    | mp _ _ ihf ihu =>
      obtain ⟨_, f⟩ := ihf
      obtain ⟨_, u⟩ := ihu
      exact ⟨_, .app f u⟩
  · rintro ⟨_, h⟩
    induction h with
    | i => exact .i
    | b => exact .b
    | bp => exact .bp
    | w => exact .w
    | app _ _ f u => exact .mp f u

end Ticket
