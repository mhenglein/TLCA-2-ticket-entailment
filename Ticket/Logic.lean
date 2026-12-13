import Ticket.Combinators
import Ticket.Time

/-! A descriptive model of NP. A fixed formula queries a guessed Boolean
relation. All quantifier domains and query addresses are computed solely
from the input and the bound variables by finite list programs. -/
namespace Ticket.Complexity

abbrev Test (X V : Type) := X → (V → Bool) → Prop

inductive FO (V : Type) [Data V] : {X : Type} → [Data X] → Test X V → Prop where
  | pure {X : Type} [Data X] {p : X → Bool} (h : P p) : FO V (fun x _ => p x = true)
  | bit {X : Type} [Data X] {a : X → V} (h : P a) : FO V (fun x g => g (a x) = true)
  | neg {X : Type} [Data X] {R : Test X V} (h : FO V R) : FO V (fun x g => ¬ R x g)
  | disj {X : Type} [Data X] {R S : Test X V} (h : FO V R) (i : FO V S) :
      FO V (fun x g => R x g ∨ S x g)
  | ex {X Y : Type} [Data X] [Data Y] {xs : X → List Y} {R : X → Y → (V → Bool) → Prop}
      (h : P xs) (i : FO V (fun p : X × Y => R p.1 p.2)) :
      FO V (fun x g => ∃ y ∈ xs x, R x y g)

variable {X Y Z V : Type} [Data X] [Data Y] [Data Z] [Data V]

def NP (L : X → Prop) : Prop :=
  ∃ (V : Type) (d : Data V) (R : Test X V),
    @FO V d X _ R ∧ ∀ x, L x ↔ ∃ g, R x g

def coNP (L : X → Prop) := NP (fun x => ¬ L x)

def Reduces (L : X → Prop) (M : Y → Prop) : Prop :=
  ∃ f : X → Y, P f ∧ ∀ x, L x ↔ M (f x)

def Complete (C : {A : Type} → [Data A] → (A → Prop) → Prop) (L : X → Prop) :=
  C L ∧ ∀ (Y : Type) [Data Y] (M : Y → Prop), C M → Reduces M L

theorem Reduces.trans {L : X → Prop} {M : Y → Prop} {N : Z → Prop}
    (h : Reduces L M) (i : Reduces M N) : Reduces L N := by
  obtain ⟨f,p,a⟩ := h
  obtain ⟨g,q,b⟩ := i
  exact ⟨_,q.comp p,fun x => (a x).trans (b _)⟩

theorem Reduces.resources {L : X → Prop} {M : Y → Prop} (h : Reduces L M) :
    ∃ (f : X → Y) (t : Program f) (p : Poly),
      (∀ x, ticks t x + weight (f x) ≤ p.run (weight x)) ∧ ∀ x, L x ↔ M (f x) := by
  obtain ⟨f,q,b⟩ := h
  obtain ⟨t,p,i⟩ := q.bound
  exact ⟨f,t,p,i,b⟩

namespace FO
variable {R S : Test X V}

theorem equiv (h : FO V R) (e : ∀ x g, R x g ↔ S x g) : FO V S :=
  (show R = S by funext x g; exact propext (e x g)) ▸ h

theorem test {p : X → Prop} [DecidablePred p] (h : P (fun x => decide (p x))) :
    FO V (fun x _ => p x) := (pure h).equiv fun _ _ => decide_eq_true_iff

theorem conj (h : FO V R) (i : FO V S) : FO V (fun x g => R x g ∧ S x g) :=
  (neg (disj (neg h) (neg i))).equiv fun _ _ => by simp

theorem imp (h : FO V R) (i : FO V S) : FO V (fun x g => R x g → S x g) :=
  (disj (neg h) i).equiv fun _ _ => by apply Iff.intro <;> grind

theorem all {xs : X → List Y} {T : X → Y → (V → Bool) → Prop}
    (h : P xs) (i : FO V (fun p : X × Y => T p.1 p.2)) :
    FO V (fun x g => ∀ y ∈ xs x, T x y g) :=
  (neg (ex (R := fun x y g => ¬ T x y g) h (neg i))).equiv fun _ _ => by simp

end FO
end Ticket.Complexity
