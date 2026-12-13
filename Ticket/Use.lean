import Ticket.Positions

/-! In a binder-free body every variable occurrence is a position in the
outer list. Keep every occurrence, including repetitions. -/
namespace Ticket.Body
variable {ι : Type} [DecidableEq ι]

def Fits (env l r : List ι) : Prop :=
  ∀ x ∈ l, ∃ y ∈ r, env.idxOf y ≤ env.idxOf x

inductive Use (env : List ι) (ty : ι → Ty) : Ty → List ι → Prop where
  | var {x} : x ∈ env → Use env ty (ty x) [x]
  | app {a b l r} : Use env ty (a ⟶ b) l → Use env ty a r → Fits env l r →
      Use env ty b (l ++ r)

def Covers (env : List ι) (ty : ι → Ty) (a : Ty) :=
  ∃ w, Use env ty a w ∧ env ⊆ w

end Ticket.Body
