import Ticket.Constraints

/-! Proof trees with the context, variable identities and merge choices hidden.
Use the identity observation for the monitor alphabet, or a constant for bare rules. -/
namespace Ticket

def Ty.order : Ty → Nat
  | .atom _ => 0
  | .arr a b => max (a.order + 1) b.order

namespace Boundary

inductive Shape (α : Type) where
  | var (a : α)
  | app (a b : α) (l r : Shape α)
  | neu (a : α) (t : Shape α)
  | lam (a b : α) (t : Shape α)
  deriving DecidableEq, Repr

variable {α σ : Type}

inductive Builds (o : Ty → α) : Shape α → Bool → Ctx → Ty → Prop where
  | var {a} : Builds o (.var (o a)) true [a] a
  | app {a b l r z t u} : Builds o t true l (a ⟶ b) → Builds o u false r a →
      RMerge l r z → Builds o (.app (o a) (o b) t u) true z b
  | neu {l a t} : Builds o t true l a → Builds o (.neu (o a) t) false l a
  | lam {l a b t} : Builds o t false (a :: l) b → Builds o (.lam (o a) (o b) t) false l (a ⟶ b)

def Language (o : Ty → α) (a : Ty) (t : Shape α) : Prop := Builds o t false [] a

structure Machine (α σ : Type) where
  var : α → σ
  app : α → α → σ → σ → σ
  neu : α → σ → σ
  lam : α → α → σ → σ
  final : σ → Bool

def Machine.run (M : Machine α σ) : Shape α → σ
  | .var a => M.var a
  | .app a b t u => M.app a b (M.run t) (M.run u)
  | .neu a t => M.neu a (M.run t)
  | .lam a b t => M.lam a b (M.run t)

/-- Only the states reached on trees matter. We give a finite list covering
their range so a machine can use convenient concrete state representations. -/
def Regular (L : Shape α → Prop) : Prop :=
  ∃ (σ : Type) (M : Machine α σ) (ss : List σ),
    (∀ t, M.run t ∈ ss) ∧ ∀ t, L t ↔ M.final (M.run t) = true

def Shape.nodes : Shape α → Nat
  | .var _ => 1
  | .app _ _ t u => t.nodes + u.nodes + 1
  | .neu _ t | .lam _ _ t => t.nodes + 1

variable {o : Ty → α} {k : Bool} {w : Ctx} {a : Ty} {t : Shape α}

theorem Builds.normal (p : Builds o t k w a) : NF k w a t.nodes := by
  induction p with
  | var => exact .var
  | neu _ ih => exact .neu ih
  | lam _ ih => exact .lam ih
  | app _ _ e ih jh => exact .app ih jh e

theorem from_normal (o : Ty → α) {n : Nat} (p : NF k w a n) :
    ∃ t, Builds o t k w a ∧ t.nodes = n := by
  induction p with
  | var => exact ⟨_,.var,rfl⟩
  | neu _ ih => obtain ⟨_,h,rfl⟩ := ih; exact ⟨_,.neu h,rfl⟩
  | lam _ ih => obtain ⟨_,h,rfl⟩ := ih; exact ⟨_,.lam h,rfl⟩
  | app _ _ e ih jh =>
    obtain ⟨_,h,rfl⟩ := ih
    obtain ⟨_,g,rfl⟩ := jh
    exact ⟨_,.app h g e,rfl⟩

theorem language_iff (o : Ty → α) (a : Ty) :
    (∃ t, Language o a t) ↔ Prov a := by
  constructor
  · rintro ⟨t,h⟩
    exact NF.sound (Builds.normal h)
  · intro p
    obtain ⟨_,n⟩ := p.normal
    obtain ⟨t,h,_⟩ := from_normal o n
    exact ⟨t,h⟩

end Boundary
end Ticket
