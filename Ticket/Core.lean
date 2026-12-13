import Std

/-! The four schemes of TLCA 2. Contexts list the most recent variable first. -/
namespace Ticket

inductive Ty where
  | atom : Nat → Ty
  | arr : Ty → Ty → Ty
  deriving DecidableEq, Repr, BEq, Inhabited

infixr:60 " ⟶ " => Ty.arr
abbrev Ctx := List Ty

inductive Prov : Ty → Prop where
  | i {a} : Prov (a ⟶ a)
  | b {a b c} : Prov ((a ⟶ b) ⟶ (c ⟶ a) ⟶ c ⟶ b)
  | bp {a b c} : Prov ((a ⟶ b) ⟶ (b ⟶ c) ⟶ a ⟶ c)
  | w {a b} : Prov ((a ⟶ a ⟶ b) ⟶ a ⟶ b)
  | mp {a b} : Prov (a ⟶ b) → Prov a → Prov b

inductive Merge : Ctx → Ctx → Ctx → Prop where
  | nil : Merge [] [] []
  | left {l r z a} : Merge l r z → Merge (a :: l) r (a :: z)
  | right {l r z a} : Merge l r z → Merge l (a :: r) (a :: z)
  | both {l r z a} : Merge l r z → Merge (a :: l) (a :: r) (a :: z)

inductive RMerge : Ctx → Ctx → Ctx → Prop where
  | nil : RMerge [] [] []
  | right {l r z a} : Merge l r z → RMerge l (a :: r) (a :: z)
  | both {l r z a} : Merge l r z → RMerge (a :: l) (a :: r) (a :: z)

theorem RMerge.merge {l r z} (h : RMerge l r z) : Merge l r z := by
  cases h with
  | nil => exact .nil
  | right e => exact .right e
  | both e => exact .both e

/-- The flag is true for neutral (variable-headed) proofs, false for all normal proofs.
The final index counts proof nodes, including each change of mode. -/
inductive NF : Bool → Ctx → Ty → Nat → Prop where
  | var {a} : NF true [a] a 1
  | app {a b l r z n m} : NF true l (a ⟶ b) n → NF false r a m →
      RMerge l r z → NF true z b (n + m + 1)
  | neu {l a n} : NF true l a n → NF false l a (n+1)
  | lam {l a b n} : NF false (a :: l) b n → NF false l (a ⟶ b) (n+1)

end Ticket
