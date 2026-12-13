import Ticket.Forest

/-! A derivation with an explicit forest. Peeling the newest position
turns precisely the applications using that position into parallel nodes.
The original children are unchanged wherever the position is absent. -/
namespace Ticket

inductive Peel (a : Ty) : F → Ctx → F → Prop where
  | leaf : Peel a (.leaf a) [] .emp
  | left {f g u l r z} : Peel a f l u → Plain g r → Merge l r z →
      Peel a (.par f g) z (.par u g)
  | right {f g v l r z} : Plain f l → Peel a g r v → Merge l r z →
      Peel a (.par f g) z (.par f v)
  | both {f g u v l r z} : Peel a f l u → Peel a g r v → Merge l r z →
      Peel a (.par f g) z (.par u v)
  | nodeR {b f g v l r z} : Plain f l → Peel a g r v → Merge l r z →
      Peel a (.node b f g) z (.par f v)
  | nodeB {b f g u v l r z} : Peel a f l u → Peel a g r v → Merge l r z →
      Peel a (.node b f g) z (.par u v)

theorem Peel.plain {a : Ty} {f g : F} {z : Ctx} (e : Peel a f z g) : Plain g z := by
  induction e with
  | leaf => exact .emp
  | left _ h d ih => exact .par ih h d
  | right h _ d ih | nodeR h _ d ih => exact .par h ih d
  | both _ _ d ih jh | nodeB _ _ d ih jh => exact .par ih jh d

inductive Generated : Bool → Ctx → Ty → Nat → F → Prop where
  | var {a} : Generated true [a] a 1 (.leaf a)
  | app {a b l r z n m f g} : Generated true l (a ⟶ b) n f → Generated false r a m g →
      RMerge l r z → Generated true z b (n+m+1) (.node b f g)
  | neu {z a n f} : Generated true z a n f → Generated false z a (n+1) f
  | lam {z a b n f g} : Generated false (a::z) b n f → Peel a f z g →
      Generated false z (a ⟶ b) (n+1) g

variable {k : Bool} {z : Ctx} {a : Ty} {n : Nat} {f g : F}

theorem Generated.normal (h : Generated k z a n f) : NF k z a n := by
  induction h with
  | var => exact .var
  | app _ _ e ih jh => exact .app ih jh e
  | neu _ ih => exact .neu ih
  | lam _ _ ih => exact .lam ih

theorem Generated.plain (h : Generated k z a n f) : Plain f z := by
  induction h with
  | var => exact .leaf
  | app _ _ e ih jh => exact .node ih jh e
  | neu _ ih => exact ih
  | lam _ d _ => exact d.plain

end Ticket
