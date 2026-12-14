import Ticket.Ascend

/-! Cut at the newest used variable. Each hole requests a neutral proof.
The holes share older variables by an ordinary cover, with no order test
between holes. Each application that crosses the cut uses the newest
position on the right. -/
namespace Ticket.Pump

variable {s xs ys zs l r z : Ctx} {a b c : Ty} {k i : Bool} {n m h : Nat}

/-- Neutral fillings, their exact joint support, and their total node count. -/
inductive Fill : Ctx → Ctx → Nat → Prop where
  | nil : Fill [] [] 0
  | cons {b xs l r z n m : _} : NF true l b n → Fill xs r m → Merge l r z →
      Fill (b::xs) z (n+m)

theorem Fill.join (p : Fill xs l n) (q : Fill ys r m) (e : Merge l r z) :
    Fill (xs ++ ys) z (n+m) := by
  induction p generalizing z with
  | nil => rw [← e.swap.nilR,Nat.zero_add]; exact q
  | cons p _ d ih =>
    obtain ⟨_,f,g⟩ := d.assoc e
    rw [List.cons_append,Nat.add_assoc]
    exact .cons p (ih f) g

theorem Fill.split (u : Fill (xs ++ ys) z n) :
    ∃ l r j t, Fill xs l j ∧ Fill ys r t ∧ Merge l r z ∧ n = j+t := by
  induction xs generalizing z n with
  | nil => exact ⟨[],z,0,_,.nil,u,(Merge.empty _).swap,(Nat.zero_add _).symm⟩
  | cons x xs ih =>
    cases u with
    | cons p q e =>
      obtain ⟨_,_,_,_,f,g,d,rfl⟩ := ih q
      obtain ⟨_,j,t⟩ := d.swap.assoc e.swap
      exact ⟨_,_,_,_,.cons p f j.swap,g,t.swap,(Nat.add_assoc ..).symm⟩

theorem Fill.closed (u : Fill xs [] n) : xs = [] ∧ n = 0 := by
  cases u with
  | nil => exact ⟨rfl,rfl⟩
  | cons p _ e =>
    obtain ⟨_,i,_⟩ := p.head rfl
    exact False.elim (List.not_mem_nil (e.subL.subset i))

/-- An action either passes a hole through or processes its newest position.
The flag records whether at least one hole was processed. -/
inductive Batch (P : Ty → Ctx → Nat → Prop) : Ctx → Bool → Ctx → Nat → Prop where
  | nil : Batch P [] false [] 0
  | skip {b xs i ys n : _} : Batch P xs i ys n → Batch P (b::xs) i (b::ys) n
  | hit {b xs i ys zs n m : _} : P b ys n → Batch P xs i zs m →
      Batch P (b::xs) true (ys ++ zs) (n+m)

abbrev Rel := Ty → Bool → Ty → Ctx → Nat → Prop

/-- Unfold a single layer. In the lambda case first expose the inner binder,
then process the outer position in a nonempty selection of its holes. -/
inductive Expand (s : Ctx) (P : Rel) : Rel where
  | var {a : _} : Expand s P a true a [] 1
  | neu {a b xs n : _} : P a true b xs n → Expand s P a false b xs (n+1)
  | right {a b c xs n : _} : (c ⟶ b) ∈ s → P a false c xs n →
      Expand s P a true b ((c ⟶ b)::xs) (n+1)
  | both {a b c xs ys n m : _} : (c ⟶ b) ∈ s → P a true (c ⟶ b) xs n →
      P a false c ys m → Expand s P a true b (xs ++ ys) (n+m+1)
  | lam {a b c xs ys n m : _} : P c false b xs n → Batch (P a true) xs true ys m →
      Expand s P a false (c ⟶ b) ys (n+m+1)

/-- Depth is fuel for the layer grammar. Cost counts exactly the NF nodes
outside the holes, including each mode change. -/
def Layer (s : Ctx) : Nat → Rel
  | 0 => fun _ _ _ _ _ => False
  | h+1 => Expand s (Layer s h)

variable {P Q : Rel}

theorem Batch.map {U V : Ty → Ctx → Nat → Prop} (p : Batch U xs i ys n)
    (f : ∀ ⦃b zs m⦄, U b zs m → V b zs m) : Batch V xs i ys n := by
  induction p with
  | nil => exact .nil
  | skip _ ih => exact .skip ih
  | hit u _ ih => exact .hit (f u) ih

theorem Expand.map (p : Expand s P a k b xs n)
    (f : ∀ ⦃a k b xs n⦄, P a k b xs n → Q a k b xs n) : Expand s Q a k b xs n := by
  cases p with
  | var => exact .var
  | neu u => exact .neu (f u)
  | right j u => exact .right j (f u)
  | both j u v => exact .both j (f u) (f v)
  | lam u v => exact .lam (f u) (v.map fun _ _ _ e => f e)

theorem Layer.more (p : Layer s h a k b xs n) (le : h ≤ m) : Layer s m a k b xs n := by
  induction h generalizing m a k b xs n with
  | zero => contradiction
  | succ h ih =>
    cases m with
    | zero => contradiction
    | succ m =>
      rw [Layer] at p ⊢
      exact p.map fun _ _ _ _ _ e => ih e (Nat.le_of_succ_le_succ le)

def front (a : Ty) (i : Bool) (z : Ctx) := if i then a::z else z

theorem Batch.fill {U : Ty → Ctx → Nat → Prop} (p : Batch U xs i ys n)
    (sound : ∀ ⦃b w j z m⦄, U b w j → Fill w z m → NF true (a::z) b (j+m))
    (t : Fill ys z m) : Fill xs (front a i z) (n+m) := by
  induction p generalizing z m with
  | nil => cases t; exact .nil
  | @skip b xs i ys n _ ih =>
    cases t with
    | cons g v e =>
      rw [Nat.add_left_comm]
      cases i
      · exact .cons g (ih v) e
      · exact .cons g (ih v) (.right e)
  | @hit b xs i ys zs n m u _ ih =>
    obtain ⟨_,_,_,_,v,w,d,rfl⟩ := t.split
    rw [Nat.add_add_add_comm]
    cases i
    · exact .cons (sound u v) (ih w) (.left d)
    · exact .cons (sound u v) (ih w) (.both d)

theorem Layer.fill (p : Layer s h a k b xs n) (t : Fill xs z m) :
    NF k (a::z) b (n+m) := by
  induction h generalizing a k b xs n z m with
  | zero => contradiction
  | succ h ih =>
    rw [Layer] at p
    cases p with
    | var => cases t; exact .var
    | neu u => rw [Nat.add_right_comm]; exact .neu (ih u t)
    | right _ u =>
      cases t with
      | cons g v e =>
        rw [Nat.add_right_comm,Nat.add_left_comm]
        exact .app g (ih u v) (.right e)
    | both _ u v =>
      obtain ⟨_,_,_,_,f,g,d,rfl⟩ := t.split
      rw [Nat.add_right_comm,Nat.add_add_add_comm]
      exact .app (ih u f) (ih v g) (.both d)
    | lam u v =>
      rw [Nat.add_right_comm,Nat.add_assoc _ _ m]
      exact .lam (ih u (v.fill (fun _ _ _ _ _ e => ih e) t))

end Ticket.Pump
