import Ticket.SingleInner

/-! A limit of bounded binder histories, at order three.
F takes an older q, then p and q, then a new two-binder body.
The newer q becomes the older q in that body. -/
namespace Ticket.Blocks.Alternating
open Boundary

def p := Ty.atom 0
def q := Ty.atom 1
def r := Ty.atom 2
def T := q ⟶ r
def H := p ⟶ T
def G := q ⟶ H
def D := H ⟶ r
def E := q ⟶ D
def J := p ⟶ E
def F := q ⟶ J
def B := G ⟶ G
def A := F ⟶ B

theorem order : A.order = 3 := rfl

/-- Three separate variable positions, even when their types coincide. -/
theorem feed {a : Ty} {z : Ctx} {n : Nat} (h : NF true z (q ⟶ p ⟶ q ⟶ a) n) :
    NF true (q::p::q::z) a (n+2+1+2+1+2+1) := by
  have x := NF.app h (.neu .var) (.right (Merge.empty _))
  have y := NF.app x (.neu .var) (.right (Merge.empty _))
  have t := NF.app y (.neu .var) (.right (Merge.empty _))
  exact t

theorem base : NF false [q,G] H 5 :=
  .neu (.app .var (.neu .var) (.right (.left .nil)))

theorem iteration (n : Nat) :
    ∃ m, n < m ∧ NF false [q,p,q,G,F] r m := by
  induction n with
  | zero =>
    have f := feed (a := D) (z := [F]) .var
    exact ⟨_,by decide,.neu (.app f base (.both (.left (.left (.right (.left .nil))))))⟩
  | succ n ih =>
    obtain ⟨m,l,h⟩ := ih
    have t : NF false [q,G,F] H (m+1+1) := .lam (.lam h)
    have f := feed (a := D) (z := [F]) .var
    exact ⟨_,by omega,.neu (.app f t (.both (.left (.left (.right (.both .nil))))))⟩

theorem infinite : ¬ Listed (Inhabitant A) := by
  rw [finite_inhabitants]
  rintro ⟨m,h⟩
  obtain ⟨n,l,g⟩ := iteration m
  have b := h _ (.lam (.lam (.lam (.lam (.lam g)))))
  omega

def pos := [A,B,G,H,T,r,p,q]
def neg := [F,J,E,D,G,H,T,r,p,q]

/-- The first bit is true when p tops the stack, the second for neutral
proofs. The two columns break different edges of the same dependency cycle. -/
def score (top mode : Bool) (a : Ty) : Nat :=
  if mode then
    if a = J ∨ a = H then 3
    else if a = E ∨ a = T then 4
    else if a = D then 5
    else if a = r then (if top then 7 else 6)
    else 1
  else
    if a = p ∨ a = q then 2
    else if a = H then (if top then 6 else 4)
    else if a = T then (if top then 5 else 8)
    else if a = r then (if top then 8 else 7)
    else if a = G then 10
    else if a = B then 11
    else 12

def posRule (t : Bool) (a : Ty) : Prop :=
  score t true a < score t false a ∧ score t false a ≤ 12 ∧
    match a with
    | .atom _ => True
    | .arr x y => x ∈ neg ∧ y ∈ pos ∧
        (t = decide (x = p) → score t false y < score t false a)

def negRule (t : Bool) (a : Ty) : Prop :=
  match a with
  | .atom _ => True
  | .arr x y => y ∈ neg ∧ x ∈ pos ∧
      score t true a < score t true y ∧ score t false x < score t true y

instance (t : Bool) (a : Ty) : Decidable (posRule t a) := by
  cases a <;> unfold posRule <;> dsimp only <;> infer_instance
instance (t : Bool) (a : Ty) : Decidable (negRule t a) := by
  cases a <;> unfold negRule <;> dsimp only <;> infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem positive (t : Bool) : ∀ a ∈ pos, posRule t a := by cases t <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem negative (t : Bool) : ∀ a ∈ neg, negRule t a := by cases t <;> decide

end Ticket.Blocks.Alternating
