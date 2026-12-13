import Ticket.Compress

/-! A closed algebra of finite data and list programs. Counters are unary.
Only type atoms have binary identifiers. There is no instruction turning
a binary identifier into a counter. -/
namespace Ticket.Complexity

open Boundary Certificate

class inductive Data : Type → Type 1 where
  | nat : Data Nat
  | bool : Data Bool
  | ty : Data Ty
  | claim : Data Claim
  | prod {A B : Type} : Data A → Data B → Data (A × B)
  | sum {A B : Type} : Data A → Data B → Data (Sum A B)
  | list {A : Type} : Data A → Data (List A)

attribute [instance] Data.nat Data.bool Data.ty Data.claim
instance {A B : Type} [a : Data A] [b : Data B] : Data (A × B) := .prod a b
instance {A B : Type} [a : Data A] [b : Data B] : Data (Sum A B) := .sum a b
instance {A : Type} [a : Data A] : Data (List A) := .list a

def bits : Ty → Nat
  | .atom n => n.log2 + 2
  | .arr a b => bits a + bits b + 1

def volume {A : Type} (w : A → Nat) (xs : List A) :=
  (xs.map (fun x => w x + 1)).sum

def weight : {A : Type} → [Data A] → A → Nat
  | _, .nat, n => n
  | _, .bool, _ => 1
  | _, .ty, a => bits a
  | _, .claim, q => bits q.ty + (q.top.1 + bits q.top.2 + 1) + q.ht + 4 +
      volume (fun p : Pos => p.1 + bits p.2 + 1) q.need
  | _, .prod a b, x => @weight _ a x.1 + @weight _ b x.2 + 1
  | _, .sum a b, x => Sum.elim (@weight _ a) (@weight _ b) x + 1
  | _, .list a, xs => volume (@weight _ a) xs

/-- The instruction set is closed. Equality denotes structural comparison.
The result of an instruction depends only on its displayed operands. -/
inductive Op : {A B : Type} → [Data A] → [Data B] → (A → B) → Prop where
  | fst {A B : Type} [Data A] [Data B] : Op (@Prod.fst A B)
  | snd {A B : Type} [Data A] [Data B] : Op (@Prod.snd A B)
  | inl {A B : Type} [Data A] [Data B] : Op (@Sum.inl A B)
  | inr {A B : Type} [Data A] [Data B] : Op (@Sum.inr A B)
  | eq {A : Type} [Data A] [DecidableEq A] :
      Op (fun p : A × A => decide (p.1 = p.2))
  | ite {A : Type} [Data A] :
      Op (fun p : Bool × A × A => if p.1 then p.2.1 else p.2.2)
  | le : Op (fun p : Nat × Nat => decide (p.1 ≤ p.2))
  | lt : Op (fun p : Nat × Nat => decide (p.1 < p.2))
  | add : Op (fun p : Nat × Nat => p.1 + p.2)
  | sub : Op (fun p : Nat × Nat => p.1 - p.2)
  | mul : Op (fun p : Nat × Nat => p.1 * p.2)
  | half : Op (fun n : Nat => n / 2)
  | parity : Op (fun n : Nat => n % 2)
  | len {A : Type} [Data A] : Op (@List.length A)
  | range : Op List.range
  | cons {A : Type} [Data A] : Op (fun p : A × List A => p.1 :: p.2)
  | append {A : Type} [Data A] : Op (fun p : List A × List A => p.1 ++ p.2)
  | atD {A : Type} [Data A] :
      Op (fun p : List A × Nat × A => (p.1[p.2.1]?).getD p.2.2)
  | index {A : Type} [Data A] [BEq A] [LawfulBEq A] :
      Op (fun p : List A × A => p.1.idxOf p.2)
  | atom : Op Ty.atom
  | arr : Op (fun p : Ty × Ty => p.1 ⟶ p.2)
  | order : Op Ty.order
  | subs : Op Ty.subs
  | spine : Op binders
  | finalTy : Op result
  | number : Op Certificate.number
  | close : Op (fun p : Ctx × Ty => Ticket.close p.1 p.2)
  | arrows : Op (fun p : Ctx × Ty => p.1.foldr Ty.arr p.2)
  | row : Op (fun p : Bool × Ty × Pos × Nat =>
      Claim.mk p.1 p.2.1 p.2.2.1 p.2.2.2 [])
  | mode : Op Claim.k
  | label : Op Claim.ty
  | newest : Op Claim.top
  | height : Op Claim.ht

/-- Bounded iteration always reads a previously computed list. The body
sees the original input and a single element, never an accumulator. -/
inductive Program : {A B : Type} → [Data A] → [Data B] → (A → B) → Type 1 where
  | input {A : Type} [Data A] : Program (fun x : A => x)
  | lit {A B : Type} [Data A] [Data B] (y : B) : Program (fun _ : A => y)
  | prim {A B : Type} [Data A] [Data B] {f : A → B} : Op f → Program f
  | pair {A B C : Type} [Data A] [Data B] [Data C] {f : A → B} {g : A → C} :
      Program f → Program g → Program (fun x => (f x, g x))
  | seq {A B C : Type} [Data A] [Data B] [Data C] {g : B → C} {f : A → B} :
      Program g → Program f → Program (fun x => g (f x))
  | split {A B C : Type} [Data A] [Data B] [Data C] {f : A → C} {g : B → C} :
      Program f → Program g → Program (Sum.elim f g)
  | flat {A B C : Type} [Data A] [Data B] [Data C]
      {xs : A → List B} {f : A → B → List C} :
      Program xs → Program (fun p : A × B => f p.1 p.2) →
      Program (fun x => (xs x).flatMap (f x))

def P {A B : Type} [Data A] [Data B] (f : A → B) := Nonempty (Program f)

end Ticket.Complexity
