import Ticket.Algebra

/-! Derived typing rules for the program algebra. -/
namespace Ticket.Complexity.P
open Boundary Certificate
variable {X Y Z : Type} [Data X] [Data Y] [Data Z]

theorem input : P (fun x : X => x) := ⟨.input⟩

theorem lit {y : Y} : P (fun _ : X => y) := ⟨.lit y⟩

theorem prim {f : X → Y} (h : Op f) : P f := ⟨.prim h⟩

theorem pair {f : X → Y} {g : X → Z} (h : P f) (i : P g) :
    P (fun x => (f x,g x)) := by
  obtain ⟨h⟩ := h
  obtain ⟨i⟩ := i
  exact ⟨.pair h i⟩

theorem comp {g : Y → Z} {f : X → Y} (h : P g) (i : P f) :
    P (fun x => g (f x)) := by
  obtain ⟨h⟩ := h
  obtain ⟨i⟩ := i
  exact ⟨.seq h i⟩

theorem split {f : X → Z} {g : Y → Z} (h : P f) (i : P g) :
    P (Sum.elim f g) := by
  obtain ⟨h⟩ := h
  obtain ⟨i⟩ := i
  exact ⟨.split h i⟩

theorem flat {xs : X → List Y} {f : X → Y → List Z} (h : P xs)
    (i : P (fun p : X × Y => f p.1 p.2)) :
    P (fun x => (xs x).flatMap (f x)) := by
  obtain ⟨h⟩ := h
  obtain ⟨i⟩ := i
  exact ⟨.flat h i⟩

theorem fst {a : X → Y × Z} (h : P a) :
    P (fun x => (a x).1) := comp (prim .fst) h

theorem snd {a : X → Y × Z} (h : P a) :
    P (fun x => (a x).2) := comp (prim .snd) h

theorem inl {a : X → Y} (h : P a) :
    P (fun x => @Sum.inl Y Z (a x)) := comp (prim .inl) h

theorem inr {a : X → Z} (h : P a) :
    P (fun x => @Sum.inr Y Z (a x)) := comp (prim .inr) h

theorem half {a : X → Nat} (h : P a) :
    P (fun x => a x / 2) := comp (prim .half) h

theorem parity {a : X → Nat} (h : P a) :
    P (fun x => a x % 2) := comp (prim .parity) h

theorem len {a : X → List Y} (h : P a) :
    P (fun x => (a x).length) := comp (prim .len) h

theorem range {a : X → Nat} (h : P a) :
    P (fun x => List.range (a x)) := comp (prim .range) h

theorem atom {a : X → Nat} (h : P a) :
    P (fun x => Ty.atom (a x)) := comp (prim .atom) h

theorem order {a : X → Ty} (h : P a) :
    P (fun x => (a x).order) := comp (prim .order) h

theorem subs {a : X → Ty} (h : P a) :
    P (fun x => (a x).subs) := comp (prim .subs) h

theorem spine {a : X → Ty} (h : P a) :
    P (fun x => binders (a x)) := comp (prim .spine) h

theorem finalTy {a : X → Ty} (h : P a) :
    P (fun x => result (a x)) := comp (prim .finalTy) h

theorem number {a : X → Ctx} (h : P a) :
    P (fun x => Certificate.number (a x)) := comp (prim .number) h

theorem mode {a : X → Claim} (h : P a) :
    P (fun x => (a x).k) := comp (prim .mode) h

theorem label {a : X → Claim} (h : P a) :
    P (fun x => (a x).ty) := comp (prim .label) h

theorem newest {a : X → Claim} (h : P a) :
    P (fun x => (a x).top) := comp (prim .newest) h

theorem height {a : X → Claim} (h : P a) :
    P (fun x => (a x).ht) := comp (prim .height) h

theorem eq [DecidableEq Y] {a : X → Y} {b : X → Y} (h : P a) (i : P b) :
    P (fun x => decide (a x = b x)) := comp (prim .eq) (pair h i)

theorem le {a : X → Nat} {b : X → Nat} (h : P a) (i : P b) :
    P (fun x => decide (a x ≤ b x)) := comp (prim .le) (pair h i)

theorem lt {a : X → Nat} {b : X → Nat} (h : P a) (i : P b) :
    P (fun x => decide (a x < b x)) := comp (prim .lt) (pair h i)

theorem add {a : X → Nat} {b : X → Nat} (h : P a) (i : P b) :
    P (fun x => a x + b x) := comp (prim .add) (pair h i)

theorem sub {a : X → Nat} {b : X → Nat} (h : P a) (i : P b) :
    P (fun x => a x - b x) := comp (prim .sub) (pair h i)

theorem mul {a : X → Nat} {b : X → Nat} (h : P a) (i : P b) :
    P (fun x => a x * b x) := comp (prim .mul) (pair h i)

theorem cons {a : X → Y} {b : X → List Y} (h : P a) (i : P b) :
    P (fun x => a x :: b x) := comp (prim .cons) (pair h i)

theorem append {a : X → List Y} {b : X → List Y} (h : P a) (i : P b) :
    P (fun x => a x ++ b x) := comp (prim .append) (pair h i)

theorem index [BEq Y] [LawfulBEq Y] {a : X → List Y} {b : X → Y} (h : P a) (i : P b) :
    P (fun x => (a x).idxOf (b x)) := comp (prim .index) (pair h i)

theorem arr {a : X → Ty} {b : X → Ty} (h : P a) (i : P b) :
    P (fun x => a x ⟶ b x) := comp (prim .arr) (pair h i)

theorem close {a : X → Ctx} {b : X → Ty} (h : P a) (i : P b) :
    P (fun x => Ticket.close (a x) (b x)) := comp (prim .close) (pair h i)

theorem arrows {a : X → Ctx} {b : X → Ty} (h : P a) (i : P b) :
    P (fun x => (a x).foldr Ty.arr (b x)) := comp (prim .arrows) (pair h i)

theorem atD {l : X → List Y} {a : X → Nat} {d : X → Y} (h : P l) (i : P a) (j : P d) :
    P (fun x => ((l x)[a x]?).getD (d x)) := comp (prim .atD) (pair h (pair i j))

theorem row {k : X → Bool} {a : X → Ty} {p : X → Pos} {n : X → Nat}
    (h : P k) (i : P a) (j : P p) (l : P n) :
    P (fun x => Claim.mk (k x) (a x) (p x) (n x) []) :=
  comp (prim .row) (pair h (pair i (pair j l)))

theorem mux {b : X → Bool} {l r : X → Y} (h : P b) (i : P l) (j : P r) :
    P (fun x => if b x then l x else r x) := comp (prim .ite) (pair h (pair i j))

theorem branch {b : X → Prop} [DecidablePred b] {l r : X → Y}
    (h : P (fun x => decide (b x))) (i : P l) (j : P r) :
    P (fun x => if b x then l x else r x) := by
  simpa only [decide_eq_true_eq] using mux h i j

theorem map {xs : X → List Y} {f : X → Y → Z} (h : P xs)
    (i : P (fun p : X × Y => f p.1 p.2)) :
    P (fun x => (xs x).map (f x)) := by
  have e (x : X) (l : List Y) : l.map (f x) = l.flatMap (fun y => [f x y]) := by
    induction l <;> simp_all
  simp only [e]
  exact flat h (cons i lit)

theorem filter {xs : X → List Y} {f : X → Y → Bool} (h : P xs)
    (i : P (fun p : X × Y => f p.1 p.2)) :
    P (fun x => (xs x).filter (f x)) := by
  have e (x : X) (l : List Y) :
      l.filter (f x) = l.flatMap (fun y => if f x y then [y] else []) := by
    induction l with
    | nil => rfl
    | cons y l ih => cases t : f x y <;> simp [t,ih]
  simp only [e]
  exact flat h (mux i (cons (snd input) lit) lit)

theorem maximum {a b : X → Nat} (h : P a) (i : P b) :
    P (fun x => max (a x) (b x)) := by
  have t : (fun x => max (a x) (b x)) = (fun x => if a x ≤ b x then b x else a x) := by
    funext x
    split <;> omega
  rw [t]
  exact branch (le h i) i h

end Ticket.Complexity.P
