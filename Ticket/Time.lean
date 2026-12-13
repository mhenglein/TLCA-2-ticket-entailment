import Ticket.Weights

/-! An operational cost for tree programs. Charge copies at inputs and
literals, a cubic allowance per primitive, constant work to link pairs
and branch, and one visit per list cell plus the work of each body.
Concatenating a newly returned list can reuse its owned spine. -/
namespace Ticket.Complexity

inductive Poly where
  | arg
  | lit (n : Nat)
  | add (p q : Poly)
  | mul (p q : Poly)
  | comp (p q : Poly)

def Poly.run : Poly → Nat → Nat
  | .arg, n => n
  | .lit i, _ => i
  | .add p q, n => p.run n + q.run n
  | .mul p q, n => p.run n * q.run n
  | .comp p q, n => p.run (q.run n)

theorem Poly.mono (p : Poly) {m n : Nat} (l : m ≤ n) : p.run m ≤ p.run n := by
  induction p generalizing m n with
  | arg => exact l
  | lit _ => exact .refl
  | add _ _ ih jh => exact Nat.add_le_add (ih l) (jh l)
  | mul _ _ ih jh => exact Nat.mul_le_mul (ih l) (jh l)
  | comp _ _ ih jh => exact ih (jh l)

def cube (n : Nat) := square n * (n+4)

def ticks : {X Y : Type} → [Data X] → [Data Y] → {f : X → Y} → Program f → X → Nat
  | _, _, _, _, _, @Program.input X i, x => @weight X i x + 1
  | _, _, _, _, _, @Program.lit _ Y _ i y, _ => @weight Y i y + 1
  | _, _, _, _, _, @Program.prim X _ i _ _ _, x => cube (@weight X i x)
  | _, _, _, _, _, @Program.pair _ _ _ _ _ _ _ _ l r, x => ticks l x + ticks r x + 1
  | _, _, _, _, _, @Program.seq _ _ _ _ _ _ _ f p q, x => ticks q x + ticks p (f x) + 1
  | _, _, _, _, _, @Program.split _ _ _ _ _ _ _ _ p q, x => Sum.elim (ticks p) (ticks q) x + 1
  | _, _, _, _, _, @Program.flat _ _ _ _ _ _ xs _ p q, x =>
    ticks p x + volume (fun y => ticks q (x,y)) (xs x) + 1

variable {X Y : Type} [Data X] [Data Y] {f : X → Y}

omit [Data X] in
theorem flat_bound (xs : List X) (t : X → Nat) (g : X → List Y)
    (n : Nat) (b : ∀ x ∈ xs, t x + weight (g x) ≤ n) :
    volume t xs + weight (xs.flatMap g) ≤ xs.length * (n+1) := by
  induction xs with
  | nil => simp [volume]
  | cons x xs ih =>
    have i := b x (.head _)
    have j := ih (fun y h => b y (.tail _ h))
    rw [show volume t (x::xs) = t x + 1 + volume t xs by simp [volume],
      List.flatMap_cons,wAppend,List.length_cons,Nat.succ_mul]
    omega

open Poly in
theorem polynomial (p : Program f) :
    ∃ q : Poly, ∀ x, ticks p x + weight (f x) ≤ q.run (weight x) := by
  induction p with
  | input =>
    refine ⟨add (add arg arg) (lit 1),?_⟩
    intro x; rw [ticks]; simp only [run]; omega
  | lit y =>
    refine ⟨lit (weight y + 1 + weight y),?_⟩
    intro x; rw [ticks,run]; exact Nat.le_refl _
  | prim h =>
    let s := mul (add arg (lit 4)) (add (mul (lit 2) arg) (lit 4))
    refine ⟨add (mul s (add arg (lit 4))) s,?_⟩
    intro x; rw [ticks]
    exact Nat.add_le_add (Nat.le_refl _) (h.size x)
  | pair _ _ ih jh =>
    obtain ⟨l,i⟩ := ih
    obtain ⟨r,j⟩ := jh
    refine ⟨add (add l r) (lit 2),?_⟩
    intro x
    have := i x
    have := j x
    rw [ticks,wPair]; simp only [run]; omega
  | @seq _ _ _ _ _ _ g f _ _ ih jh =>
    obtain ⟨l,i⟩ := ih
    obtain ⟨r,j⟩ := jh
    refine ⟨add (add r (comp l r)) (lit 1),?_⟩
    intro x
    have a := j x
    have b := Nat.le_trans (i (f x)) (l.mono (show weight (f x) ≤ r.run (weight x) by omega))
    rw [ticks]; simp only [run]; omega
  | split _ _ ih jh =>
    obtain ⟨l,i⟩ := ih
    obtain ⟨r,j⟩ := jh
    refine ⟨add (add l r) (lit 1),?_⟩
    intro x; rw [ticks]
    cases x with
    | inl x =>
      have := Nat.le_trans (i x) (l.mono (show weight x ≤ weight x + 1 by omega))
      simp only [Sum.elim_inl,wInl,run]; omega
    | inr x =>
      have := Nat.le_trans (j x) (r.mono (show weight x ≤ weight x + 1 by omega))
      simp only [Sum.elim_inr,wInr,run]; omega
  | @flat _ _ _ _ _ _ xs g p t ih jh =>
    obtain ⟨l,i⟩ := ih
    obtain ⟨r,j⟩ := jh
    let inner := comp r (add (add arg l) (lit 1))
    refine ⟨add (add l (mul l (add inner (lit 1)))) (lit 1),?_⟩
    intro x
    have a := i x
    have b : (xs x).length ≤ l.run (weight x) := Nat.le_trans (wLength _) (by omega)
    have c := flat_bound (xs x) (fun y => ticks t (x,y)) (g x) (inner.run (weight x))
      (fun y e => Nat.le_trans (j (x,y)) (r.mono (show weight (x,y) ≤
        weight x + l.run (weight x) + 1 by rw [wPair]; have := wMem e; omega)))
    have := Nat.le_trans c (Nat.mul_le_mul_right _ b)
    rw [ticks]; simp only [run]; omega

theorem P.bound (h : P f) :
    ∃ p : Program f, ∃ q : Poly, ∀ x, ticks p x + weight (f x) ≤ q.run (weight x) := by
  obtain ⟨p⟩ := h
  exact ⟨p, polynomial p⟩

end Ticket.Complexity
