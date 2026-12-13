import Ticket.Algebra

/-! Polynomial bounds for every instruction, in the stated tree encoding. -/
namespace Ticket.Complexity
open Certificate Boundary

variable {X Y : Type} [Data X] [Data Y]

@[simp] theorem wNat (n : Nat) : weight n = n := rfl
@[simp] theorem wBool (b : Bool) : weight b = 1 := rfl
@[simp] theorem wTy (a : Ty) : weight a = bits a := rfl
@[simp] theorem wClaim (q : Claim) : weight q =
    bits q.ty + (q.top.1 + bits q.top.2 + 1) + q.ht + 4 +
      volume (fun p : Pos => p.1 + bits p.2 + 1) q.need := rfl
@[simp] theorem wPair (x : X) (y : Y) : weight (x,y) = weight x + weight y + 1 := rfl
@[simp] theorem wInl (x : X) : weight (@Sum.inl X Y x) = weight x + 1 := rfl
@[simp] theorem wInr (y : Y) : weight (@Sum.inr X Y y) = weight y + 1 := rfl
theorem wList (l : List X) : weight l = volume weight l := rfl

@[simp] theorem wNil : weight ([] : List X) = 0 := rfl
@[simp] theorem wCons (x : X) (l : List X) : weight (x::l) = weight x + 1 + weight l := by
  simp only [wList, volume, List.map_cons, List.sum_cons]

@[simp] theorem wAppend (l r : List X) : weight (l ++ r) = weight l + weight r := by
  simp only [wList,volume,List.map_append,List.sum_append]

theorem wLength (l : List X) : l.length ≤ weight l := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih => rw [List.length_cons,wCons]; omega

theorem wMem {x : X} {l : List X} (i : x ∈ l) : weight x ≤ weight l := by
  induction l with
  | nil => cases i
  | cons y l ih =>
    rw [wCons]
    rcases List.mem_cons.mp i with h|h
    · subst x; omega
    · have := ih h; omega

theorem wEach {l : List X} {m : Nat} (h : ∀ x ∈ l, weight x ≤ m) :
    weight l ≤ l.length * (m+1) := by
  induction l with
  | nil => simp
  | cons y l ih =>
    have i := h y (.head _)
    have j := ih (fun x u => h x (.tail _ u))
    rw [wCons,List.length_cons,Nat.succ_mul]
    omega

theorem wSubs (a : Ty) : a.subs.length ≤ bits a ∧ ∀ b ∈ a.subs, bits b ≤ bits a := by
  induction a with
  | atom n => simp [bits,Ty.subs]
  | arr a b ih jh =>
    simp only [bits, Ty.subs, List.length_cons, List.length_append]
    constructor
    · omega
    · intro t i
      rcases List.mem_cons.mp i with rfl|i
      · rw [bits]; exact Nat.le_refl _
      · rcases List.mem_append.mp i with i|i
        · have := ih.2 _ i; omega
        · have := jh.2 _ i; omega

theorem wSpine (a : Ty) : a.order ≤ bits a ∧ weight (binders a) + bits (result a) = bits a := by
  induction a with
  | atom => simp [Ty.order,binders,result]
  | arr a b ih jh =>
    simp only [Ty.order,bits,binders,wAppend,wCons,wTy,wNil,result]
    omega

theorem wNumber (z : Ctx) (p : Pos) (i : p ∈ number z) :
    weight p ≤ weight z * 2 + 1 := by
  induction z with
  | nil => cases i
  | cons x z ih =>
    rw [wCons]
    rcases List.mem_cons.mp i with rfl|i
    · rw [wPair,wNat]
      have := wLength z
      omega
    · have := ih i; omega

theorem wClose (z : Ctx) (a : Ty) : bits (close z a) = weight z + bits a ∧
    bits (z.foldr Ty.arr a) = weight z + bits a := by
  induction z generalizing a with
  | nil => simp [close]
  | cons x z ih =>
    rw [close,List.foldr_cons,(ih _).1,bits,bits,(ih _).2,wCons,wTy]
    omega

def square (n : Nat) := (n+4) * (2*n+4)

theorem small_square (n : Nat) : 2*n+4 ≤ square n :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem wProduct (p : X × Y) : weight p = weight p.1 + weight p.2 + 1 := rfl

set_option maxHeartbeats 800000 in
theorem Op.size {f : X → Y} (h : Op f) (x : X) :
    weight (f x) ≤ square (weight x) := by
  cases h with
  | mul =>
    obtain ⟨a,b⟩ := x
    simp only [wPair,wNat,square]
    apply Nat.mul_le_mul <;> omega
  | range =>
    apply Nat.le_trans (wEach (m := x) (fun y i => by
      rw [wNat]; exact Nat.le_of_lt (List.mem_range.mp i)))
    rw [List.length_range,wNat,square]
    apply Nat.mul_le_mul <;> omega
  | subs =>
    apply Nat.le_trans (wEach (m := bits x) (wSubs x).2)
    rw [wTy,square]
    have := (wSubs x).1
    apply Nat.mul_le_mul <;> omega
  | number =>
    apply Nat.le_trans (wEach (wNumber x))
    rw [number_length,square]
    have := wLength x
    apply Nat.mul_le_mul <;> omega
  | index =>
    exact Nat.le_trans List.idxOf_le_length (Nat.le_trans (wLength x.1)
      (Nat.le_trans (by rw [wProduct]; omega) (small_square _)))
  | len => exact Nat.le_trans (wLength _) (Nat.le_trans (by omega) (small_square _))
  | atD =>
    obtain ⟨l,i,y⟩ := x
    apply Nat.le_trans _ (small_square _)
    simp only [wPair]
    cases h : l[i]? with
    | none => change weight y ≤ _; omega
    | some t =>
      have := wMem (List.mem_of_getElem? h)
      change weight t ≤ _
      omega
  | atom =>
    apply Nat.le_trans _ (small_square _)
    simp only [wTy,bits,wNat]
    have := Nat.log2_le_self x
    omega
  | order | spine | finalTy =>
    have := wSpine x
    apply Nat.le_trans _ (small_square _)
    simp only [wTy,wNat]
    omega
  | ite =>
    apply Nat.le_trans _ (small_square _)
    simp only [wProduct,wBool]
    split <;> omega
  | _ =>
    apply Nat.le_trans _ (small_square _)
    simp only [wClaim,wProduct,wTy,wBool,wNat,wInl,wInr,wCons,wAppend,bits,
      (wClose _ _).1,(wClose _ _).2,volume,List.map_nil,List.sum_nil]
    omega

end Ticket.Complexity
