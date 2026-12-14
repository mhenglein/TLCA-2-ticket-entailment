import Ticket.Encode
import Ticket.Weights

/-! Compare explicit binary input weights. Each source record has a
tag and three binary identifiers. Atom names are neither unary integers
nor unit-cost symbols in the target weight. -/
namespace Ticket.BV
open Ticket.Complexity

def recordBits : Rule → Nat
  | .inc q i r | .dec q i r | .fork q i r => q.log2 + i.log2 + r.log2 + 5

def inputBits (rs : List Rule) (root leaf : Nat) :=
  (rs.map recordBits).sum + root.log2 + leaf.log2 + 2

theorem name_bound (i j : Nat) (l : 0 < j) (h : j ≤ 2*i+2) :
    j.log2 ≤ i.log2 + 2 := by
  have g := @Nat.lt_log2_self i
  apply Nat.le_of_lt_succ
  rw [Nat.log2_lt (by omega),Nat.pow_succ _ (i.log2+2),Nat.pow_succ _ (i.log2+1)]
  omega

theorem record_bound (f : Rule) : Complexity.bits (code f) + 1 ≤ 4 * recordBits f := by
  have a (q : Nat) := name_bound q (2*q+1) (by omega) (by omega)
  have b (q : Nat) := name_bound q (2*q+2) (by omega) (Nat.le_refl _)
  have z : Nat.log2 0 = 0 := rfl
  cases f with
  | inc q i r | dec q i r | fork q i r =>
    have := a q
    have := a i
    have := b i
    have := a r
    simp only [code,Complexity.bits,recordBits,state,token,mark,z] <;> omega

theorem size_bound (rs : List Rule) (root leaf : Nat) :
    Complexity.bits (target rs root leaf) ≤ 4 * inputBits rs root leaf + 20 := by
  have hs : weight (rs.map code) ≤ 4 * (rs.map recordBits).sum := by
    induction rs with
    | nil => simp
    | cons f rs ih =>
      have := record_bound f
      simp only [List.map_cons,wCons,wTy,List.sum_cons]; omega
  have := name_bound root (2*root+1) (by omega) (by omega)
  have := name_bound leaf (2*leaf+1) (by omega) (by omega)
  have z : Nat.log2 0 = 0 := rfl
  rw [target,(wClose ..).1]
  simp only [environment,pack,stop,state,mark,wCons,wTy,Complexity.bits,inputBits,z]
  omega

theorem exact_order {rs : List Rule} (root leaf : Nat)
    {q i r : Nat} (h : Rule.inc q i r ∈ rs) : (target rs root leaf).order = 3 := by
  have mem : code (.inc q i r) ∈ Boundary.binders (target rs root leaf) := by
    rw [target,(opened ..).1]
    exact .tail _ (.tail _ (.tail _ (List.mem_map.mpr ⟨_,h,rfl⟩)))
  apply Nat.le_antisymm (order _ _ _)
  apply Nat.le_of_not_gt
  intro g
  have := Boundary.binder_low (Nat.le_of_lt_succ g) mem
  simp [code,token,mark,state,Ty.order] at this

end Ticket.BV
