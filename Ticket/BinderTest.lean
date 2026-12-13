import Ticket.Ascend

/-! A finite filter on binder histories. Read each path from the root,
pushing the domain at a lambda. If it equals the top, one may instead
leave that top unchanged. The saved stack must stay in the finite list W.
The bottom-up state is the set of possible starting stacks. -/
namespace Ticket.Blocks
open Boundary

def push (W us : List Ctx) (a : Ty) : List Ctx :=
  W.filter fun v => decide (a::v ∈ us ∨ v.head? = some a ∧ v ∈ us)

def both (ls rs : List Ctx) := ls.filter (fun v => decide (v ∈ rs))

def stacks (W : List Ctx) : Shape Ty → List Ctx
  | .var _ => W
  | .neu _ t => stacks W t
  | .lam a _ t => push W (stacks W t) a
  | .app _ _ t u => both (stacks W t) (stacks W u)

variable {W : List Ctx} {a b : Ty} {t u : Shape Ty} {v : Ctx} {m : Nat}

theorem stacks_sub (W : List Ctx) (t : Shape Ty) : (stacks W t).Sublist W := by
  induction t with
  | var => exact .refl _
  | neu _ _ ih => exact ih
  | lam => exact List.filter_sublist
  | app _ _ _ _ ih _ => exact List.filter_sublist.trans ih

@[simp] theorem pass_lam : v ∈ stacks W (.lam a b t) ↔ v ∈ W ∧
    (a::v ∈ stacks W t ∨ v.head? = some a ∧ v ∈ stacks W t) := by
  simp only [stacks,push,List.mem_filter,decide_eq_true_eq]

@[simp] theorem pass_app : v ∈ stacks W (.app a b t u) ↔
    v ∈ stacks W t ∧ v ∈ stacks W u := by
  simp only [stacks,both,List.mem_filter,decide_eq_true_eq]

def Slice (W : List Ctx) (a : Ty) (t : Shape Ty) := Language id a t ∧ [] ∈ stacks W t

def tester (W : List Ctx) (b : Nat) : Machine Ty (List Ctx × Nat) where
  var _ := (W,min b 1)
  neu _ x := (x.1,min b (x.2 + 1))
  lam a _ x := (push W x.1 a,min b (x.2 + 1))
  app _ _ x y := (both x.1 y.1,min b (x.2 + y.2 + 1))
  final x := decide ([] ∈ x.1 ∧ x.2 = b)

theorem tester_run (W : List Ctx) (b : Nat) (t : Shape Ty) :
    (tester W b).run t = (stacks W t,min b t.nodes) := by
  induction t <;> simp only [Machine.run,stacks,Shape.nodes, *] <;>
    simp only [tester,Prod.mk.injEq,true_and] <;> omega

def states (W : List Ctx) (b : Nat) :=
  (sublists W).flatMap (fun l => (List.range (b+1)).map fun i => (l,i))

def test (W : List Ctx) (b : Nat) := (tester W b).number (states W b) ([],0)

theorem test_ok (W : List Ctx) (b : Nat) (t : Shape Ty) :
    (test W b).final ((test W b).run t) = true ↔ [] ∈ stacks W t ∧ b ≤ t.nodes := by
  have all (s : Shape Ty) : (tester W b).run s ∈ states W b := by
    rw [tester_run]
    exact List.mem_flatMap.mpr ⟨_,mem_sublists.mpr (stacks_sub _ _),List.mem_map.mpr
      ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_left _ _)),rfl⟩⟩
  change (tester W b).final (decode (states W b) ([],0) ((test W b).run t)) = true ↔ _
  rw [test,Machine.number_run _ _ _ all,tester_run]
  simp only [tester,decide_eq_true_eq]
  apply and_congr_right
  intro _
  omega

def exceeds (W : List Ctx) (a : Ty) (b : Nat) := (test W b).meets id a

theorem exceeds_iff : exceeds W a m = true ↔ ∃ t, Slice W a t ∧ m ≤ t.nodes := by
  simp only [exceeds,Machine.meets_iff,test_ok,Slice,and_assoc]

def included (W : List Ctx) (a : Ty) := !((test W 0).complement.meets id a)

theorem included_iff : included W a = true ↔ ∀ t, Language id a t → [] ∈ stacks W t := by
  simp only [included,Bool.not_eq_true',Machine.inclusion_iff,test_ok,Nat.zero_le,and_true]

end Ticket.Blocks
