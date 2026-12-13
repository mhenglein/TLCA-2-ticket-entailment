import Ticket.Incidence

/-! An actual list program for the ticket type. -/
namespace Ticket.Complexity
open Sat

theorem P.succ {X : Type} [Data X] {f : X → Nat} (h : P f) : P (fun x => (f x).succ) :=
  P.add h (P.lit (y := 1))

macro "list_program" : tactic =>
  `(tactic| repeat' with_reducible first
    | assumption
    | apply P.input
    | apply P.lit
    | apply P.fst
    | apply P.snd
    | apply P.comp countP
    | apply P.comp varsP
    | apply P.mode
    | apply P.newest
    | apply P.height
    | apply P.label
    | apply P.spine
    | apply P.finalTy
    | apply P.len
    | apply P.order
    | apply P.subs
    | apply P.range
    | apply P.number
    | apply P.atom
    | apply P.arr
    | apply P.inl
    | apply P.inr
    | apply P.pair
    | apply P.cons
    | apply P.add
    | apply P.succ
    | apply P.sub
    | apply P.mul
    | apply P.half
    | apply P.parity
    | apply P.maximum
    | apply P.le
    | apply P.lt
    | apply P.eq
    | apply P.row
    | apply P.arrows
    | apply P.close
    | apply P.branch
    | apply P.mux
    | apply P.map
    | apply P.flat
    | apply P.append
    | apply hitsP
    | apply P.index)

def target (s : Instance) :=
  close ((env (vars s) (count s)).map (ty (vars s) (count s) (hits s))) Sat.result

theorem targetP : P target := by
  unfold target env ty oTy fTy gTy rTy gArgs arrowList y1Id zId y0Id gId atomL atomS atomC
  list_program

end Ticket.Complexity
