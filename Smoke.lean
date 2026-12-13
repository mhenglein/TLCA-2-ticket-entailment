import Ticket

/-! Runtime checks. These calculations provide regression tests only. -/
open Ticket

private def checkBool (label : String) (result expected : Bool) : IO Unit := do
  if result != expected then
    throw (IO.userError s!"{label} gave {result}, expected {expected}")
  IO.println s!"PASS {label} = {result}"
  (← IO.getStdout).flush

def main : IO Unit := do
  let a := Ty.atom 0
  let b := Ty.atom 1
  let c := Ty.atom 2
  checkBool "I" (decideTicket (a ⟶ a)) true
  checkBool "B" (decideTicket ((a ⟶ b) ⟶ (c ⟶ a) ⟶ c ⟶ b)) true
  checkBool "B'" (decideTicket ((a ⟶ b) ⟶ (b ⟶ c) ⟶ a ⟶ c)) true
  checkBool "W" (decideTicket ((a ⟶ a ⟶ b) ⟶ a ⟶ b)) true
  checkBool "atom" (decideTicket a) false
  checkBool "K" (decideTicket (a ⟶ b ⟶ a)) false
  checkBool "C" (decideTicket ((a ⟶ b ⟶ c) ⟶ b ⟶ a ⟶ c)) false
  checkBool "loop" (decideTicket ((a ⟶ a) ⟶ a)) false
  checkBool "shared input" (decideTicket ((a ⟶ a) ⟶ a ⟶ a)) true
  let t := F.node b (.leaf a) (.node b (.leaf c) (.leaf b))
  checkBool "plain needs all leaves" (t.test .plain [b,c]) false
  checkBool "flexible can jump" (t.test .flex [b,c]) true
  checkBool "wrong head" (t.test .flex [c,b]) false
  -- Exercise saturation even when the parallel-leaf shortcut fails.
  checkBool "order separates" (@decide _ (feasible [a,b] [a,b] [[b,a]])) true
  checkBool "contraction prevents separation" (@decide _ (feasible [a] [a,a] [[a]])) false
