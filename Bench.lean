import Ticket.Examples

/-! Evaluate the two previously slow inputs using the total search.
This runs the program separately from the proof of the answer for Z. -/
open Ticket

private def timed (label : String) (t : Ty) (expected : Bool) : IO Unit := do
  let start ← IO.monoMsNow
  let actual := decideTicket t
  unless actual == expected do throw (IO.userError s!"{label} gave {actual}")
  IO.println s!"PASS {label} = {actual} in {(← IO.monoMsNow) - start} ms"
  (← IO.getStdout).flush

def main : IO Unit := do
  let a := Ty.atom 0
  let b := Ty.atom 1
  timed "reversed application" (((a ⟶ b) ⟶ b) ⟶ a ⟶ b) false
  timed "Z" (Examples.Z a b (.atom 2)) true
