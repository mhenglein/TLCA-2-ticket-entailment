# Runtime checks for two slow examples

[Bench.lean](../Bench.lean) runs the two formulas during the clean check.
The [timing comparison](../STATE.md) separates the effect of the short
context rule from a change in the order of trying covers. In the last
change, `splits` tries the right side first. The earlier version tried
the left side first. This changes how soon a Boolean search can stop.

A separate [run](../checks/repeat.txt) checked 2,000 decisions in
about 10.17 seconds on a shared machine. It used 1,000 disjoint triples
of atom identifiers. These are renamings of the same two shapes. They
test repeated execution and give no general performance bound. The
timer runs around both checks together, including formula construction.

To repeat it, after `python3 scripts/verify.py`, save the code below as
`Repeat.lean` in the output directory and run
`LEAN_PATH=. lean -DwarningAsError=true --run Repeat.lean` from there.

```lean
import Ticket.Examples
open Ticket

def main : IO Unit := do
  let start ← IO.monoNanosNow
  for i in [0:1000] do
    let a := Ty.atom (3*i)
    let b := Ty.atom (3*i+1)
    let c := Ty.atom (3*i+2)
    if decideTicket (((a ⟶ b) ⟶ b) ⟶ a ⟶ b) then
      throw (IO.userError s!"reversed application at {i}")
    unless decideTicket (Examples.Z a b c) do
      throw (IO.userError s!"Z at {i}")
  IO.println s!"PASS 1000 distinct pairs, 2000 decisions in {(← IO.monoNanosNow) - start} ns"
```
