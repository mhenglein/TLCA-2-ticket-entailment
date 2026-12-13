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

## Try the decision and certificate procedures

Append the following to a copy of the standalone file, then run Lean on
that copy. The first four results are `true`, `false`, `some 3` and `some 10`.
The table returns `some (true, true)` for the iterator and `none` for
the order-three counterexample. Its first Boolean means inhabited and
the second means infinitely many normal inhabitants.

```lean
open Ticket
#eval decideTicket ((Ty.atom 0 ⟶ Ty.atom 0 ⟶ Ty.atom 1) ⟶ Ty.atom 0 ⟶ Ty.atom 1)
#eval decideTicket (Ty.atom 0 ⟶ Ty.atom 1 ⟶ Ty.atom 0)
#eval (minimumProof (Monitor.iterator 0)).map Cert.nodes
#eval ((Monitor.atLeast 2).synth (Monitor.iterator 0)).map Cert.nodes
#eval Boundary.classify (Monitor.iterator 0)
#eval Boundary.classify Boundary.Counter.A
```

Calls three through five use the same type `(p → p) → p → p`. The shortest
proof uses no applications. Requiring at least two applications raises
the minimum from 3 to 10 rules.

| Need | Use | Lean guarantee |
| --- | --- | --- |
| Yes or no | [decideTicket](../Ticket/Search.lean) | `ticket_iff`, `negative_iff`, `combinators_iff` |
| A smallest normal proof | [minimumProof](../Ticket/Minimum.lean) | `minimumProof_correct`, `minimumProof_none` |
| Check an ordinary proof locally | [verifyCert](../Ticket/Minimum.lean) | `verifyCert_normal`, `verifyCert_sound` |
| A smallest proof satisfying a machine | [M.synth](../Ticket/Constrained.lean) | `Monitor.synth_correct`, `Monitor.verify_sound` |
| Decide a machine constraint | [M.decideConstrained](../Ticket/Constraints.lean) | `Monitor.certificate_iff` |

Each rule costs one node, including the change from neutral to normal.
The minimum concerns normal proof trees. A machine returns a certificate
with state labels. Use `M.verify` to check that certificate.
