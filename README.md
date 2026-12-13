# TLCA 2. Deciding implicational ticket entailment

The program accepts `p → p` and rejects `p → q → p` for atoms p and q.
Lean proves its answer correct on every finite arrow formula, with
no input depth limit. The program returns a Boolean.

- [Mathematical proof and worked example](PROOF.md)
- [Lean decision procedure and correctness theorems](Ticket/Search.lean)
- [Standalone Lean file including the checks](standalone/Standalone.lean)
- [Prior work, the reconstruction issue and the Isabelle repair](research/sources.md)
- [Verification record and limitations](STATE.md)

This verifies a known result. The proof adapts the normal-inhabitant
method of [Vincent Padovani](https://arxiv.org/abs/1106.1875v6).
It uses a finite test on forest readings to decide when to stop a
branch. It makes no claim about extra connectives or time complexity.

## Run locally

Use Lean 4.33.1, pinned in [lean-toolchain](lean-toolchain). Only the
bundled standard library is needed. From this directory the single-file
check is

```sh
lean -DwarningAsError=true standalone/Standalone.lean
```

For a clean modular build, both axiom checks, two kernel replays and
the executable examples, use Python 3.9 or later and the same Lean
installation with its bundled `leanchecker`.

```sh
python3 scripts/verify.py
```

The verifier writes a new directory under `build/` and prints the path.
It regenerates the combined file directly from the modules, checks its
only library import and replays it from an empty kernel environment.
The [checked copy](standalone/Standalone.lean) is a snapshot. Use the
script's generated file after editing the modules.

## Try another formula

Append this snippet to a working copy of the standalone file. Run
`lean` on that copy. The first result should be true and the second false.

```lean
open Ticket
#eval decideTicket ((Ty.atom 0 ⟶ Ty.atom 0 ⟶ Ty.atom 1) ⟶ Ty.atom 0 ⟶ Ty.atom 1)
#eval decideTicket (Ty.atom 0 ⟶ Ty.atom 1 ⟶ Ty.atom 0)
```

The main declarations are

```lean
Ticket.ticket_iff      (a : Ty) : decideTicket a = true ↔ Prov a
Ticket.negative_iff    (a : Ty) : decideTicket a = false ↔ ¬ Prov a
Ticket.combinators_iff (a : Ty) : decideTicket a = true ↔ ∃ t, Has t a
Ticket.decision        (a : Ty) : Decidable (Prov a)
```

The proof uses classical reasoning to show termination. The search
itself computes. Finite table construction can be expensive even for
short inputs. An interrupted run supplies no negative decision.

## Checkpoint scope

This checkpoint includes the decision theorem, executable search, examples
and local verification record. Codex developed the Lean files and prose.
Separate Codex reviewers checked the mathematics and Lean implementation.
The project has had no external peer review. The open follow-up work
covers a faster branch test, a sharp bound on subsequences, minimum
normal proof certificates and finite-state restrictions on normal proofs.
These follow-ups are outside the checked claims in this snapshot.
