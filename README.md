# TLCA 2. Deciding implicational ticket entailment

[Read the paper (PDF)](paper/ticket-entailment.pdf) · [Edit the LaTeX source](paper/ticket-entailment.tex)

Lean proves that `decideTicket` terminates on every finite arrow formula
and returns true exactly for theorems of B, B′, I, W and modus ponens.
For example, it accepts `p → p` and rejects `p → q → p` for atoms p and q.

This verifies a known theorem. The proof adapts the normal-inhabitant
method of [Vincent Padovani](https://arxiv.org/abs/1106.1875v6).
The follow-up work gives an exact shortcut for short contexts, proves
two sharp bounds and computes smallest normal proofs. A separate theorem
decides whether a finite-state machine accepts any normal proof of a
given type. The same program finds a smallest accepted proof.

- [Mathematical proof with a worked example](PROOF.md)
- [Extensions, sharpness and a family of exact minima](EXTENSIONS.md)
- [Prior work, the reconstruction issue and the Isabelle repair](research/sources.md)
- [Lean theorems, verification record and limitations](STATE.md)
- [Standalone Lean file with the axiom checks](standalone/Standalone.lean)

The [baseline checkpoint](https://github.com/mhenglein/TLCA-2-ticket-entailment/commit/04540ecee6c2f8ad5d10b192b757a22310ac6129)
contains the original decision proof. This edition includes the extensions.
Codex developed and reviewed the files. There has been no
external peer review. No priority claim is made.

## Build the paper

The 12-page paper combines the decision proof and all four extensions.
Its editable source includes the bibliography and all notation. No
external figures or local styles are required. Use Tectonic 0.17.0
from the repository root. Tectonic may fetch standard TeX resources
on the first run.

```sh
mkdir -p build/paper
SOURCE_DATE_EPOCH=1797120000 tectonic --untrusted -Z deterministic-mode --outdir build/paper paper/ticket-entailment.tex
cmp build/paper/ticket-entailment.pdf paper/ticket-entailment.pdf
```

The checked build used Tectonic bundle
`6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c`.
The [paper checksums](checks/paper.sha256) cover the editable source and PDF.
For later revisions, keep both files together on the public default
branch. Rebuild from clean source, inspect the pages and verify the
published files and links after each update.

## Check the Lean proof

Use Lean 4.33.1, pinned in [lean-toolchain](lean-toolchain). Only the
bundled standard library is needed. From this directory run

```sh
lean -DwarningAsError=true standalone/Standalone.lean
```

For a clean build, both axiom checks, two kernel replays and the
executable examples, use Python 3.9 or later and the same Lean
installation with its bundled `leanchecker`.

```sh
python3 scripts/verify.py
```

The verifier prints a new output directory under `build/`. It regenerates
the standalone file from the modules and replays it from an empty kernel
environment. After any source edits, use the freshly generated file.
The proof of termination uses classical reasoning. The search computes
without a depth limit. A timeout gives no decision.

## Try it

Append the following to a copy of the standalone file, then run Lean on
that copy. The results are `true`, `false`, `some 3` and `some 10`.

```lean
open Ticket
#eval decideTicket ((Ty.atom 0 ⟶ Ty.atom 0 ⟶ Ty.atom 1) ⟶ Ty.atom 0 ⟶ Ty.atom 1)
#eval decideTicket (Ty.atom 0 ⟶ Ty.atom 1 ⟶ Ty.atom 0)
#eval (minimumProof (Monitor.iterator 0)).map Cert.nodes
#eval ((Monitor.atLeast 2).synth (Monitor.iterator 0)).map Cert.nodes
```

The last two calls use the same type `(p → p) → p → p`. The shortest
proof uses no applications. Requiring at least two applications raises
the minimum from 3 to 10 rules.

| Need | Use | Lean guarantee |
| --- | --- | --- |
| Yes or no | [decideTicket](Ticket/Search.lean) | `ticket_iff`, `negative_iff`, `combinators_iff` |
| A smallest normal proof | [minimumProof](Ticket/Minimum.lean) | `minimumProof_correct`, `minimumProof_none` |
| Check an ordinary proof locally | [verifyCert](Ticket/Minimum.lean) | `verifyCert_normal`, `verifyCert_sound` |
| A smallest proof satisfying a machine | [M.synth](Ticket/Constrained.lean) | `Monitor.synth_correct`, `Monitor.verify_sound` |
| Decide a machine constraint | [M.decideConstrained](Ticket/Constraints.lean) | `Monitor.certificate_iff` |

Each rule costs one node, including the change from neutral to normal.
The minimum concerns normal proof trees. A machine returns a certificate
with state labels. Use `M.verify` to check that certificate.
