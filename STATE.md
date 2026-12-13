# Verification record

Checked locally on 13 December 2026. All formal steps for
[TLCA Problem 2](https://tlca.di.unito.it/opltlca/opltlcasu9.html)
are present. The input is any finite implication tree over numbered atoms.
There is no bound on order, depth, atom count or proof size in the theorem.

`Ticket.ticket_iff` proves that the Boolean answer is true exactly for
derivations from B, B′, I, W and modus ponens. `Ticket.negative_iff`
proves that false rules out every such derivation. `Ticket.combinators_iff`
gives the equivalent statement about simple types of closed terms.
`Ticket.decision` returns Lean's `Decidable (Prov a)` for any input `a`.

## Proof map

All entries are in the `Ticket` namespace.

| Obligation | Checked declarations |
| --- | --- |
| Original logic and exact contexts | [Core](Ticket/Core.lean) defines `Ty`, `Prov`, `RMerge`, `NF` |
| Normal proofs of the schemes | [Basic](Ticket/Basic.lean) proves `normI`, `normB`, `normBp`, `normW` |
| Translation back and combinator types | [Sound](Ticket/Sound.lean) proves `NF.sound` and `prov_iff_has` |
| Normalization of arbitrary derivations | [Normalize](Ticket/Normalize.lean) proves `cut` and `Prov.normal` |
| Replacement by a smaller or equal proof | [Forest](Ticket/Forest.lean) proves `discharge` and `NF.witness` |
| Short subsequences and spare branches | [Fit](Ticket/Fit.lean) proves `weak`, used with [Parts](Ticket/Parts.lean) |
| Almost fullness for forests | [AF](Ticket/AF.lean) proves `AF.inter`, [Minimal](Ticket/Minimal.lean) proves `AF.higman`, [Tree](Ticket/Tree.lean) proves `afForest` |
| Finite decision of the ancestor test | [Read](Ticket/Read.lean) proves `key_eq`, [DecideForest](Ticket/DecideForest.lean) defines `saturate` and `feasible` |
| Finite rules and their inverses | [Rules](Ticket/Rules.lean) proves `Goal.build` and `Goal.breakdown` |
| No infinite allowed branch | [Termination](Ticket/Termination.lean) proves `noPath` and `termination` |
| Total search and the final equivalences | [Search](Ticket/Search.lean) defines `search` and `decideTicket`, proves `search_sound`, `search_complete`, `sound`, `complete` and the public results above |

## Replay and trust

Run `python3 scripts/verify.py` from this directory. The
[verifier](scripts/verify.py) checks the [toolchain pin](lean-toolchain)
and the Lean commit. This [run](checks/version.txt) used Lean 4.33.1,
commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and bundled Std.
There are no third-party proof dependencies. Python orchestrates the
checks. Lean checks the proofs.

- The [clean build](checks/PASS) used a new output directory, with
  warnings treated as errors. The [manifest](checks/sha256.txt) records
  the 24 inputs. The script checked them again after the run.
- The bundled `leanchecker -v Ticket` replayed [all 18 modules](checks/modules.log).
  The [single file](standalone/Standalone.lean) imports only Std. It passed
  [replay with `--fresh`](checks/fresh.log) from an empty environment.
  Both checks use Lean's own kernel. The single file has SHA-256
  `6fbb1750f3b8310092bb8f36618a5da12824f13d6c80f3d14f277e553a974455`.
- [Audit.lean](Audit.lean) checks the schemes, rule and result signatures.
  Its 22 axiom queries matched the [expected output](scripts/axioms.expected)
  in both the [module run](checks/axioms.txt) and the
  [standalone run](checks/standalone-axioms.txt). The final decision
  equivalences depend on exactly `propext`, `Classical.choice` and
  `Quot.sound`. The termination proof uses classical reasoning.
  `NF.sound`, `prov_iff_has` and `Examples.provZ` use no axioms.
  There are no project axioms or admitted proofs.
- [Smoke.lean](Smoke.lean) passed [14 runtime checks](checks/smoke.txt),
  including all four schemes, rejected formulas, order and shared use
  of a hypothesis. The general proof is independent of those tests.

## Scope and review

The [mathematical review](reviews/mathematics.md) and
[Lean review](reviews/lean.md) were separate internal checks by Codex
reviewers. They found no outstanding correctness issue. There has been
no external peer review.

This is a Lean verification of a known theorem, using a variant of
Padovani's proof. See the [mathematical proof](PROOF.md) and
[comparison with the sequent approach](research/sources.md).
No extension to other connectives is claimed. The search can take more
than 30 seconds even on a short formula. A timeout proves nothing.
[Examples](Ticket/Examples.lean) checks Fitelson's positive derivation
of Z and deduces acceptance by completeness. The reconstruction
counterexample and repaired procedure are separate Isabelle work.
I inspected that work without rerunning Isabelle. The Lean proof
requires neither result.
