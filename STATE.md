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

The [baseline checkpoint](https://github.com/mhenglein/TLCA-2-ticket-entailment/commit/04540ecee6c2f8ad5d10b192b757a22310ac6129)
preserves the earlier decision proof. Its 41 files were compared by
Git blob ID with the remote tree. A separate checkout passed the
original checks. That snapshot has 18 modules and 22 axiom queries.
This edition adds the following [extensions](EXTENSIONS.md).
No Lean proof step remains open for the statements below.

The [paper](paper/ticket-entailment.pdf) and [LaTeX source](paper/ticket-entailment.tex)
cover this decision proof and the extensions. The proof files are pinned
at [the Lean revision](https://github.com/mhenglein/TLCA-2-ticket-entailment/commit/24ad406aec6497dcda0e4deb9cc95c831ca65eaa).
For reproduction see the [build commands](README.md).

## Proof map

All entries are in the `Ticket` namespace.

| Obligation | Checked declarations |
| --- | --- |
| Original logic and exact contexts | [Core](Ticket/Core.lean) defines `Ty`, `Prov`, `RMerge`, `NF` |
| Normal proofs of the schemes | [Basic](Ticket/Basic.lean) proves `normI`, `normB`, `normBp`, `normW` |
| Translation back and combinator types | [Sound](Ticket/Sound.lean) proves `NF.sound` and `prov_iff_has` |
| Normalization of arbitrary derivations | [Normalize](Ticket/Normalize.lean) proves `cut` and `Prov.normal` |
| Replacement by a smaller or equal proof | [Forest](Ticket/Forest.lean) proves `discharge` and `NF.witness` |
| Short subsequences and spare branches | [Fit](Ticket/Fit.lean) proves `reducedWeak` and `weak`, used with [Parts](Ticket/Parts.lean) |
| Almost fullness for forests | [AF](Ticket/AF.lean) proves `AF.inter`, [Minimal](Ticket/Minimal.lean) proves `AF.higman`, [Tree](Ticket/Tree.lean) proves `afForest` |
| Finite decision of the ancestor test | [Read](Ticket/Read.lean) proves `key_eq`, [DecideForest](Ticket/DecideForest.lean) defines `saturate` and `feasible` |
| Finite rules and their inverses | [Rules](Ticket/Rules.lean) proves `Goal.build` and `Goal.breakdown` |
| No infinite allowed branch | [Termination](Ticket/Termination.lean) proves `noPath` and `termination` |
| Total search and the final equivalences | [Search](Ticket/Search.lean) defines `search` and `decideTicket`, proves `search_sound`, `search_complete`, `sound`, `complete` and the public results above |

## Extension map

| Result | Checked declarations |
| --- | --- |
| Short-context shortcut | [Short](Ticket/Short.lean) proves `squeezes_iff`, `Plain.squeeze`, `Run.squeeze`, `exactChain`. [DecideForest](Ticket/DecideForest.lean) proves `short_solution` and uses it in `feasible`. |
| Necessary and sufficient reduced tests | [Transfer](Ticket/Transfer.lean) proves `transfer_iff` for fitting inside a target and `solution_domain_iff` for forbidden families closed under subsequences. |
| Two tight length bounds | [Sharp](Ticket/Sharp.lean) proves `Sharp.sharp_profiles`, `Sharp.sharp` and `Sharp.short_limit`. |
| Minimum ordinary proof | [Steps](Ticket/Steps.lean) tracks rule sizes. [Best](Ticket/Best.lean) implements `Cert.check` and `best`. [Minimum](Ticket/Minimum.lean) proves `best_bound`, `verifyCert_normal`, `verifyCert_sound`, `minimumProof_correct` and `minimumProof_none`. |
| State-preserving replacement | [Machine](Ticket/Machine.lean) proves `Monitor.Deriv.witness`. [Transitions](Ticket/Transitions.lean) implements the rule product and proves `Monitor.checked`. |
| Minimum accepted proof | [Constrained](Ticket/Constrained.lean) proves `Monitor.verify_sound`, `Monitor.synth_correct`, `Monitor.decision_iff` and `Monitor.unrestricted`. |
| Acceptance on ordinary certificates | [Constraints](Ticket/Constraints.lean) proves `Monitor.accepts_iff`, `Monitor.certificate_iff` and `Monitor.atLeast_iff`. |
| Exact minimum for each application threshold | [Family](Ticket/Family.lean) proves `Monitor.iterator_minimum` for every atom and every threshold b. The count is 3 for zero, otherwise 3b+4. |

## Replay and trust

Run `python3 scripts/verify.py` from this directory. The
[verifier](scripts/verify.py) checks the [toolchain pin](lean-toolchain)
and the Lean commit. This [run](checks/version.txt) used Lean 4.33.1,
commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and bundled Std.
There are no third-party proof dependencies. Python orchestrates the
checks. Lean checks the proofs.

- The [clean build](checks/PASS) used a new output directory, with
  warnings treated as errors. The [manifest](checks/sha256.txt) records
  the 36 inputs. The script checked them again after the run.
- The bundled `leanchecker -v Ticket` replayed [all 29 modules](checks/modules.log).
  The [single file](standalone/Standalone.lean) imports only Std. It passed
  [replay with `--fresh`](checks/fresh.log) from an empty environment.
  Both checks use Lean's own kernel. The single file has SHA-256
  `8ba1d4d9c71188b97099d8a18341c48f9a1eef56410e5439d67c4a18ab97d8de`.
- [Audit.lean](Audit.lean) checks the schemes, rule and result signatures.
  Its 50 axiom queries matched the [expected output](scripts/axioms.expected)
  in both the [module run](checks/axioms.txt) and the
  [standalone run](checks/standalone-axioms.txt). The decision equivalences,
  minimum search guarantees and both sharpness results depend on exactly
  `propext`, `Classical.choice` and `Quot.sound`. The termination proof uses classical reasoning.
  `NF.sound`, `prov_iff_has` and `Examples.provZ` use no axioms.
  The local certificate soundness results use only `propext` and
  `Quot.sound`. There are no project axioms or admitted proofs.
- [Smoke.lean](Smoke.lean) passed [33 runtime checks](checks/smoke.txt).
  They cover the schemes and rejected formulas, order, sharing, the
  shortcut, direct calls to the general table procedure, minimum sizes,
  invalid certificates and machine constraints. The proof is independent
  of these examples. The four README calls also ran in a standalone copy.

## Retesting the two slow formulas

Both inputs exceeded a 30-second limit in the original [Lean
review](reviews/lean.md). [Bench.lean](Bench.lean) measures elapsed time
inside Lean for the Boolean search with the shortcut. The timer excludes
startup and checks the expected answer. The two letters a and b below
are distinct atoms.

| Formula | Answer | [Shortcut](checks/bench-first.txt) | [Shortcut, rerun](checks/bench-before-order.txt) | [Shortcut and new order](checks/bench.txt) |
| --- | --- | --- | --- | --- |
| `((a → b) → b) → a → b` | false | 1 ms | 0 ms | 1 ms |
| [Fitelson's Z](research/sources.md) | true | 10,012 ms | 14,168 ms | 5 ms |

The first run preceded the two final forest theorems. In the second
and third runs only [Merge](Ticket/Merge.lean) differs among the 36
inputs. For a tail position the old order tried the function, then
the argument, then both. Now it tries the argument first. The same
covers remain available by `mem_splits` and `mem_rsplits`. A successful
Boolean search can stop at its first proof. The minimum search still
compares all candidates.

These are individual elapsed times on a shared machine. A zero means
the two timer readings were in the same millisecond. A timeout proves
nothing, and these times give no general speed guarantee. A separate
[repeat test](research/benchmarks.md) checked 1,000 pairs of distinct
atom instances.
[Examples](Ticket/Examples.lean) also checks Fitelson's positive Hilbert
derivation of Z and obtains acceptance by completeness, independently
of timing.

## Scope and review

The [mathematics review](reviews/mathematics.md) and [Lean review](reviews/lean.md)
cover the original decision proof. Separate internal Codex reviewers
also [examined the extensions](reviews/extensions.md). There has been no
external peer review.

This is a Lean verification of a known theorem, using a variant of
Padovani's proof. See the [mathematical proof](PROOF.md) and
[comparison with the sequent approach](research/sources.md). The
counterexample to synchronized reconstruction and the repaired procedure
are separate Isabelle work. I inspected that work without rerunning
Isabelle. The Lean proof requires neither result.

The additional theorems are about forests and normal proofs of arrow
formulas. A proof node means one normal-calculus rule, including a mode
change. Machine transitions see the rule, types and child states. The
results do not cover arbitrary tests on contexts, minimum combinator
size, extra connectives or general complexity bounds.
