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
The [previous edition](https://github.com/mhenglein/TLCA-2-ticket-entailment/tree/123efd40060c7df475804be02db4725c14004b09) adds sharp forest bounds and minimum search with monitors.
This edition adds typed examples, a regularity boundary, a decision on
normal inhabitants at low order and checked bounds. Theorem 13 is a
mathematical complexity argument with some supporting Lean lemmas.

The [paper](paper/ticket-entailment.pdf) and [LaTeX source](paper/ticket-entailment.tex)
cover this decision proof and the extensions. The proof files are pinned
at [the Lean revision](https://github.com/mhenglein/TLCA-2-ticket-entailment/commit/3f8aeb1b537eee2a2f205901ad9c740c7576924d).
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

## Boundary and finiteness

All the following files use the namespace `Ticket.Boundary`, except the forest developments.

| Result | What to check |
| --- | --- |
| Typed examples | [Generated](Ticket/Generated.lean) records rule choices and discharge. [Replay](Ticket/Replay.lean) proves `Generated.forClosure` for the search witness relation. [TypedSharp](Ticket/TypedSharp.lean) supplies the rigid chain. [TypedWitness](Ticket/TypedWitness.lean) proves `all_sizes`, `least_order` and the exact label statement `exact_two`. |
| Observations and machines | [Shapes](Ticket/Shapes.lean) defines `Language` and `Regular`. [Intersection](Ticket/Intersection.lean) proves `Machine.meets_iff`, `Machine.inclusion_iff` and `Machine.minimum`. |
| Two versus three | [Small](Ticket/Small.lean) and [Regular](Ticket/Regular.lean) construct the finite recognizer. [Nonregular](Ticket/Nonregular.lean) proves `Counter.family_valid_iff`. [Boundary](Ticket/Boundary.lean) proves `order_boundary` for any observation. |
| Height and finiteness | [Height](Ticket/Height.lean) proves `extreme_height` and `bounded_height`. [Finiteness](Ticket/Finiteness.lean) proves `listed_height` at low order and `finite_semidecision` at every order. [Window](Ticket/Window.lean) proves `shorten` and `infiniteLow_iff`. |
| Executable decision | [Table](Ticket/Table.lean) proves `classify_spec`. Above order two it returns `none`. [Inhabitants](Ticket/Inhabitants.lean) proves `projection_finite` and `classify_inhabitants` for terms with de Bruijn levels. |
| Complexity inputs | [Cost](Ticket/Cost.lean) counts rule instances. [Outer](Ticket/Outer.lean) proves `body_iff` after adding missing outer abstractions. [Positions](Ticket/Positions.lean) proves `newest_iff`, `Has.binderFree`, `Reach.valid` and `plug`. |

In the paper, Sections 16 and 17 give the polynomial certificate and
3-SAT reduction. Neither the full certificate proof nor the reduction
is formalized. The [separate test](scripts/check_reduction.py) uses
exact supports and checks reachable cycles among productive goals.
It agreed with exhaustive truth tables on [1,804 small formulas](checks/reduction.txt).
It tests both variants for each input. This is independent of the Lean build.

## Replay and trust

Run `python3 scripts/verify.py` from this directory. The
[verifier](scripts/verify.py) checks the [toolchain pin](lean-toolchain)
and the Lean commit. This [run](checks/version.txt) used Lean 4.33.1,
commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and bundled Std.
There are no third-party proof dependencies. Python orchestrates the
checks. Lean checks the proofs.

- The [clean build](checks/PASS) used a new output directory, with
  warnings treated as errors. The [manifest](checks/sha256.txt) records
  the 54 inputs. The script checked them again after the run.
- The bundled `leanchecker -v Ticket` replayed [all 47 modules](checks/modules.log).
  The [single file](standalone/Standalone.lean) imports only Std. It passed
  [replay with `--fresh`](checks/fresh.log) from an empty environment.
  Both checks use Lean's own kernel. The single file has SHA-256
  `1869efe61f211bbe67f3f7f679020f2b6398a9b0d26d823815667e3c71deeea2`.
- [Audit.lean](Audit.lean) checks the schemes, rule and result signatures.
  Its 102 axiom queries matched the [expected output](scripts/axioms.expected)
  in both the [module run](checks/axioms.txt) and the
  [standalone run](checks/standalone-axioms.txt). The decision equivalences,
  minimum search guarantees, order boundary, typed sharpness and low-order table use exactly
  `propext`, `Classical.choice` and `Quot.sound`. The termination proof uses classical reasoning.
  `NF.sound`, `prov_iff_has` and `Examples.provZ` use no axioms.
  The local certificate soundness results use only `propext` and
  `Quot.sound`. There are no project axioms or admitted proofs.
- [Smoke.lean](Smoke.lean) passed [47 runtime checks](checks/smoke.txt).
  They cover the schemes and rejected formulas, order, sharing, the
  shortcut, direct calls to the general table procedure, minimum sizes,
  invalid certificates, machine constraints, erased shapes, size thresholds
  and finite and infinite examples. The six [worked calls](research/benchmarks.md) also ran in a copy of the final standalone file. The proof is independent of these examples.

## Publication record

The proof commit above contains the pinned Lean sources and replay receipts.
The [current paper](paper/ticket-entailment.pdf) is built only from
[editable LaTeX](paper/ticket-entailment.tex), using Tectonic 0.17.0,
bundle `6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c`.
[Hashes](checks/paper.sha256) cover both files. Each future paper update
must publish both together on public main, rebuild from a clean source,
inspect the PDF and verify the live links.

The 13 December 2026 inventory found only main, no stashes, and no open
issues or pull requests. No branch or issue needed removal. The old
Markdown proof and supplement paths now point to the paper and their
archived versions. Pages 1–6 cover the original decision proof.
Pages 7–10 cover the earlier extensions. Pages 11–18 cover the follow-up.
The public PDF path has stayed the same.

## Retesting the two slow formulas

The next table records the earlier 36-input comparison. The
[current check](checks/bench.txt) is a separate run.

Both inputs exceeded a 30-second limit in the original [Lean
review](reviews/lean.md). [Bench.lean](Bench.lean) measures elapsed time
inside Lean for the Boolean search with the shortcut. The timer excludes
startup and checks the expected answer. The two letters a and b below
are distinct atoms.

| Formula | Answer | [Shortcut](checks/bench-first.txt) | [Shortcut, rerun](checks/bench-before-order.txt) | [Shortcut and new order](checks/bench-extensions.txt) |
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
also [examined the extensions](reviews/extensions.md) and the
[follow-up results](reviews/boundary.md). There has been no
external peer review.

This is a Lean verification of a known theorem, using a variant of
Padovani's proof. See the [mathematical proof](paper/ticket-entailment.pdf) and
[comparison with the sequent approach](research/sources.md). The
counterexample to synchronized reconstruction and the repaired procedure
are separate Isabelle work. I inspected that work without rerunning
Isabelle. The Lean proof requires neither result.

The additional theorems are about forests and normal proofs of arrow
formulas. A proof node means one normal-calculus rule, including a mode
change. Machine transitions see the rule, types and child states. The
results do not cover arbitrary tests on contexts, minimum combinator
size, extra connectives or general complexity bounds.
