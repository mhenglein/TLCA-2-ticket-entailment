# Verification record

Checked locally on 14 December 2026. All formal steps for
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
The [first extensions](https://github.com/mhenglein/TLCA-2-ticket-entailment/tree/123efd40060c7df475804be02db4725c14004b09) add sharp forest bounds and minimum search with monitors.
The [order-boundary edition](https://github.com/mhenglein/TLCA-2-ticket-entailment/tree/596d8339a1b9cc22d8ffac75d5f6ccead7901712) added typed examples, nonregularity, a decision on normal inhabitants through order two and the first paper proof of Theorem 13. Its [Lean revision](https://github.com/mhenglein/TLCA-2-ticket-entailment/tree/3f8aeb1b537eee2a2f205901ad9c740c7576924d) checked the supporting structural lemmas. The 13 December edition proves the classification in a precise program model, checks machine hardness, and adds the higher-order results in Theorems 14–16.

The [13 December paper, updated 14 December](paper/ticket-entailment.pdf) and [LaTeX source](paper/ticket-entailment.tex)
cover this decision proof and the extensions. The proof files are pinned
at [the Lean revision](https://github.com/mhenglein/TLCA-2-ticket-entailment/commit/359f82c30f30b0d8f445251a56249062bdac2f1c).
For reproduction see the [build commands](README.md).

## All-order finiteness and order-three hardness

The [new manuscript](paper/layers.pdf) and [editable source](paper/layers.tex)
refer to local proof commit `3f42d2448e10040ec35b9c3b33f30b7317877463`.
The [original edition](https://github.com/mhenglein/TLCA-2-ticket-entailment/blob/706f5fd736ea37c180b0873a818df55d842b8812/paper/ticket-entailment.pdf)
remains available. The 14 December update to the earlier article
links the pumping paper in the abstract and corrects the open questions.
Its theorem statements and proof pins are unchanged. [Internal review and open questions](reviews/layers.md)
cover the proof, the complexity argument and the experiments.

| Result | Checked declarations |
| --- | --- |
| Exact layer grammar | [Layers](Ticket/Layers.lean) defines finite layer trees and neutral fillings. `Pump.Layer.fill` and [Expose](Ticket/Expose.lean) `Pump.expose` and `Pump.closed_iff` check decomposition and reconstruction with exact costs. |
| Larger multiplicities | [Cover](Ticket/Cover.lean) `Pump.Batch.grow` and [Edges](Ticket/Edges.lean) `Pump.Edge.lift` and `Pump.Path.lift` preserve the set of hole types. Each path has positive length. |
| Computable bound | [Dickson](Ticket/Dickson.lean) `Pump.pair`, `Pump.ends` and `Pump.cap` control the lists of points. [Heavy](Ticket/Heavy.lean) `Pump.heavy` bounds parent cost by the square of one plus maximum child cost. |
| All-order decision | [Pumping](Ticket/Pumping.lean) proves `Pump.pumping`, `Pump.threshold`, `Pump.finite_iff`, `Pump.infinite_iff` and `Pump.finite_shapes`. `Pump.decision` decides `Boundary.Listed (Boundary.Inhabitant a)`. `Pump.iterator_pump` constructs a certificate for the iterator. |
| Comprehensive expansive BVASS | [Vectors](Ticket/Vectors.lean) defines the source and encoding. [Decode](Ticket/Decode.lean) proves `BV.interpret` and `BV.decode`. [Stock](Ticket/Stock.lean) and [Encode](Ticket/Encode.lean) prove `BV.Run.realize` and `BV.reduction` for duplicate-free rule lists. |
| Encoding cost | `BV.order` proves the upper bound three. [EncodingSize](Ticket/EncodingSize.lean) proves `BV.exact_order` with an increment and `BV.size_bound` with target binary weight at most four times the explicit input weight plus 20. |

Theorem 1 of the new paper is checked. Infinitude is equivalent to a finite
pump and also to a closed normal proof strictly larger than `Pump.cutoff a`.
The decision calls the existing node test at this cutoff. The proof gives no
practical guarantee for its evaluation. The empty language is finite.
The earlier table and binder-history results below retain their original scope.

Theorem 2 is a paper proof for deterministic bit machines and polynomial-time
many-one reductions on explicit formula trees with binary atom identifiers.
It gives 2-EXPTIME-completeness of provability, infinitude and finiteness
at order exactly three, at order at most three and at unrestricted order.
The implementation cost of the translation, the finite-vector identification
and [source hardness](https://arxiv.org/pdf/1402.0705v4#page=9) are outside
the Lean reduction. The upper bound uses separate demand tables and a graph
on realizable demands. These algorithms, the loop bound and the general
classification have no Lean proof here.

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

## Order-two complexity

Theorem 13 uses explicit formula trees, binary atom identifiers and polynomial-time many-one reductions. Each formal language rejects types of order above two. Finiteness includes the empty set of normal inhabitants. The complement of the finiteness language includes over-order inputs.

| Result | What to check |
| --- | --- |
| Bounded certificates | [Claims](Ticket/Claims.lean) defines the row checker. [Compile](Ticket/Compile.lean) distributes mandatory positions. [Compress](Ticket/Compress.lean) bounds the number of rows by `2Nd(K+1) + Kd` with `K = 2H + 3d`. [Slots](Ticket/Slots.lean) verifies the guessed bits. |
| Program and data model | [Algebra](Ticket/Algebra.lean) defines data weights and the closed instruction set. [Weights](Ticket/Weights.lean) proves primitive size bounds. [Time](Ticket/Time.lean) proves `polynomial` for program cost plus output weight. |
| Classes and source | [Logic](Ticket/Logic.lean) defines `Complexity.NP`, `coNP`, reductions and completeness. [Circuit](Ticket/Circuit.lean), [Satisfiability](Ticket/Satisfiability.lean) and [Names](Ticket/Names.lean) prove `cnf_complete`. [Verifier](Ticket/Verifier.lean) proves `NP.short`, with uniform polynomial bounds even on rejected guesses of admissible length. |
| Machines | [Tableau](Ticket/Tableau.lean) specifies clocked nondeterministic binary tape acceptance and proves `table_iff`. [Clocked](Ticket/Clocked.lean) proves `TM.machine_np`. The marks need not be functional. |
| Membership | [Formula](Ticket/Formula.lean) verifies the row test as a bounded formula. [Membership](Ticket/Membership.lean) proves the three upper bounds. |
| CNF and typing | [Incidence](Ticket/Incidence.lean) includes empty clauses and spare variables. [Generator](Ticket/Generator.lean) checks the program. [Assignment](Ticket/Assignment.lean) and [Interpret](Ticket/Interpret.lean) prove the two directions. [UseBridge](Ticket/UseBridge.lean) connects variable occurrences to provability via `Body.covers_iff`. |
| Infinitude transfer | [Loop](Ticket/Loop.lean) proves at every order that `Prov A` is equivalent to infinitely many inhabitants at `(a → a) → A` for the final atom a. This raises the order to at most the maximum of two and the original order. |
| Classification | [Reductions](Ticket/Reductions.lean) proves the target order, signed construction and finite verifiers. [Classification](Ticket/Classification.lean) proves `target_iff`, `classification` and `machine_hard` with the original Hilbert and inhabitant predicates. |

The formal class uses a guessed Boolean relation, fixed bounded tests and list programs. Its completeness theorem has no hardness premise. Lean proves the direction from binary clocked machine languages and gives bounded bit verifiers. The converse simulation of primitive operations, list programs and serialization on bit machines is a mathematical proof in Section 9.6. There is no Lean theorem here identifying the class with another library's NP or bounding the runtime of the Lean evaluator.

## Higher-order finiteness

| Result | What to check |
| --- | --- |
| Contraction | [Blocks](Ticket/Blocks.lean) and [ChainBound](Ticket/ChainBound.lean) show that merging adjacent equal positions preserves the typed proof shape and size. The reverse implication can fail. |
| Bound | [Ascend](Ticket/Ascend.lean) computes a maximum history length using almost fullness. [Largest](Ticket/Largest.lean) derives a node bound by following a largest permitted tree from a leaf upwards. |
| Restricted decision | [BinderTest](Ticket/BinderTest.lean) implements a finite constraint on stacks of enclosing binder types. [Slice](Ticket/Slice.lean) proves `finiteSlice_iff`. An infinite restricted language is conclusive. For a finite one, `included_finite` requires full coverage. Otherwise `classify` returns `none`. |
| Sufficient condition | [SingleInner](Ticket/SingleInner.lean) proves `single_iff` for one common type of inner binder. [Beyond](Ticket/Beyond.lean) applies this to the nonregular order-three example. |
| Limitation | [Alternating](Ticket/Alternating.lean) proves infinitude for a second order-three type. [Limit](Ticket/Limit.lean) proves that every finite choice of stacks captures only finitely many shapes, of height at most `12m+12` for maximum stack length m. |

The computed bound need not be practical. No general finiteness conclusion follows from failure of the inclusion test.

The [separate test](scripts/check_reduction.py) uses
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
  the 107 inputs. The script checked them again after the run.
- The bundled `leanchecker -v Ticket` replayed [all 100 modules](checks/modules.log).
  The [single file](standalone/Standalone.lean) imports only Std. It passed
  [replay with `--fresh`](checks/fresh.log) from an empty environment.
  Both checks use Lean's own kernel. The single file has SHA-256
  `c42baf1a3edaa82a3718a0f906eb5540f3dff9fd5ba225019fe117a4afe322a4`.
- [Audit.lean](Audit.lean) checks the schemes, rule and result signatures.
  Its 188 axiom queries matched the [expected output](scripts/axioms.expected)
  in both the [module run](checks/axioms.txt) and the
  [standalone run](checks/standalone-axioms.txt). The decision equivalences,
  minimum search guarantees, order boundary, typed sharpness, low-order table, order-two classification, all-order pumping equivalence and BVASS reduction use exactly
  `propext`, `Classical.choice` and `Quot.sound`. The termination proof uses classical reasoning.
  `NF.sound`, `prov_iff_has` and `Examples.provZ` use no axioms.
  The tree checker results `verifyCert_sound` and `Monitor.verify_sound` use only `propext` and
  `Quot.sound`. The earlier `Certificate.check_sound` uses all three. There are no project axioms or admitted proofs.
- [Smoke.lean](Smoke.lean) passed [78 runtime checks](checks/smoke.txt).
  They cover the schemes and rejected formulas, order, sharing, the
  shortcut, direct calls to the general table procedure, minimum sizes,
  invalid certificates, machine constraints, erased shapes, size thresholds
  and finite and infinite examples. The checks include empty and repeated clauses, invalid rows, stack transitions, hole comparison and the BVASS order, marker and weight. In an earlier edition the six [worked calls](research/benchmarks.md) also ran in a copy of its standalone file. The proof is independent of these examples.

The [layer experiment](scripts/check_layers.py) passed six batch tests and
[42,392 comparisons](checks/layers.txt) of exact proof costs. These compare
existence at each tested cost, without counting the proofs of that cost.
The [demand graph experiment](scripts/check_demands.py) agreed with the
exact-support solver in [19,460 low-order comparisons](checks/demands.txt)
across two overlapping families. It also detected cycles at higher order.
The small experimental limits can miss proofs and cycles.

The [14 December PDF](paper/layers.pdf) was built with Tectonic 0.17.0
and the same standard bundle as the previous edition. The [source archive](paper/layers-source.zip)
reproduced its bytes. [Checksums](checks/layers.sha256) cover all three assets.
This is a local development on `codex/tlca-2-20261214` tracked in
[issue 1](https://github.com/mhenglein/TLCA-2-ticket-entailment/issues/1).

## 13 December publication record

The proof commit `359f82c` contains the earlier Lean sources and replay receipts.
The [updated decision paper](paper/ticket-entailment.pdf) is built only from
[editable LaTeX](paper/ticket-entailment.tex), using Tectonic 0.17.0,
bundle `6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c`.
[Hashes](checks/paper.sha256) cover the source, PDF and [standalone source archive](paper/ticket-entailment-source.zip). For an authorized publication,
publish all three together on public main, rebuild from a clean source,
inspect the PDF and verify the live links.

The 13 December 2026 inventory found only main, no stashes, and no open
issues or pull requests. No branch or issue needed removal. The old
Markdown proof and supplement paths now point to the paper and their
archived versions. Sections 1–3 cover the decision proof, 4–8 the earlier extensions, 9 the classification and 10 higher orders. The verification appendix links to the pinned declarations. The public PDF path has stayed the same. [Repository instructions](AGENTS.md) preserve the release standard. The publication commit is the next commit on main after the proof revision above. The [paper history](https://github.com/mhenglein/TLCA-2-ticket-entailment/commits/main/paper/ticket-entailment.tex) records the publication revisions.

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
[order boundary](reviews/boundary.md). Separate [reviews of the complexity and higher-order arguments](reviews/complexity.md) cover the 13 December edition. The [14 December reviews](reviews/layers.md) cover pumping and the new complexity arguments. There has been no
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
size, extra connectives or a kernel-checked general bit-machine bound.
