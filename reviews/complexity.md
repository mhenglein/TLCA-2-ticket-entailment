# Review of the complexity and higher-order results

13 December 2026 · [Paper](../paper/ticket-entailment.pdf) · [Proof revision](https://github.com/mhenglein/TLCA-2-ticket-entailment/commit/359f82c30f30b0d8f445251a56249062bdac2f1c) · [Exact checks](../STATE.md)

These are internal Codex reviews. Two independent readers of the manuscript started with the mathematics before looking at Lean or earlier reviews. One compared the full draft with the [previous edition](https://github.com/mhenglein/TLCA-2-ticket-entailment/blob/596d8339a1b9cc22d8ffac75d5f6ccead7901712/paper/ticket-entailment.tex). Another compared Theorems 13–16 with the formal predicates and proofs. Additional technical checks during development included a contributor to the signed-incidence definitions. No external peer review has taken place.

## Classification and cost

- The reviewers distinguished three statements. The formal class uses a guessed Boolean relation and bounded program tests. The [source proof](../Ticket/Names.lean) establishes CNF completeness for this class. The [tableau](../Ticket/Tableau.lean) supplies the direction from clocked binary machines. The converse implementation of list programs and serialization on conventional machines is a paper argument. This qualification appears in the abstract, near Theorem 13, in Section 9.6 and in the verification appendix.
- A reader flagged an ambiguous pronoun about closure under negation. Definition 2 now assigns negation to the verifier syntax. No claim of closure of NP under complement is required.
- The certificate proof explicitly distinguishes maximum position from the subset required at a node. Heights decrease strictly. Several keys may share a guessed slot. The [encoding](../Ticket/Slots.lean) needs no assumption of functionality. The root requires all positions.
- The signed construction handles repeated names, duplicate literals, the empty conjunction and empty clauses. A spare variable ensures use of the older Y position. The [occurrence bridge](../Ticket/UseBridge.lean) handles repeated types and shared positions. The [uniform loop](../Ticket/Loop.lean) works at every order. The [independent test](../checks/reduction.txt) concerns the earlier 3-SAT construction.
- The original and monitored tree checkers use two standard axioms. The row verifier, program-model classification and machine hardness use all three in the [inventory](../checks/axioms.txt). No user axiom supplies a complexity result.

## Finiteness

- The reader checked that the [finite machine](../Ticket/BinderTest.lean) tests enclosing binder histories. The revised proof specifies that the current abstraction adds its domain only on entry to its body. The live context can be a proper subsequence.
- The [largest-tree argument](../Ticket/Largest.lean) reads the branch from a leaf upwards. Contraction preserves the exact typed shape. A larger tree cannot replace the earlier one at fixed mode, type, context and starting stack. Finiteness of a restricted language implies unrestricted finiteness only with coverage or a separate argument.
- The nonregular example satisfies the [uniform condition](../Ticket/SingleInner.lean). The second order-three example has arbitrarily large inhabitants and a [rank bound](../Ticket/Limit.lean) for each finite stack family. The revised text gives scores for both top cases, includes the empty stack, and explains why the normal column contains all possible goals. The argument establishes a limit of this method. It does not show nonregularity of this second example or undecidability of finiteness.
- A further [scope observation](../research/novelty.md) about the one-type condition uses the rightmost path of the fully expanded outer body. A reviewer checked the contradiction at a functional innermost binder. This observation has no Lean proof in this edition.

## Paper and reproducibility

The manuscript comparison found no loss of established results. The original thirteen theorem numbers, worked examples, negative results, attribution, bibliography and disclosure remain. The guide in Appendix A pins the declaration links. All 26 A4 pages were rendered and inspected, with a second check on changed pages. Independent builds from the single TeX file and the extracted package gave identical PDF bytes. The PDF check confirmed 19 cited works, 128 distinct Lean declaration links and resolved internal destinations. [Checksums](../checks/paper.sha256) cover the source, PDF and package.

A clean build checked 95 inputs, replayed 88 modules and the standalone proof with a fresh kernel, and compared both lists of 153 axiom queries to the reviewed contract. All 66 runtime checks and two benchmarks passed. A clean archive of the proof commit passed the standalone audit and the separate reduction test again. These replays use Lean's own kernel.
