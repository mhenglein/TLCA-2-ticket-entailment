# Review of pumping and the order-three reduction

14 December 2026 · [Manuscript](../paper/layers.pdf) · [Proof map](../STATE.md) · [Issue 1](https://github.com/mhenglein/TLCA-2-ticket-entailment/issues/1)

Codex developed the results and supplied independent internal readings.
There has been no external peer review. The pinned local proof revision is
`3f42d2448e10040ec35b9c3b33f30b7317877463`, based on
[`bd2ab9b`](https://github.com/mhenglein/TLCA-2-ticket-entailment/commit/bd2ab9bac7122552c0633ec8392ea6fa489a99b2).
The previous paper, LaTeX and source archive retain their original
[hashes](../checks/paper.sha256). The new article has its own numbering.

## What changed

[The earlier paper](../paper/ticket-entailment.pdf) proves decidability of the
original B, B′, I, W problem, classifies three problems through order two
and handles higher-order finiteness under restrictions on binder histories.
Its alternating example defeats all finite lists of permitted stacks. The
new Theorem 1 decides finiteness without a history restriction, including
that example. The new Theorem 2 gives a mathematical complexity proof
for varying explicit input trees with binary atom names.

The questions concern closed beta-normal hereditarily right-maximal terms
with bound occurrences, modulo alpha-conversion. There is no identification
of terms up to eta-equivalence. Provability means nonemptiness. Finiteness
includes the empty case. The relevant size is the number of normal-calculus
rule instances, including a change from neutral to normal. No bound on
the size of a shortest combinator expression is claimed.

## Independent checks and corrections

### Pumping

An independent mathematical reading tested equal binder labels, sharing,
closures with no older positions and the choice of a largest child. A
separate Lean reading checked the correspondence with the exact
[`NF` rules](../Ticket/Core.lean) and
[terms with levels](../Ticket/Inhabitants.lean). The following points
mattered.

- The application condition inspects the newest **used position**. The
  cut at that position permits a left hole or a left child. Decomposition
  at a lambda splits actual fillers according to participation in the
  position. Equality of types cannot decide participation.
- A batch acts once on the original slots. Passing all of them would
  leave a binder unused. Reprocessing a newly emitted slot in the same
  batch would change the grammar.
- The lift of a base edge copies one existing action per extra occurrence.
  Equal supports ensure a matching action exists. Live contexts
  retain their order. Substituting a larger word of holes never requires
  an inverse of adjacent contraction.
- An early statement used a semantic lifting property. The reviewed
  [certificate](../Ticket/Pumping.lean) now records finite data through
  an exact productive seed and [syntactic paths](../Ticket/Edges.lean)
  with finite sibling witnesses. The repeated segment has positive length.
  The suffix to the root may be empty. This is an existence theorem for
  finite evidence, without a separate serialized certificate parser.
- The converse repeatedly chooses a largest-cost child and reads the path upwards. A
  lambda with largest child cost `s` has at most `s` selected slots.
  Hence the parent costs at most `(s+1)^2` even with unbounded branching.
  The controlled search tree uses this bound and equal-support Dickson
  comparison. The root lambda contributes one more node. The threshold
  comparison is strict.
- The explicit iterator certificate starts at layer cost four and adds
  one hole per two edges. The final abstraction selects both slots in
  the certificate. Lifting handles later copies. The growing-context
  calculation in §3.2 is by hand, with the first two sizes checked by
  independent programs.

### Reduction and complexity

The Lean reviewer checked the source rules against
[Schmitz, arXiv version 4, §5.1](https://arxiv.org/pdf/1402.0705v4#page=9),
including the direction of expansion, zero root and leaves, and the
requirement to use each listed rule. Proposition 5.1 is the hardness
input. Figure 2 includes an increment, so the reduction reaches order
exactly three on hard instances. The claim uses distinct rule records.
Finite coordinates embed by zero extension. Conversely, coordinates
absent from a finite instance cannot become positive from zero under
its listed rules, splits and expansion. This identification is a paper
argument.

The encoding makes each increment introduce a new marker after its counter.
At a split both sides share the newest marker. A decrement takes a counter
before the recursive state. The inverse interpretation turns counter
sharing into expansion, collects used heads by union and permits eta-short
proofs. The checked equivalences concern the source predicate and the
target predicates themselves. The exact order theorem now has an
explicit signature test as well as an axiom query. Binary weight
`4 * BV.inputBits + 20` is an upper bound on target weight. Delimiting
and transducing the records on a bit machine remain paper arguments.

Two independent mathematical readers examined the demand algorithm
and the projection and loop estimates. The author of the first upper-bound
draft was separate from those readers. The strongest challenges were
the following.

- An uncredited output must still be allowed. In particular, forgetting
  this condition for a right-only application can spuriously admit an
  unfillable function hole.
- When the allowed set grows at a base, every extra type needs a guard.
  A guard alone cannot carry a mark. A marked continuation needs a real
  selected nominal slot even at zero credit. The text now accepts **any**
  count from one through `m+1`. The two-slot example in §6 illustrates
  why testing only the maximum is insufficient.
- The minimum-cost path argument trims the shortened projected run.
  It can discard occurrences but cannot copy them. The loop argument
  can copy independent operations. It projects the source tests while
  retaining all coordinates in the loop-effect inequalities. Optional
  operations are separated before protecting representative edges.
  A simultaneous step must pay for its sources from its input stock.
- The one-sided integer estimate uses the weak-inequality form of
  [Demri, Jurdziński, Lachish and Lazić, Theorem 12](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/djll-fsttcs09.pdf#page=9).
  One can increase the strict parameter by one and multiply the support
  and coordinate bounds. The article also gives a direct proof and its
  own recurrence.
- A first version searched explicitly for bounded walks. The final
  Proposition 15 uses only the graph of realizable demands. Reviewers
  rechecked both implications and the smaller bound. In reverse, clip
  each initial coordinate at the requested amount plus all consumptions
  of that coordinate. With `r` edges and `U` consumed slots, the
  traced norms are at most `M0 + U + r`, hence at most `D = M0 + P*`.
  Side queries through `D+1` suffice. Strict strengthening alone cannot
  cycle. Each justification edge adds positive cost when realized in
  reverse.

These arguments support 2-EXPTIME-completeness under polynomial-time
many-one reductions in the stated model. The unrestricted upper bound,
loop shortening, reduction running time and source hardness are outside
the Lean proof. No conclusion about the running time of `Pump.finite`
follows. The formal order-two class and its paper bit simulation are
unchanged.

## Evidence

- [Clean verification](../checks/PASS) used pinned Lean 4.33.1 and
  bundled Std, one thread and warnings as errors. All 107 input hashes
  matched. Both the module and standalone audits matched all 188 expected
  axiom reports. The 153 earlier entries remain intact. All 100 modules
  were replayed, and the combined source was replayed from an empty
  environment. Both use Lean's kernel. All 78 smoke checks passed.
  The [verification record](../STATE.md) lists the allowed axioms.
- [Layer tests](../checks/layers.txt) compared existence at 42,392
  specified costs using exact binder masks and an independent multiset
  search. Six further checks isolate simultaneous replacement. The
  [earlier reduction tests](../checks/reduction.txt) also reproduced.
- [Demand tests](../checks/demands.txt) compared proof and cycle flags
  to a solver keeping exact sets of binder positions. There were 5,462
  inputs on two atoms and 13,998 on three atoms. The ranges overlap.
  The graph used norm cap two for these low-order comparisons. At higher
  order the growing-context example fails to show even existence at cap
  two and succeeds with a cycle at three. The shared-counter fixture
  changes similarly from four to five. Its split reuses the same state
  on both branches, unlike the four-state example in §4. An independent
  review checked the graph builder, guard handling, mark propagation,
  strengthening and reference solver. Direct edge tests cover strict
  strengthening, two-slot credit, a zero-credit marked child and a
  missing selection. Repeated runs with different
  Python hash seeds produced identical receipts. These experiments use
  small sufficient searches and cannot certify negative answers on their
  own.
- [Paper checksums](../checks/layers.sha256) cover the editable source,
  18-page PDF and standalone source archive. The final Tectonic 0.17.0
  log had no missing characters, unresolved references, warnings or
  overflows. The rendered pages were inspected for spacing, transitions
  and legibility, including an independent reading against the earlier
  manuscript and final declarations. The PDF has 66 resolved internal
  links and nine distinct external URLs matching the source. Building
  the extracted archive from clean source reproduced the PDF byte for
  byte. The local proof is identified by its full hash in §11. The
  bibliography links to the publicly available earlier edition.

## Prior work and next question

The [earlier comparison](../research/novelty.md) remains relevant to
the underlying provability question. Further searches on ticket
entailment, BB′IW, hereditarily right-maximal inhabitants, finiteness,
complexity and branching vector systems located relevant source results
and no direct match for this classification. Schmitz explicitly
distinguishes the ticket problem on [page 15](https://arxiv.org/pdf/1402.0705v4#page=15).
A search cannot establish priority.

**Open verification question.** Can Lean check the projection and
restoration step of Lemma 14 with all simultaneous source tests, then
the graph bound and its bit-machine implementation? This is the next
step toward kernel verification of the full time bound. The
fixed-alphabet order-three lower bound is also open here. The current
encoding uses one atom per state and coordinate.
