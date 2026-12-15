# A test on the operation graph for four inner types

Research argument for [issue 2](https://github.com/mhenglein/TLCA-2-ticket-entailment/issues/2),
15 December 2026. Codex draft, for review. This specializes
[the waiting-word lemma](waiting.md) and [the changing-set argument](three.md).
It does not cover every input on four atoms. It adds no Lean checks.

## Exact scope

Take the restricted grammar of [the control proof](paths.md#controls-at-order-three)
on an input of order at most three with four inner types I. Keep n
equal to the number of all distinct subformulas, so it bounds
the length of the initial outer abstraction sequence. Use only
the arrow suffixes of the outer binder types as the slot alphabet
S*. This is exact by induction on the layer tree. A right-only
application is the sole direct emitter of a slot and the slot is
its function type. Restrict the sets and guards of the saturation
to S* throughout. For each subset L of I of size
two or three construct a labelled directed graph as follows.

- Use the members of S* as vertices and add a terminal vertex
  with no outgoing edges.
- For each a in L and each neutral layer at newest a with goal t in S*
  and output supported in S*, include an edge labelled a from t to
  the terminal vertex. For each output type u of that layer include
  an edge also labelled a from t to u. Multiplicities do not matter.

The test requires each of these graphs to be acyclic and have no
directed path with labels containing a,b,a as a subsequence for
distinct a,b. A last edge to the terminal vertex counts. The test
uses realizable layer outputs. We give a bounded procedure for
testing it below. The statement is that the test itself and all
three decision problems on the inputs passing it admit deterministic
exponential-time algorithms.

For a small positive example take four distinct atoms A,B,C,D and
one more atom E. Put U = A → B → C → D → E and take (U → E) → U → E.
The only function spines arise from U → E and U. In a layer with
newest A,B,C or D, a nonempty arrow slot t from those spines can
only emit its immediately preceding arrow by using the corresponding
atomic argument, if any. The full spines have no predecessor.
Thus the test sees only subpaths of the distinct letters
of U, in reverse. The displayed input is inhabited by application
of the first variable to the second.

In contrast the spine A → B → A → C → D → E supplies three
successive predecessor operations with labels A,B,A, starting
at C → D → E. Using it as U in the same example gives an input
outside the test. Neither answer decides hardness on the full
four-type class.

## The estimate on one block

Allow retiming on an ordinary letter edge inside one constant-set
block. A previously used continuation can be moved to another
surviving edge of the same letter in that block. Use each original
occurrence at most once. Uniform zero and singleton projections
remain freely available. The permissions compose. The continuation
at that letter and slot type has the same newest type, neutral
mode, goal and allowed set, regardless of the parent control.
Consequently a move does not increase the cost of a witness.
Crossings and additive supplies do not acquire any retiming
permission. The original estimates G and L from the path proof
remain bounds for irreducible paths and shortest paths respectively,
since the original shortenings are still permitted.

Consider a block with at most three letters, of which at most
two are compulsory. Let m be its terminal demand norm. For a
block with one compulsory letter A, [the waiting lemma](waiting.md#use-on-a-layer-path)
gives a length estimate

    h(m) = K ((n+1)m+1),

where K is the maximum of the bounds for at most two signals,
waiting length n and q controls. In fact the graph on the available
letters is a subgraph of one tested above, absorbing smaller sets
of labels into larger tested ones. The graph has no cycle, so every
terminal ancestry has at most n operations. No compulsory operation
can be followed on a service branch by an optional and then a
compulsory one. These are exactly the requirements of the lemma.
One can increase h to dominate L₀ as well.

For two compulsory letters repeat [the activation proof](paths.md#eliminating-one-compulsory-letter)
with this h. At the first payable step from a large type, relaxing
one letter leaves the first case just proved. Retiming on this suffix
uses only its own operations or free projections. The prefix is traced
using the original operations. This gives

    J(m) = (n+1)(m+2h(m)+1)

for the norm of any tight trace on an irreducible block. If fewer
letters are compulsory, the same bound follows from the one-letter
length bound or the trace without increase. In particular J is
affine with coefficients of polynomial bit length.

## Through multiple blocks

Set aside the final descending block and its entering crossing.
Every earlier block has at most three ordinary letters. In
[the chain of payments](three.md#a-chain-of-available-payments)
the first two relaxed letters leave at most two compulsory ones.
In each subsequent interval a letter is absent and a different
one relaxed, again leaving at most two. The one exceptional block
may have three. If a payment is available all the way to S₀,
relax its letter throughout the remaining path and induct as before.

Thus for the easy part use the formula for E in three.md, replacing
G₁ by J, G₂ by G₃ and L₂ by L₃. Take Hₚ = E for p ≤ 2, then use
the same recurrence through p = 4. The first-activation charge to
at most n crossing services is unchanged. Finally use

    U = G₄(m + H₄(m) + 1) + 2

with m = m₀+n+1 after the initial control region. This cap has
polynomial bit length for queries through any m₀ ≥ 1 of polynomial
bit length. The final G₄ needs no test on all four letters. The
fixed-alphabet period proof also needs no such test.

## Testing the hypothesis without an oracle

Compute the augmented table from [three.md](three.md#certified-menus-in-the-capped-table)
with m₀ = 1 and the above cap, using the graph restriction only to
choose this cap. Use the same rules even on an input where the
hypothesis might fail. Draw an edge to the terminal vertex when the
corresponding zero request is in the table at S*, and a type edge
to u for a singleton request for u there. Failure of the resulting
test implies failure for the true graphs since the table is sound.
This includes failure by a cycle. The graph test is polynomial after
the table is built, by ordinary reachability with a finite control
for each of the forbidden subsequences.

Suppose instead that the table graphs pass. If some true query of
norm at most one is missing, take the minimum annotated witness as
in the path proof. Every continuation used on its paths is a proper
subtree. Each of its zero and singleton consequences belongs to
the table, and persists at S*. Thus the very graphs just tested
contain all the operation edges needed for this witness, including
the extra projections used for shortening. The preceding estimates
therefore apply, giving a contradiction exactly as in three.md.
Hence the zero and singleton answers are complete. In particular
the table graphs equal the true graphs. This proves correctness
of the test without assuming completeness on a negative input.

On a passing input, the same proof with any larger m₀ uses the true
graphs as an upper bound on all table edges by soundness. Use m₀ = 1
for provability and [the period graph](loops.md#use-for-at-most-two-inner-types)
with up to four letters for the two cardinality problems. For a
path to a mark the continuation retiming is only on edges through
a base. The marked child on a surviving edge stays distinguished,
since the moved continuations are off that path. The original period
does not need retiming, only its access path. The new numerical
estimates and the assertion about this test are paper arguments.

## Internal review

An independent Codex reader checked the two examples, injectivity
of the retiming, the marked path and the use of the table graphs.
For the first input the full graph has five type vertices and six
labelled edges counting terminal edges. All ten two- or three-letter
tests pass. For the second input there are six type vertices and
eight edges. Exactly the tests on {A,B}, {A,B,C} and {A,B,D} fail.
There has been no external review.
