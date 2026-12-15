# Allowing repeated letters on an acyclic operation graph

Codex paper draft for [issue 2](https://github.com/mhenglein/TLCA-2-ticket-entailment/issues/2),
15 December 2026. For independent review. This note checks the
interface of [the several-signal estimate](signals.md) with the
demand table and the marked path. No new Lean result is claimed.

Keep the setup of [the four-letter test](four.md#exact-scope).
For each tested alphabet require only that the operation graph
be acyclic. Equivalently test just the four three-element subsets.
A directed path may return to a letter, including A,B,A. Thus
both examples in that note pass this weaker test. The proposed
conclusion remains EXPTIME for the test itself and, for inputs
passing it, for each of provability, infinitude and finiteness.

## Small projections

Take n to count all distinct subformulas and q = 2n². Use
the [augmented table](three.md#certified-menus-in-the-capped-table)
and the minimum annotated witness argument of
[the control proof](paths.md#making-singleton-operations-available)
with the following two changes.

1. Take the maximum of the desired query norm and q+2 as m₀
   and minimize over missing realizable queries through m₀.
2. Permit zero-cost leaves at any certified fact of norm at most
   q+2. As before, the formal output of such a leaf is precisely
   the requested stock.

Neither change affects soundness. The substitution of actual
witnesses for these leaves can give additional outputs. They are
handled by passing or applying guards, precisely as for singleton
leaves. Every consequence of norm at most q+2 of a proper subtree
is certified by minimality. This includes consequences of a fact
leaf by weakening. After maximal enlargement the same assertions
hold at the larger sets. For a missing row every regular edge on
a chosen path is therefore available as a template as follows.

### Letter edges inside a constant set

Keep the controls of an ordinary abstraction edge through its
base. Its selected continuations are off the path. Every such
continuation has all output projections through q+1 certified at
the same newest type, neutral goal and set. They may be used
repeatedly at no extra counted cost, including on copies of the
edge. The regular abstraction itself costs one. Operation menus
depend only on the newest type, the input slot type and the
allowed set. A single use of an original continuation at any edge
of that letter in this block is also permitted with its own extra
cost. At an edge made optional in a numerical argument we defer
the need for a nonempty batch to the reserve replay. It must be
met in the reconstructed layer tree.

### Additive edges inside a constant set

A copied mode change has no supply. A copied right-only application
adds its function slot, which may be ignored in a lower bound.
A copied both application uses a certified leaf for the projected
side supply from the other premise. The original path controls
give the required function restriction. All these copies have
cost one in addition to the cost of their path child.

There is one more additive case. Suppose the path goes through
a selected continuation of an abstraction. Its additive supply
comes from the passing slots of the base and the other selected
continuations. For a desired projection of norm at most q+1,
choose one contribution per requested unit. Keep the sources of
the contributing slots, one per source position, together with
the distinct position for the path child. The base now needs
at most q+2 slots. The projected base and each projected off-path
continuation can be certified leaves by the preceding observation.
The path child is selected even at zero output. Thus the selection
is nonempty, and the copied edge costs exactly one in addition to
that child. If the base set is larger than the parent set, the
same extra-type guards as before can be certified leaves. An
additive path through a continuation stays at the parent set
regardless of its off-path base set.

These arguments also work for repeated projections of copies.
They use neither an exact upper limit on the real supply nor a
second copy of any positive-cost side proof. The copy allowance
on a proposed additive step prescribes a lower bound. Any
surplus given by the step can pass within the set.

## How replacement composes

In each constant-set block keep a catalogue of its original
ordinary control edges, additive supplies and letter operations.
Use only the version 2 permissions of [the path model](acyclic.md#model-and-permissions).
A full original supply is tied to its own retained additive edge.
A full original operation can move once in the resulting path,
with its original occurrence used at most once. Replacements
compose because a projected copy can itself only supply a
projection when copied again. An updated placement of an original
operation is still just one use. In local comparisons it suffices
to take the catalogue of the piece being changed. A projection
from a piece that is discarded can be kept as a certified copy.

Crossings of strict sets are retained, with the original replay
permissions. No copies from another block are needed. No edge in
a current block on an absent letter has to be inserted. In
particular a letter excluded by a strict update cannot be inserted
there. A shorter replacement of the whole path removes more
regular edges than it inserts. The extra costs of the original
side trees used at most once do not increase. All copied side
witnesses and guard projections have zero extra cost. Replaying
the contributing ancestors above a changed subpath as in the
control proof gives a strictly cheaper annotated witness.

### Length versus deletion

For the larger permissions, read irreducibility throughout the
block and reserve arguments as absence of a **strictly shorter**
permitted replacement. For one compulsory letter on an alphabet
of size at most three, [the several-signal estimate](signals.md)
gives the length bound

    h(m) = K₂(m+1) + L₀(m)

with no designations needed. The second summand also covers
the case of no compulsory letter. Acyclicity holds on each
block's catalogue, since every positive output is an edge tested
on its alphabet, including those of projections.

For two compulsory letters the first-activation proof gives

    J(m) = (n+1)(m + 2h(m) + 1)

as in [the earlier test](four.md#the-estimate-on-one-block).
Here is why the proof still gives a bound on **every original
tight trace**. At the first payable compulsory edge from a large
type, shorten the suffix with its letter relaxed. Use the actual
input to that edge. This still requires at most m+h(m) traced
inputs and at most h(m) reserve payments. Inserted ordinary
edges of the relaxed letter get exactly the same extra payment
as retained edges would. Prefix replay is unchanged. If the
original suffix were longer than h(m), the resulting path would
be strictly shorter, irrespective of whether its control word
was a subsequence. Thus the original suffix has length at most
h(m), and its original trace through it has norm at most m+h(m).
The earlier large types together only serve these inputs. This
gives J, with the case of no activation unchanged.

The older Gⱼ and Lⱼ estimates are also valid. Their proofs used
only deletions and free projections, still available on a path
of minimum length. Repeated controls and traced multiplicities
allow deletion on such a path. In the
[several-block activation](three.md#activating-the-reserve)
the comparison again uses only a **length** bound for the
relaxed suffix. At a retained activation keep its edge separate
from the shortening. Every newly relaxed ordinary edge in the
replacement occurs in a block covered by the payment chain.
The same number of reserve copies as the length bound suffices,
regardless of insertions. The prefix charge, one exceptional
block and application of the last G₄ are therefore unchanged.
Use the [same formulas](four.md#through-multiple-blocks) with
the new J and m₀. These yield a cap with polynomial bit length.

## Decision and the path to a period

For the test run the augmented saturation with m₀ = q+2, using
the new cap on every input. At S* draw exactly the directed edges
given by singleton requests for neutral continuations. If a cycle
appears the true graph fails the test by soundness. If none
appears, in a minimum missing witness every edge needed by the
catalogues is certified, since its source continuation is a
proper subtree. This includes all larger one-use operations by
their singleton projections. The certified edges persist at S*.
The estimates therefore apply throughout that witness. All
demands fit under the cap, and induction reconstructs the missing
row in the table, a contradiction. Thus the test and all queries
through m₀ are exact. With the test passed, the same proof using
the true graphs works at any larger query norm of polynomial
bit length.

For the [period graph](loops.md#use-for-at-most-two-inner-types)
use true finite witnesses on the path to the marked point. At an
inserted edge use real witnesses for all small projections, passing
or processing surplus as before. On an additive abstraction edge
the path child is still the distinguished selected continuation.
On an ordinary letter edge the path child is still the base.
The insertion gives a sequence of actual one-step justifications
with realizable side premises. No auxiliary table rule becomes
a graph edge. The demand reaching the mark is covered by its
original stock since the replacement starts there, or connects
to it by the same backwards requests as in the earlier proof.
The period bound itself needs only the fixed alphabet. Use the
enlarged small-query bound also when answering the realizability
queries of this graph.

This argument is limited to the acyclic graphs. In particular
the full decision problem over four inner atoms and the general
fixed-alphabet hardness question remain open.
