# Acyclic service trees with repeated changes of letter

Research note for [issue 2](https://github.com/mhenglein/TLCA-2-ticket-entailment/issues/2),
15 December 2026. Codex paper argument for independent review. There
is no Lean proof or external review of this note.

## Statement and scope

There is one compulsory letter A and one optional letter B. Operations
may branch. Along an individual service line A and B may alternate as
often as acyclicity allows. The [waiting-word argument](waiting.md)
treats more optional letters under a different restriction on the order
of the operations.

In the abstract model below a path covering a terminal demand of norm
m and with p designated edges has a replacement of length at most

    K(n,q) (m+p+1).

The bit length of K is polynomial in the number n of slot types and
the number q of controls. In particular this fits q ≤ 2n². We give
two sets of sufficient hypotheses.

1. With deletion and retiming of operations, the estimate holds if
   no simple control cycle avoiding B supplies more eventual A
   operations than the number of A edges it contains.
2. For general control graphs, we also allow repetition of control
   edges with small projected supplies and repetition of operations
   with small projected outputs. The projection bound is q+1.

Both versions require an acyclic graph of **slot types**. The second
version can insert control edges. Its application to a costed
saturation procedure requires checking these extra permissions
separately. This note makes no complexity claim for all inputs on
four inner letters.

The proof separates terminal work from trees used to pay A edges.
The number of leaves remaining in those trees is a scalar D. A
decrease of D forces progress on old jobs. When the cycles avoiding
B have no positive gain, each run without B has few decreases.
This makes the loss of D bounded on unmarked intervals. In the
other case a profitable cycle can be repeated with a short detour
to generate the needed payments. In both cases we bound the time
before many A inputs are available, then shorten the suffix.

### Model and permissions

Use the [fixed-set path semantics](paths.md#path-setting). Take
n,q ≥ 1. A path has fixed endpoint controls, a given initial stock
and the lower bound at its end. A cut is a position between edges,
including either endpoint. The edges belong to a finite control graph.

- An additive edge gives a fixed vector of nonnegative integers.
  Zero supply is allowed.
- An A or B edge processes a batch of distinct input slots. Each
  operation on one slot of type t replaces it by a fixed multiset C.
  Every other slot passes. Outputs first become available after that
  edge. A requires a nonempty batch. B permits the empty batch.

Menus depend only on the letter. The directed graph on types has an
edge from t to each type occurring in C for every operation available
on t. It is acyclic. Thus one line of descent has at most n operations,
including a possible last operation with no output. This also bounds
the depth of a branching tree of operations, counting the first
operation at depth one.

Fix a supplied finite execution. We may use its finite lists of
control edges and operations as the templates, retaining multiplicity
for the original occurrences. Projections of an output are arbitrary
submultisets, counted by total multiplicity. The following conventions
specify the comparison class.

- Retain a subsequence of the original control edges, including all
  p designated occurrences. A retained additive edge keeps its
  original supply. The designated occurrences have no further
  constraints on their batches.
- Each original operation occurrence may be used at most once, at
  any retained edge of its letter. Its original edge can disappear.
  Zero and singleton projections of operations are freely repeatable
  on that letter.
- In version 2 one may in addition insert copies of control edges.
  A copied additive edge can give any projection of its supply of
  norm at most q+1. On all edges of the appropriate letter one
  can use original operations under the preceding one-use convention
  and arbitrary repetitions of projections through norm q+1.
  A copy of a designated edge does not discharge the designation.

Take the graph of control templates for all cycle and connectivity
tests below. In version 2 every edge of this graph must be available
for copying as specified, even if it disappears from the particular
path under consideration. The same applies to the small projections
of the operation templates. In version 1 one only needs the zero
and singleton projections of operations. All menus used here are
finite.

Each edge costs one. In addition, an original additive supply or
operation can carry a nonnegative cost charged once on use. Repeated
projections have no such extra cost. An edge copy still costs one.
We minimize **edge count** in the comparison class. This gives a
replacement with no higher total cost than the original execution,
since original extras are used at most once. In particular any
replacement strictly shorter than the supplied execution saves
at least one unit of cost against it. The length proof only uses
minimality of the edge count in the comparison class.

### Local comparisons and demands

Choose a path of minimum edge count in the class, which exists
since the supplied path is admissible. For a local improvement we
only use original occurrences already assigned to the interval
being replaced, and the freely available projections. Original
edge order is preserved even when other edges are inserted between
them. Every such improvement composes with the rest of the path.

To prescribe a demand at an intermediate cut, [trace](paths.md#tracing)
requested slots backwards from the end. Keep each contributing
input once. On an otherwise unpaid A keep one payer and trace its
input. An additive birth needs no earlier slot. Over an interval
of length l, a request of size x requires at most x+l slots at
its start. At any cut, supplying the traced slots suffices to
replay the later requests and A payments, passing any surplus.
This works for any designated edges, since all of those in the
unchanged portion remain present. Hence a subpath between arbitrary
cuts admits no shorter local replacement from its actual input
covering the traced demand at its end. In using this observation
recursively we keep the full control graph and the original
projection allowances.

## Fixing the terminal work

First work on one interval with its own m and p as above. Protect
the m terminal slots and their entire ancestry. Also protect one
payer on each designated A edge and its ancestry. Keep these
operations, all additive births they need and the designated edges
at their original occurrences. Call the resulting edges marked.
Their number h satisfies

    h ≤ (n+1)(m+p) + p.

This counts a line to each terminal or designated payer and allows
one additive birth on each line. Shared ancestors only decrease
the count. The protected slots are separate from all other work.
An output of a protected operation which is not itself needed for
the protected work is available after the edge. Each marked A edge
already has a protected operation.

For every remaining A edge choose one operation paying it. Trace
these choices through actual producers until reaching initial slots,
additive births or unused outputs of protected operations. Retain
the resulting forest outside the protected work. Its trees will
be called service trees. Each vertex is an operation. Children
consume distinct outputs of the parent. A root input is supplied
at the initial cut or at a particular birth edge. A service birth
means the arrival of such a root, excluding outputs transferred
from parent to child within the service forest. The leaves are A
operations. An A vertex can pay an edge even if it has children.
All old unneeded operations may be discarded. We will use the
forest both for scheduling and for bounding the stock needed on
the path. A gap is an interval with no marked edge.

### Priority and final credits

The following scheduling convention is available on the same
control path. Give each unmarked A edge one designated payer in
the service forest. At first use the choices just made. Process
the edges in order, keeping a schedule of all outstanding operations.

1. At B advance every available service vertex labelled B. A
   child of such a vertex cannot advance until a later edge.
   Advancing a B vertex from its planned time is harmless since
   its outputs may wait. All protected operations stay fixed.
2. If an unmarked A would be paid by a leaf and an internal A vertex
   has its input available now, use the internal vertex instead.
   Move it here if necessary. If it was the designated payer of
   a later edge, move the saved leaf to that edge as payer.
   Otherwise the saved leaf can remain unused thereafter.

A leaf has no child that could be delayed by this exchange. Its
input is distinct from the other available inputs. The internal
vertex has only moved earlier, and its children can keep their
appointments. A leaf saved without a future appointment is kept
as an available slot and need never be spent. No leaf has to be
executed without paying an edge. This left-to-right procedure
also covers an internal vertex already scheduled in the same
batch as a proposed leaf payer.

At a cut call a service input live if it has been supplied and
has not yet been used. Supply occurs at a root birth (possibly
the initial cut) or upon execution of its parent. Count the
leaves of the remaining trees on these inputs, including unused
saved leaves. Write D for their sum. An internal operation preserves
D. Each birth adds the number
of leaves in the new trees. Spending a leaf decreases D by one.
Such a decrease can occur only on an unmarked A edge and only
when no internal A vertex is available. Immediately after the
decrease none is available either. There was no internal service
operation on this edge and the leaf produces no tracked child.

A live input whose next operation is a leaf is a **ready single**.
It can pay any one later A, by a zero projection if necessary.
Other live inputs will be called unfinished. The remaining tree
on an input with s leaves has at most ns operations, by charging
each vertex to some leaf below it.

An A-run is a maximal portion with no B, including any intervening
additive edges. We use runs relative to the interval under
consideration, allowing partial first and last runs. A decreasing
run contains at least one decrease of D.

**Maturation.** After n+1 decreasing runs, all leaves present at
the starting cut are either spent or ready singles. To see this,
follow any old surviving line. Ignore the first run. Between
successive decreasing runs there is a B. A waiting B vertex can
advance there. If the line made no advance since the previous
decrease and its next vertex is an internal A, the decrease in
the new run is impossible by priority. Thus each further run
through its first decrease gives at least one advance on every
still unfinished old line, counting advances since the previous
such cut. Depth n suffices. The same reasoning works across
marked edges. In particular it does not require several B moves
on a single edge.

## Intervals with no service births

We need a bound independent of the number of trees in flight.
Suppose a gap contains no edge giving a service root. Other
additive outputs in the gap are irrelevant. At arbitrary cuts
bounding such a gap all required operations inside it start from
inputs present at its beginning or from descendants of those
inputs. We can require the same service interfaces at its end.

### What must fit after a deletion

Fix the current payer at each A as an anchor. Delete an interval
between two equal controls. Keep the anchors on surviving A edges
at their exact surviving occurrences. All other service vertices
in the gap, including payers from deleted edges, may move to any
surviving occurrence of their label in the gap. We attempt to
execute **all** the old operations in the gap once. A former
payer need no longer be the payer of its new edge.

For the timing test, cut the forest at the ends of the gap.
Each entering input has a virtual predecessor before the first
edge. Each line ending in the gap, or leaving it with an output
still required, has a virtual successor after the last edge.
Neither virtual endpoint has a letter. Along every line between
consecutive fixed times, consisting of anchors or virtual
endpoints, the intervening operations must embed strictly between
those times as a subsequence of the surviving labels. Only A and
B edges count as letters.

This test suffices. Give each unfixed vertex its first possible
occurrence strictly after its parent. Along any chain this is
the earliest schedule from its last fixed time, so it meets its
next fixed time whenever the stated embedding exists. A shared
prefix receives the same schedule for every descendant. Siblings
consume different slots. This proves sufficiency by induction on
depth, also for a chain with just the two virtual endpoints.
All deleted-edge operations can therefore be reused if the test
passes. No erased additive birth is needed. The protected work
passes through the gap and the surviving A edges have their anchors.

### Counting the windows

A complete portion contains both letters. Partition greedily by
closing a portion as soon as both letters have been seen and
restarting. Every word over the two letters of length at most n
embeds in n consecutive complete portions. For an interval with
only one letter use one occurrence as a portion. In either setting
we can cut at the end of a portion. The following counts allow
arbitrary additive edges and arbitrary first and last labels.

First, a subinterval with no letter in a gap without service
births has length at most q, by erasing control loops. For such
a gap with just one letter kind, put

    J = 2n + (n+1) q (n²+2),
    H = (q+1)(J+1).

If it has at least J letter occurrences, take q(n²+2) candidate
cuts, after occurrences numbered

    n + (n+1)t,     0 ≤ t < q(n²+2),

counting occurrences from one. Each cut has at least n occurrences
before or at it and at least n strictly after. Some control occurs
at least n²+2 times among these cuts. Take its last candidate as
the right cut. The anchors in the first n occurrences after it
have at most n² ancestors altogether. The windows consisting
of the last n occurrences up to the earlier candidates for this
control are disjoint. There are at least n²+1 such candidates.
Choose a left cut whose window contains none of those ancestors.

The timing test now passes. A constraint with times on the same
side of the deletion has not changed. For a constraint across
the deletion, if one endpoint is virtual there are at least n
retained occurrences on that side. If its earlier anchor lies
before the left window or its later anchor lies after the right
window, there are again n retained occurrences strictly between
the anchors on one side. The only other possibility would be
an ancestral pair in the two windows, excluded by the choice of
the left cut. This proves the bound on the number of occurrences.
Including the stretches without letters gives length at most H.

In the general gap with no births, each greedy complete portion
has length at most H+1. Its part before the closing edge has at
most one letter kind. The incomplete tail has length at most H.
Put

    J' = 2n + (n+1) q (n²(H+1)+2),
    N  = (H+1)(J'+1).

With at least J' complete portions, use the same cut positions
in units of complete portions, now taking q(n²(H+1)+2) candidates.
The right window contains at most n(H+1) anchors with at most
n²(H+1) ancestors altogether. There are more disjoint left
windows than this at the chosen control. Outside the two windows,
n full retained portions on one side suffice even for a mixed
word. Inside them no crossing ancestral pair is possible. This
would shorten the path. We have proved that **every gap without
service births has length at most N**. In particular the bound
does not involve D, the number of initial slots, or a bound on
the multiplicity of an output.

## Short suffixes with few B edges

We record a separate estimate for use near a cutoff. It works
for arbitrary controls at the two ends, without any cycle
condition on the controls.

In an interval without B, protect the terminal work and designated
edges as above, for its own request x and number y of designations.
There are at most d = (n+1)(x+y)+y marked edges. In the remaining
forest each tree consists only of A operations. Represent it by
one ready credit per vertex at its root birth. The unmarked A
edges each require one credit. Conversely, if s of a tree's
credits are spent, execute the first s vertices in any parent-first
ordering, one at each assigned edge in chronological order.
Every later vertex has its input from an earlier edge. This is
the zero-signal case of the [waiting argument](waiting.md).

For completeness, in a shortest subsequence for this scalar
problem, repeated controls in a gap strictly increase the ready
balance. Otherwise delete the interval. A decrease between cuts
in a gap is at most q, by the successive record lows. Once the
balance reaches q(d+1)+d, simple connectors of length at most q
between prescribed edges suffice. In the prefix strictly below
this threshold, a gap starting at e and ending at f visits at
most f−e+2q+1 different balances. Each occurs at most q times.
Summing over at most d+1 gaps telescopes the differences, with
a loss at most d on prescribed edges. Including the threshold
edge, prescribed edges and suffix, length at most

    K₀(d+1),    K₀ = 10(q+1)²

suffices. If the initial balance already reaches the threshold,
use the connectors directly. The scalar replacement is legal
by the tree ordering just given. Hence an interval without B
in our minimum path obeys the same bound.

In an interval with at most b occurrences of B, split at those
edges. Work backwards through at most 2b+1 pieces, including
each B edge as its own piece. An upper bound on the required
stock norm increases by at most the length of a piece by tracing.
We can use the total p of designations for every piece. For

    R = 2 + (n+2) K₀,

each update of the upper bound z by adding the length of the
piece multiplies z+p+1 by at most R. Thus an interval with at
most b occurrences of B and end request x has length at most

    R^(2b+1) (x+p+1).

This argument restricts deletions and retiming to each individual
piece. It does not alter either cut of the interval.

## The control cycle test

Define v(t) to be the greatest number of A operations in a finite
operation tree from one t. Here we allow all templates repeatedly
to compute an upper bound. The empty tree is allowed. Acyclicity
gives the recursion

    v(t) = max( {0} ∪
                { [letter = A] + Σᵤ Cᵤ v(u) | t ↦ C is available } ).

The value of a supply is the sum of v over its individual slots.
For a control walk take its total additive value minus the number
of A edges. Call it profitable if the difference is positive.
Only cycles avoiding B are tested. When no such simple cycle is
profitable, every closed walk avoiding B has nonpositive difference
by decomposition into simple cycles.

The test matters even for unary operations. Fix s ≥ 1 and start
with 2s singles, each able to pay just one A. Use a control cycle
of two payments followed by an addition of one job with operation
word B A A A B A. Use a fresh type at each stage of that word
and no other transitions on those types, apart from projections.
After s cycles one can pay 3s times after the next B and s more
times after a further B. Each payment in these two groups can
be required by putting a designated zero-supply edge after it,
reached only through that payment. In the specified order, all
s cycles are needed since each increases total available service
by at most two. Each new job has one final leaf, so D has fallen
from 2s to s in a single A-run. Priority on internal operations
alone does not bound this loss.

## A common cutoff argument

We use this observation with different thresholds. Count all live
service inputs whose next vertex is A, whether internal or a leaf.
Suppose that from a cut with at least T such inputs the suffix
can be replaced in at most P edges while carrying all remaining
protected work. Here T and P can depend on h. In a minimum path
the suffix already has length at most P.

Let f be the first such cut, or the end of the interval if there
is none. Remove from consideration for the moment the suffix
starting at f. Split the prefix through f immediately before its
last n+1 occurrences of B, putting those occurrences and all
intervening and later edges in a tail. If there are fewer,
the entire prefix is the tail. Call what precedes it the early
part. The tail has length at most

    R^(2n+3) (m+P+p+1),

since at most m+P slots have to be supplied at f, by tracing
the actual suffix. This is the preceding short-suffix estimate
with its own two cut controls.

If the early part is nonempty, every cut in it, including its
end, has at least n subsequent B edges strictly before f. At
each such cut there are at most

    X = (n+1) T

live inputs. For each input choose a line to its first A vertex.
If there are j preceding B operations, that A is available just
after the jth following B edge by the greedy B schedule. For
j = 0 it is available now. The contributing inputs for one j
give distinct slots at that instant. None of these A vertices
can have been processed before that instant. There are at most
n+1 groups, each below threshold. This bounds the number of
live **slots**, even if a single slot represents arbitrarily
many future leaves.

The cut f may lie in a run or at either endpoint. If there is
no early part we use just the suffix and tail bounds. We do not
assume a bound on waiting slots just before the last B. In the
local comparison for the tail only the prescribed edges and
the traced demand at f must be retained. Internal marks chosen
for the analysis of the larger interval impose no additional
constraint on that comparison.

## When no cycle avoiding B is profitable

We use version 1 in this section. The proof also applies in
version 2 when the same cycle condition holds.

### Decreases in one run

In a gap, a single A-run has at most q **individual** decreases
of D. Otherwise take two cuts immediately after decreases with
the same control. After the first, every unfinished input waits
for B. It cannot advance before the second cut. Thus among the
old service inputs only ready singles can pay on this closed
walk. The protected work passes.

Suppose the walk has c A edges and uses s old singles. At least
c−s A operations were executed on descendants of its additions.
The additive value is at most c. All future A payments performed
on descendants of these additions together therefore number at
most s. Indeed their actual past operations and those future
operations are part of trees bounded by the same v values.
Delete the walk. Use the saved old singles to replace all such
future payments, one at each assigned edge. The affected service
subtrees, including B operations, can be discarded. No terminal
or designated work was born in the deleted gap. This contradicts
minimality.

Consequently an interval having at most k decreasing runs and
at most h marks has at most q(k+h) decreases. Marked edges
themselves do not decrease D. Splitting at a marked edge inside
one of these runs costs at most one additional run.

### A bound on downward variation

Throughout a gap, for any cuts i ≤ j,

    Dᵢ − Dⱼ ≤ C,    C = 10 q (n+2)².

We may replace j by a minimum of D from i through j. If there
are at most 2n+4 decreasing runs in this interval the estimate
follows at once. Otherwise keep the prefix through the first
n+1 decreasing runs, ending at a cut z just after the first
decrease of the last of those runs. At least Dᵢ−q(n+1) old
leaves are now ready singles by maturation.

Consider separately the last n+1 decreasing runs before or
through j, starting at the beginning of the first of those runs.
There are at most q(n+1) decreases in this portion. Since its
end is a minimum, the total D contributed by births in it is
at most q(n+1) too. By maturation, every unfinished job at j
comes from those births. The total number of future A payments
required from the service inputs at j is therefore bounded by

    Dⱼ + n q (n+1).

Ready singles give at most one each. Unfinished jobs give at
most n payments per remaining leaf.

If the claimed drop bound failed, take a simple control connector
from z to j by erasing loops in that portion. Pay its at most q
A edges with distinct ready singles from z. There are enough
left to replace all future A payments from the service inputs
at j. Retain all later service trees born after j and all
protected work. The part from z to j originally had length at
least Dᵢ−Dⱼ−q(n+1), which exceeds q. This saves an edge.

### Counting visits in a band

Suppose D stays in an integer interval of width w in a gap. Put

    Y = w + q(n+1),
    V(w) = (Y+1)(N+1) + q(w+Y+1)(Y+1)ⁿ + 1.

A prefix containing at most n+1 decreasing runs has births of
total credit at most Y, by the change in D and the bound on
decreases. Each service root contributes at least one credit.
There are thus at most Y birth edges. Splitting at those edges
and using the bound N gives length at most (Y+1)(N+1).

If there are more decreasing runs, use this prefix estimate
through the first decrease in the (n+1)st decreasing run. At any
cut thereafter use the last n+1 decreasing runs of the portion
up to that cut, including the current partial run if it has
already had a decrease. Their birth credit is at most Y. The
unfinished inputs have at most Y remaining leaves altogether,
by maturation. There are at most Y such inputs. Record their
multiplicities by type, the control, and the number of ready
singles. The latter lies between the bottom of the band minus Y
and the top of the band. There are at most

    q(w+Y+1)(Y+1)ⁿ

possible records. A repeated record allows deletion. Match the
later unfinished inputs by type to earlier inputs and use the
later plans on them. Each later payment of a ready single can
use an earlier ready single of any type by its zero projection.
The protected inputs were stationary in the gap. The records
therefore cannot repeat. This proves the length bound V(w).
The vector counts inputs, so this estimate does not enumerate
possible branching trees.

### Summing the gaps

Use the common cutoff with

    T = h + q(h+1) + 1,    P = T.

Indeed from that many A-ready service inputs, take simple
subsequence connectors between all remaining marks, including
a connector to the final control. Every unmarked A can consume
one of the inputs by its zero projection. All protected inputs
and subsequent marked births are kept. No control edge has to
be copied.

In the early part put

    Z = X + q(n+1+h).

Separate a terminal portion starting with its last n+1 decreasing
runs, including all later edges. If there are fewer, use the
entire early part for this portion. It has at most q(n+1+h)
decreases. The **number of live inputs** increases by at least
one per new service root. Each internal vertex consumes one and
produces at least one live input. Only a leaf spending can
decrease the count. Since the count at the end is at most X,
there were at most Z new service roots in the terminal portion.
Splitting at births and marks bounds its length by

    (Z+h+1)(N+1).

In what remains of the early part, D is at most Z at every cut.
Indeed there are n+1 decreasing runs ahead before the end of
the early part. Through the first such n+1 runs at most
q(n+1+h) old leaves can be spent, and by then each surviving
old leaf is on a distinct ready single. Their number is at
most X. This step is needed because the cutoff bounds slots
and one slot may have very many leaves.

Partition this remaining prefix at the marks. In a gap starting
at e and ending at f in units of D, the levels lie between e−C
and f+C by the drop bound. Between two occurrences of the same
level the band has width at most 2C, by applying that bound
from the earlier occurrence and toward the later occurrence.
Thus each level has at most V(2C)+1 occurrences in the gap.
Summing the numbers of levels over all gaps telescopes the
differences f−e, and each intervening edge loses at most one.
A bound for this prefix is

    (Z+h+(2C+1)(h+1))(V(2C)+1) + h.

Together with the terminal portion, the tail and the suffix,
these are affine bounds in m+p+1. In particular the coefficient
is independent of the multiplicities in any additive supply or
operation.

## When a cycle avoiding B is profitable

This section uses version 2. Work inside a strongly connected
component of the control graph containing an A edge and a B
edge. Both ends of every control edge used here lie in that
component. An interval with no available B is covered by the
short-suffix estimate with b = 0. With no A, simple connectors
between the marked edges suffice.

### A closed walk yielding ready inputs

Let a profitable simple cycle avoiding B have c occurrences of
A and base control u. Its length is at most q, allowing c = 0.
Its additions support trees with at least c+1 A operations by
definition of v. Take the first c+1 A vertices in a parent-first
ordering, and their ancestors. No additional A ancestor is needed.
Use only the additive slots and operation outputs on these
histories. At each birth or operation at most c+1 units are
needed, even with sharing of prefixes in a tree. These projections
are authorized since c ≤ q. No timing within the cycle is being
asserted yet.

Take M = 3q+4 copies of this cycle, followed by a detour from u
back to u visiting an A edge and a B edge. A detour of length
at most 3q+2 exists by strong connectivity. It may use zero
additive projections. Write W for the resulting closed walk,
a for its number of A edges and L for a length bound. Then

    L = M q + 3q+2,    a ≤ M c + 3q+2 < M(c+1).

In the forest of all M copies, take the first a+1 A vertices
in a parent-first ordering and their ancestors. Assign the first
a A vertices bijectively to the A positions of W. Assign every
needed B operation to any B position of W. Keep the last A
vertex unexecuted. Its input is a fresh ready single for use
after the walk. It has no descendant in the retained histories.

For the timing, number repetitions of W starting at zero. Each
repetition i gives a separate copy of the retained forest rooted
at its additions. An executed operation at depth d in that copy
runs in repetition i+d at its assigned position. This is the
one-period delay used in the [period argument](loops.md#enabling-the-untested-actions).
Every input is then available from a strictly earlier repetition,
even at coincident positions within W. Siblings have distinct
inputs. Different forest copies are disjoint. Batches on B may
be arbitrarily large. Each A position has just one assigned
operation template with one depth. From repetition n onwards
it receives that operation from the corresponding earlier copy.

During the first n repetitions at most na A positions need
additional payments. Use one initial ready input at each such
position. No reserved output is spent on this startup. For any
finite number b ≥ n of repetitions, omit operations scheduled
beyond the end and pass their inputs. At least b−n distinct
inputs of the unexecuted A vertex have arrived by the end,
one from each of the first b−n copies. Each is ready to pay
an A by zero projection.

### Applying the walk without losing the protected operations

Use the common cutoff with

    T = q + n L + 1,
    P = q + (n+q(h+1)+1)L + h + q(h+1).

From a cut with T A-ready service inputs, take a simple path
to u, using at most q inputs for payments. The remaining
inputs suffice for startup. Run W for n+q(h+1)+1 repetitions.
Then visit the remaining marked edges **in their original
order**, connecting by simple control paths and ending at the
required terminal control. There are at most h+1 connectors
of length at most q. The accumulated ready singles pay every
A on these connectors. Every marked A still has its original
protected operation.

Only the marked edges of the current suffix need to survive,
including any marked copy already used by the minimum path.
The new connectors and repetitions use copied control edges.
No operation belonging to the protected work is taken away
from its mark. Inputs for that work at the cut pass until needed,
and its later supplies are produced at their marks. Even if a
copied control edge or operation has the same template as one
of the protected occurrences, the copy uses only the explicitly
authorized projections. No unbounded positive-cost supply or
operation is duplicated. The walk and connectors fit P.

Now X = (n+1)T is independent of h. Throughout the early part
there are at most X live service inputs at every cut. In a
gap, repetition of the control and the exact vector of these
inputs allows deletion. Match all later inputs to earlier
inputs of their types and run their later histories, with the
stationary protected inputs kept separate. The early part
therefore has length at most

    (h+1) q (X+1)ⁿ + h.

The common tail and suffix bounds again give an affine total
in m+p+1. It is important here that the threshold for starting
W is independent of h. The walk produces the h-dependent reserve
after startup.

## Combining components and bounding the coefficients

For version 1 the nonprofitable argument applies directly to
the entire path. For version 2 split the minimum path at the
edges going between strongly connected components. There are
at most q component intervals and at most q−1 separating edges.
Each local comparison stays in the component. Even with a
global catalogue of operation templates, no one-use occurrence
assigned outside the interval is required inside it.

Here is one explicit way to combine the estimates. In each
local formula use h = (n+1)(m+p)+p as an upper bound. Take
the sum of the following expressions.

- For the case without a profitable cycle, sum the two early
  bounds, P and the common tail bound, using that case's T,P.
- For the profitable case, sum its early bound, P and the
  common tail bound, using its T,P.
- Include R(m+p+1) for an interval without B and h+q(h+1)
  for one without A.

All resulting expressions have nonnegative coefficients and
are affine in m,p. In particular V is evaluated at 2C independently
of m,p. Let K₁ be one plus this sum evaluated at m = p = 1.
Then each component estimate is at most K₁(m+p+1).
The bit length of K₁ is polynomial in n and log₂(q+1), since
all powers in the formulas have exponents polynomial in n.

Work backwards from the terminal demand. At a component interval
with current norm bound z, add its length to z to bound the
required input norm. This multiplies z+p+1 by at most K₁+1,
using the whole p at every component. Each intervening edge adds
at most one. After at most 2q pieces, the length is bounded by

    (K₁+2)^(2q) (m+p+1).

The exponent 2q accounts for the polynomial dependence on q,
rather than just its bit length, in the global coefficient.
The affine estimate also bounds the original path itself if
it admits no strictly shorter replacement in the specified class.

## Interface with layer proofs and limits

At a fixed allowed set, retiming a continuation once requires the
same newest type, neutral goal and set at the receiving edge.
These are determined by the letter and input slot type, as in
[the waiting lemma](waiting.md#use-on-a-layer-path). Moving its
whole tree then preserves its contribution to cost. This does
not authorize moving an additive side proof in version 1.

A possible implementation of version 2 would enlarge the class
of certified leaves in the [minimum-witness construction](paths.md#making-singleton-operations-available).
One would minimize over missing requests through at least q+2
and allow certified leaves through that norm. Each projection
of a proper continuation through q+1 would then be available
at zero extra cost. A copied edge through a continuation would
need a base supplying the distinguished slot together with at
most q+1 contributing slots for the projected additive supply.
The distinguished path child must still be the selected
occurrence. Other copied additive edges would need their
projected off-path supplies, also of small norm. These are
requirements on a proposed implementation. The abstract
estimate assumes the permissions directly. Verification that
the entire augmented table, support annotations and graph of
one-step justifications implement them is separate.

The proof uses acyclicity for bounded-depth retiming, maturation
and the valuation of supplies. With cyclic service ancestry an
old job can survive arbitrarily many decreasing runs. With a
second optional letter the intervening signal between two
decreasing runs need not advance a waiting job. Neither case
is covered. In particular this argument alone does not discharge
the three-letter block hypothesis of the [four-inner-type test](four.md).
