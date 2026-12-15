# Compressing a period with few operation labels

The [three-letter argument](three.md) builds on this note and
extends its proposed upper bound to three inner binder types.

Working argument for [issue 2](https://github.com/mhenglein/TLCA-2-ticket-entailment/issues/2),
15 December 2026. Codex internal draft, with the order restriction
checked separately in [Inner.lean](Inner.lean).
The objective is an EXPTIME bound for infinitude and finiteness on
the same fragment with at most two inner types as [the path argument](paths.md). This is a
complexity question separate from the unrestricted finiteness decision
already proved in the repository.

## Interface

Read the [pumping paper](../../paper/layers.tex), §§5–9, and
[the path argument](paths.md). At a fixed allowed set S, use the
same q controls and n slot types as there. A letter step a must use
at least one operation from its menu. Any given operation can now
be used arbitrary numbers of times at any step of its letter, on
distinct input slots. It comes with a real finite continuation tree.
Any unneeded surplus can pass. An additive edge has fixed side
witnesses and a nonnegative supply. The weight of a path counts
edges plus individual operations on letter steps.

A period here is a nonempty enabled path taking a control p and stock
x back to p with stock at least x. Suppose x is productive (the output
of a real finite tree under S) and covers v of norm m. We bound the
weight of **some** period at p starting from a productive stock
covering v. Its initial stock can change. The bound has polynomial
bit length for fixed number k of letters and polynomial bit length
of q,n,m with n itself polynomial in the input size. Only the
letters actually occurring on the given period are used. With
none, retain a positive control cycle through p by deleting loops
between intermediate visits, using monotonicity of additions.
Below assume k ≥ 1.

## Slots that can pay for a letter

Write t → u if some available operation on t emits at least one u.
Use only the k letters and let reachability include the empty path.
Write A(t) for the set of letters of operations available at types
reachable from t. A chosen letter in A(t) can be paid after a chain
of fewer than n preparatory operations starting with one t.

Call a finite multiset of operation occurrences **balanced** when
every input can be assigned its own distinct matching output within
the multiset. This concerns total counts, with no timing condition.
Its net effect is nonnegative. In the directed graph from producer
to consumer each vertex has indegree one. Each weak component
consists of one directed cycle with finite trees issuing from it.
A self-loop is allowed.

Let R(t) be the letters that occur in some balanced multiset on
types reachable from t. A single specified such letter has a
balanced witness of at most 2n+2 operations. Keep a component
containing that occurrence. If it is on the cycle, keep its edge
and a simple path closing the cycle. Otherwise keep the cycle
operation from which the branch to that occurrence departs,
with **two distinct outputs**, one continuing the cycle and one
starting the branch. Shorten the return and the branch to simple
type paths, keeping the specified last operation. Additional
outputs are harmless. This proves the bound even for repeated
source types or two outputs having the same type. Both A and R
decrease by inclusion along reachability.

### Choosing reserves

Use decreasing positive thresholds B₀,...,B₂ₖ, specified below.
Initially choose no seeds. After i choices put

    P = union of the reachable types of all chosen seeds
    A = union of their A(t)
    R = union of their R(t)
    D = {t in S | A(t) ⊆ A and R(t) ⊆ R}
    T = S ∖ D.

Both P and D are closed under outputs and P ⊆ D. Inspect all
vertices of the original period, including both endpoints. If some
stock has at least Bᵢ units of some t in T, record that cut and
choose t as the next seed. Either A or R grows strictly. Thus after
at most 2k choices we stop, with every T coordinate strictly below
B = Bᵢ throughout the original period. The choices are made on the
original stocks, without discarding any copy on the period yet.

## A short walk on tested stocks

Keep the controls and T coordinates of the original period. At each
letter step keep just the operations with source in T. They account
for all outputs into T. At most nB such operations occur on a step.
Retain additive edges with their fixed supplies. We need to pay each
letter step now empty. Its letter lies in A since some original
D operation paid it.

Use the full nonnegative effect of the original period to match
each D input to a distinct D output of matching type. Outputs can
come from additions, T operations or D operations. This gives two
kinds of component.

- A tree of D operations starts from an output of a particular
  retained edge (an addition or a T operation).
- A component with no such root is balanced. All its letters belong
  to R. In fact all its types are reachable from a source on its
  cycle, and that source belongs to D.

Attach all trees of the first kind to their producing edges.
Give each edge a k-vector. Count one positive unit for every letter
of every attached operation. Subtract one for the label of an empty
letter step on this edge if that label is outside R. The total vector
is nonnegative, since every such step originally used an operation
from a rooted tree. Each coordinate of an edge is at least −1.

There are at most N = q(B+1)ⁿ tested vertices. Keep the endpoints,
a visit to every visited vertex and one edge of each of the k letters
with both endpoints. Keep a positive-length edge as well. Between
marks remove simple cycles, each of length at most N. The remaining
walk has length at most K = 10(N+k+2)². It visits a vertex of
each removed cycle. Reinsertions can therefore be made at these
vertices by cyclic rotation, with the same tested stocks.

Take the removed cycles' k-vectors as columns. Seek nonnegative
integer multiplicities dominating the negative of the retained
walk's vector. The original multiplicities suffice. Column entries
are at least −N and right sides at most K. By the one-sided integer
estimate in §8 of the pumping paper, with its explicit function U,
we may use multiplicities of total at most Uₖ(K+2), independently
of the sizes of the positive entries. Hence a walk of length at most

    L = K + N Uₖ(K+2)

suffices. Its tested start and end are unchanged. It contains an
edge of every original letter. On reinsertion copy each edge's
actual additive witnesses or T operations as well as its assigned
abstract trees. The terminal T stock dominates the initial one.

## Enabling the untested actions

For every empty letter step outside R, assign it a distinct rooted
operation of its label using the k inequalities. Mark exactly these
operations. Keep their ancestors to the producing edges. Delete
unmarked branches and contract unary unmarked chains by erasing
repeated input types. The next retained operation can use the same
type as before. Marks and branching vertices are kept even if their
input types repeat. With at most L marks there are at most L branching
vertices with two or more retained children and at most 4L+1 chains.
At most

    W = 10(n+1)(L+1)

rooted operations suffice. The contraction preserves the immediate
supply for each retained root and distinct outputs for different
children. Schedule each marked operation at its assigned step and
each unmarked operation at any step of its own letter.

For every empty step in R take a separate bounded balanced witness
on P, from a seed whose R(t) contains that letter. Schedule the
specified occurrence at the empty step and each other operation at
any step of its own letter. At most W operations in total are needed
for these balanced witnesses. An initial reserve of their entire
input vector suffices each period, since their total effect is
nonnegative. Every input is available even if all outputs arrive
too late within the period.

There remains a timing issue for the rooted operations. Number
repetitions starting with zero. An operation at depth d, counting
the first operation below an edge as depth one, runs in repetitions
d,d+1,... . Its input comes from the preceding repetition of the
producer. In particular it can be scheduled earlier within the
period than that producer, or even on the same edge. The matching
uses distinct outputs and all unused positions pass. For the first
W repetitions, pay any still missing letter step with a separate
slot of some P type admitting its letter, possible by A. These
temporary operations can discard all credit for their outputs.
They require at most LW further initial inputs. Every step is now
enabled at its actual time.

From repetition W on, each rooted operation runs once per period.
The D effect of additions, T operations, rooted operations and
balanced witnesses together is nonnegative by the matching.
T follows the short tested walk while carrying any surplus, including
in repetition zero. Keep the D part
of the requested v untouched throughout. Therefore it suffices to
start warm-up at p with a stock dominating the sum of the original
tested start, v restricted to D, and at most

    Z = (L+1)W

additional slots of prescribed types in P. The start after warm-up
will still cover v. The resulting period has weight at most
L(1+nB)+2W.

### Obtaining a productive starting stock

Assign each of the Z or fewer prescribed P slots to one seed that
can reach its type. A simple path of fewer than n operations suffices.
One copy of the seed per slot can realize all these paths in parallel
during n successive intervals each containing all k letters, using
at most one step per interval per copy. Additional outputs can pass.
We still have to show that these reserves coexist with the stock
needed by the short tested walk.

Visit the chosen cuts of the **original** period in the order in which
the seeds were chosen. Move forward, wrapping around the original
period as necessary. At every cut one can start with just its original
stock and reach a stock dominating the next cut's original stock,
since the full effect is nonnegative. After the last cut return to
the original start and add n full periods. The first cut is productive
by the original witness. In case of no seeds, the original productive
start already suffices.

Work backwards from the request for the original T start and v on D,
of norm at most m+nB. Shorten the last segment by the path lemma with
k compulsory letters and at most

    q' = q(n+1)2ᵏ

controls. An extra control component counts complete alphabets up
to n and tracks the subset seen since the last completion. This
retains n complete intervals. The same bound suffices without this
component for all earlier segments. For a request of norm at most
b, a tight trace through one shortened segment needs at most
b + Lₖ(b) inputs, using q' for Lₖ. These inputs are covered by the
original stock at the preceding cut. Add the reserve assigned to
that cut's seed, at most Z units of its type. This is possible if
the seed coordinate there was at least b + Lₖ(b) + Z. Use this
combined request as the terminal demand for the previous segment.
In forward replay, newly reserved inputs pass separately to the
last segment. A new reserve at a cut may have been a traced output of the preceding
segment. It is separate from the inputs traced for the segment starting
there, and remains separate in every subsequent replay. In the
last segment route all reserved copies along their simple paths,
using the retained complete intervals. Thus the entire prefix is a
sequence of genuine enabled contexts above a productive tree. The
zero and singleton projections here give numerical lower bounds. All
surplus in the actual continuations passes through the fixed set.

To specify the thresholds, set B₂ₖ = 1. For b ≥ 1 form L(b), W(b),
Z(b) above with B = b. Starting at m+nb, iterate

    x ↦ x + Lₖ(x) + Z(b) + 1

2k+1 times and call the result F(b). Take Bⱼ₋₁ = Bⱼ + F(Bⱼ).
If selection stops at i, every earlier cut threshold is at least
F(Bᵢ). This pays for all backwards requests, including every seed
reservation. Since k is fixed, the number of iterations and nested
calls is bounded in terms of k alone. Each function used has output
of polynomial bit length in n and the bit lengths of the numerical
arguments, by [the path recurrence](paths.md) and the explicit
integer estimate. All bounds are monotone, so a uniform period bound
is obtained by taking B = B₀ in L(1+nB)+2W. The prefix and warm-up
need not be searched. They prove productivity of the stock at the
new period.

## Use for at most two inner types

We give the connection to the graph of realizable demands to spell
out where the binary restriction enters. Use maximal enlargement Φ
from [the path proof](paths.md) with actual zero-demand realizability.
An actual tree admits such labels from the root down. Every extra
base type has a real guard. Along a descending path S never decreases.

For unbounded proof costs, use the largest-child argument of §7
of the pumping paper. The list of permitted function types need
not be subformula-closed. Use the numerical argument directly.
The number of holes in a layer is at most its cost by induction,
since an application introduces at most one hole and a lambda
retains at most its base length plus continuation output lengths.
Hence for largest child cost t a lambda has at most t continuations,
so the parent costs at most 1 + t + t² ≤ (t+1)². The application and
mode cases have the same bound. This avoids invoking Pump.heavy
with a list that fails its closure premise.
In paths of unbounded length read from the
leaf up, there is a pair of equal controls and allowed sets with
nondecreasing stocks. The cost bound at each fixed distance from
the leaf gives finite branching for the prefix argument, followed
by Dickson's lemma. The intervening segment is a period, enabled
also from its upper endpoint. If this segment has a base edge,
repeat it. The order-three control observation in the path proof
implies all its base letters belong to I, since an arbitrarily long
path cannot keep traversing bases with newest types outside I. The
restriction to functions headed by outer variables is a restriction
on each application rule and is preserved when reusing contexts. Otherwise all steps are
additive. Select the upper endpoint as the marked node.

From the closed root to the mark, pass credits and retain the marked
child at each step even at zero credit. A marked continuation needs an
actual selected slot. Use it as the extra choice if it receives no
credit. The path edge through it is additive. For each constant-set
segment in the final region with newest types in I, shorten upwards from its original
lower stock demanding the propagated credits at its upper end.
Use a shortest permitted subsequence, whose tight traces have the
G bounds. Here all feasible real operations are available, ignoring
surplus output in their projections. At the next strict change use
the original lower witness to continue the trace. The lower demand
at the mark remains covered by its original stock, where the period
is still available. This constructs a path of one-step requests
with realizable side premises. As in the binary proof, only G₁ is
needed before a strict change, and G₂ once at the end. Denote its
resulting bound including side demands by M. Explicitly, start at n+2,
iterate x ↦ G₁(x)+1 n times, then take G₂(x)+2. This has polynomial
bit length.

Use the period bound with m = M and maximize over the possible
numbers of letters up to two (include the additive case). Call it P*.
Apply the graph argument of §9 of the pumping paper with D* = M+P*.
The graph consists of realizable demands through D*, with edges to
actual designated children of one-step justifications and to strictly
stronger vectors at the same control and set. Guards alone never count
as children. Use the binary existence algorithm for queries through
D*+1, allowing its larger internal cap.

For clarity, at the productive start of the shortened period with
stock y and visit demand v, clip y at v plus the sum of all individual
source-count vectors of the period. Every clipped coordinate can now
pay for all its consumptions without gains, and the remaining ones
are unchanged. The period still covers the clipped vector at the end.
Tracing that vector back gives a positive-length chain of justifications
returning to a demand below it, using norms at most the clipped norm
plus the number of edges, hence at most D*. The actual stocks dominate
the numerical replay throughout. Strengthening connects the original
request to this cycle and closes it when necessary. In the other
direction every justified child edge adds positive cost in reverse,
strict strengthening cannot form a cycle alone, and a reachable
productive cycle gives arbitrarily large proofs.

All tables and the graph therefore fit deterministic exponential
time for at most two inner types, conditional on the path and period
arguments. Reject out-of-range inputs separately. On valid inputs
finiteness is the complement of infinitude and includes emptiness.
No conclusion about arbitrary constant alphabets follows from the
binary prefix estimate.


## Review status

Two internal Codex readers independently checked the proposed period
bound, including matching, delayed scheduling, the seed thresholds and
the graph interface. The text incorporates clarifications about the
surplus in a productive starting stock and the point at which reserved
inputs become disjoint from the traced replay. For the underlying
decomposition and cardinality facts see `Pump.closed_iff`, `Pump.heavy`
and `Boundary.finite_inhabitants`. The new estimates are paper arguments.
The refinement to two inner types received a separate internal
review. See the [scope of the Lean check](paths.md#scope-of-the-lean-check)
for the control restriction. There has been no external peer review.

## Finite replay checks

Run `python3 -B research/fixed-alphabet/check_paths.py` at the repository
root and compare with [paths.txt](paths.txt). The [script](check_paths.py)
checks 2,292 explicit examples of the activation argument with
zero to three optional moves, a shortened suffix of one to five
edges and at most two earlier compulsory steps. It also checks 363
schedules for delayed rooted chains through depth five with three
possible time slots per operation. It rejects the use of a new output
as an input at the same step. It checks supplied schedules, without
computing the global bound, the integer solution or any decision on
an input type. These finite examples cannot prove the estimates.
