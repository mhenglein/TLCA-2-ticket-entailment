# An alternating clock with two test letters

Research argument for [issue 2](https://github.com/mhenglein/TLCA-2-ticket-entailment/issues/2),
15 December 2026. Codex draft for review, without a new Lean check
or external review. The upper bound uses the paper arguments on
[fixed sets](paths.md), [reserves](three.md) and [waiting](waiting.md).
The counterexample at the end is independent of those estimates.

The [merging example](merging.md) has two sources which can lose their
distinct payment options at the same crossing. Can such a clock keep
arbitrarily many counter identities separate? We add an explicit
controller, tests, branching and reusable positive arithmetic
capacities. **Provability for the resulting scripts is in EXPTIME**,
conditional on the cited estimates. Clock letters can occur in any
order and arbitrarily often. Direct variables for the test types can
even be omitted. The argument permits only the heads specified below.
The complexity of general order-three types on a fixed alphabet
remains open.

## Scripts and their types

Take four distinct letters A,B,C,D and let g₁,g₂,... alternate A,B,
starting with A. For 1 ≤ i ≤ r and x in {C,D}, take the pairs of
[types from the example](merging.md#spine-construction),

    T(i,x) = tag(i,x) → E
    F(i,x) = g₁ → ... → gᵢ → x → T(i,x).

Here r ≥ 1 and a tag stands for a list of domains over U,V. The
2r tags have common length ⌈log₂(2r)⌉ and are distinct. Include one
exterior variable of each F. Independently for each pair, include
or omit a variable of the direct type T.

Use a finite list of controller heads, one exterior variable per entry.
Write Q(s) for a state, M for the marker and a for any of A,B,C,D.

| Instruction at s | Head |
| --- | --- |
| Introduce a | (a → M → Q(p)) → Q(s) |
| Change state | Q(p) → Q(s) |
| Test (i,x) | T(i,x) → Q(p) → Q(s) |
| Split | Q(p) → Q(t) → Q(s) |
| Call a capacity | G(o,a) → Q(p) → Q(s) |
| Stop | M → Q(s) |

Include the packing head M → M → M and the heads of the
[positive capacity circuits](capacity.md#construction). A call
G(o,a) has data type a and value B(o). Each circuit has private
states and exactly the heads visited from its designated output.
It can be called repeatedly. The circuits share a scratch atom
and a delimiter atom. No controller call occurs inside a checker,
so a new call has no exterior checker scratch or delimiter.

Use the [state words](coding.md#state-words-suffice) with one disjoint
enumeration of all controller and circuit states. The three state
atoms, scratch, delimiter, marker, four letters and U,V,E are all
distinct. Close the list of exterior variables in any fixed order,
then one variable of type M, over Q(root). Unlike the menu example,
there are no older positions of A,B,C,D or auxiliary head for Z.
The printed type uses at most thirteen atoms. Every immediate domain
of a head has order at most one, giving closed order at most three
under the [project convention](../../Ticket/Shapes.lean). The four
payment labels below concern the controller. The marker, state and
checker protocols can introduce further inner binder types.
The controller, gates and circuits are explicit. There is no binary
constant standing for a repeated subterm in the printed type.

## Positions in normal proofs

Use [long normal proofs with exact supports](coding.md#state-words-suffice).
The fresh state bits compare states exactly. Indeed at a state body
each child call uses only its own bits among the bits available at
its entry, by induction. The other arguments have no use for state
bits. All the fresh bits therefore occupy the trailing state slots
bijectively in order. This applies to the checker heads as well.

In a test argument the only heads returning E are F and the direct T
variables. The fresh U,V positions must occupy all the tag slots
bijectively in order, since the earlier arguments use
other atoms and must be variables. Hence the test uses precisely its
own direct variable, if present, or its own F. An F application
requires the following positions in strictly increasing order,

    g₁, ..., gᵢ, x.

The exterior head is older than all such positions. Adjacent letters
differ, so the nondecreasing order imposed by successive applications
is strict here. Different tests may share positions.

A call of value B(o) can cover at most B(o) distinct exterior
positions of type a by the [capacity bound](capacity.md#the-upper-bound-on-the-number-of-positions).
It needs at least one available a. Otherwise it has neither a nor
scratch. Constants and sums fail by induction. In a product either
the first left argument fails or, with zero iterations, the end
checker has no scratch and fails. Conversely any nonempty choice
of at most B(o) positions works. Give them to the
[capacity construction](capacity.md#realizing-the-capacity) in order,
padding by repetition. This uses every head of that checker.

These conditions suffice if every introduced position is used and
the exterior heads are covered. At each stop pack all markers in
order, repeating one when needed to use the packing head. Every
returned child state then uses the newest marker available at its
entry. This marker is newer than all its exterior clock and data
positions. Thus a test, split or checker can precede the recursive
argument. At an introduction the preceding marker remains used
after abstraction over a and the new marker. Restore the bits
locally as in the state coding proof. Conversely inspecting any
long proof supplies the described choices and covers. In particular
the marker discipline adds no restriction on how different tests
share letter positions.

## Exact stock description

Keep the following finite information at each controller node.

- Record downwards the length j, capped at r, of the longest prefix
  g₁,...,gⱼ embedded as a subsequence of the binder path. Initially
  j = 0. On introducing a, increment j exactly if j < r and
  a = gⱼ₊₁. For each x in {C,D} save the value of j at its latest
  introduction, or −1 if absent. An F(i,x) can be used individually
  exactly when this saved value is at least i. Require this on choosing
  F. Four presence bits suffice for the individual capacity checks.
- Record upwards which exterior controller and gate variables have
  been used, taking unions and adding the chosen heads. Choose F or
  the direct variable at the test itself. Require all exterior heads
  to be covered. A call can always use all the private heads of its
  circuit. These finite controls, including the state, have polynomial
  bit length. Write q for an upper bound on their number.

Read stocks upwards. At a test choosing F add one unit t(i,x).
A direct test adds nothing. A checker adds B(o) raw units e(a).
A split adds both child stocks. Changes of state preserve stock and
a stop starts empty. Besides the t and e units, use wᵢ for the
obligation to find gᵢ,...,g₁, in this order upwards. Write w₀ for
no output. On removing an introduced position, make a nonempty
simultaneous selection of distinct input slots. The operations are

    t(i,x)  on x   gives wᵢ
    wᵢ      on gᵢ  gives wᵢ₋₁
    e(a)    on a   gives no output.

Pass all unselected slots. At the root only t and e can remain.
These are stock labels in this controller description. They need
not be the literal holes of an individual layer.

An F choice assigned to an x position must use that very position,
and wᵢ then requires the earlier alternating prefix. An unused t
can be completed independently at the test by its saved-value check.
This is why even mandatory F tests work. Such a completion need not
be available in the shorter prefix at a cut where t was passed. It
is available at the test, also after shortening, since the controller
retains the downward information there. A checker charged nothing
uses an available a by the presence check. Any positive number of
charges up to its value gives a valid list. Conversely an actual
proof gives the batches by taking all the F lists and one checker
unit per distinct position used in each call. The stock description
therefore preserves provability in both directions.

### Allowed sets

Put all t,e in each Sⱼ, and include exactly w₁ through wⱼ. At a
cut with prefix length j, every remaining wᵢ with i ≤ j can be
completed on the path to the root, even in the presence of other
assignments, by sharing positions. Larger i are impossible. It is
therefore exact to impose these sets and to ignore surplus in the
destination set when computing lower demands.

These sets and operations satisfy the
[three menu assumptions](three.md#one-path-with-several-allowed-sets).
Write D(a,u,S) when the indicated operation on source u at a has
output allowed by S. The zero and individual output projections are
available as lower bounds and persist under enlargement. The update

    Φₐ(S) = S ∪ {u | D(a,u,S)}

on Sⱼ is precisely the prefix update. If D first becomes true on
enlargement, its unique output lies in the difference. Also
D(a,u,Φₐ(S)) implies D(a,u,S) because consecutive letters of any
payment chain differ. In particular every extra wⱼ at a crossing
from Sⱼ to Sⱼ₋₁ can use the gⱼ payment. Independent completion of
untracked surplus justifies each projection onto zero.

## An affine estimate before saturation

Use the [fixed-set path notation](paths.md#path-setting) with
n = 3r+4 stock types and q controls. A path through a split takes
the other child's stock as a fixed additive supply. In an ordinary
block at Sⱼ with j < r, gⱼ₊₁ is absent. Thus there are at most
three ordinary letters, C,D and one of A,B. Every slot can move
at most twice in the block. A t may turn into a w, which may
advance once before the other clock letter would be required.
At j = 0 no w is present and no t payment is enabled.

First suppose only b is compulsory. Trace the individual histories
of m terminal slots. Protect their additive births on this path and
all their operations, at most 3m edges. Keep those slots separate,
subtracting their births from the corresponding supplies. A b edge
with a protected operation is already paid.

On the remaining slots there is no terminal demand. Each can serve
b at most once. If b is C or D, an eligible t or matching raw slot
is ready now and no other slot can become eligible. When b is the
available clock letter, a matching w or raw unit is ready. A t(i,x)
with i ≤ j and gᵢ = b becomes ready at the next x. Ignore all
other slots. Advance all waiting slots at their first opportunity.
This loses no payment since C,D are then optional and there is no
remaining demand except for b. Keep one debit per unpaid b edge.
Outputs after a debit cannot serve b again in this block.

This is exactly the [scalar problem with signals](waiting.md#a-scalar-path-problem),
with waiting words of length at most one, at most two signals,
and at most 3m designated edges. A signal can process all the
waiting slots in parallel with any protected operations since
their inputs are disjoint. An additive edge contributes the residual
supply after its execution. Use K(q) from that lemma, taking the
maximum for up to two signals and length bound one. We obtain
a shortening of length at most

    h(m) = K(q)(3m+1).

Restore the protected histories on their retained edges. Every
other payment uses a matching original or converted slot, with
any unused output passed. This proof uses only the scalar lemma.
There is no need to move an operation with a positive-cost
continuation to another edge.

For two compulsory letters apply the
[first-activation argument](paths.md#eliminating-one-compulsory-letter)
with this h after relaxing one of them. Thus for a path admitting
no deletion, every tight trace in the block has norm at most

    J(m) = (n+1)(m+2h(m)+1).

Indeed at the first activation the shortened suffix needs at most
m+h(m) inputs and h(m) extra payments. Before it large types
contribute only to those suffix inputs, as in the cited proof.
The same bound suffices with fewer compulsory letters, using
the one-letter length estimate or tracing without increase.
It is affine in m and the coefficients have polynomial bit length
in n and log₂(q+2).

## Across changes of the allowed set

Separate the last block in descending order and its entering
crossing, if present. All earlier blocks have j < r. Apply the
[reserve argument](three.md#activating-the-reserve) to this earlier
part with **four** letters, using J where the three-letter proof
used its affine G₁. Here are the parameter changes and the payment
routes.

The easy case now allows two compulsory letters in each block,
with at most one exceptional block allowing three. Shorten block by
block from the root end as in [the easy case](three.md#paths-easy-to-shorten-block-by-block).
Use J in the ordinary blocks and the original G₃ in the exception,
adding at most one per crossing. Starting at m+1 iterate
x ↦ J(x)+1 for n+1 steps, apply G₃ once and add one, then repeat
the first iteration n+1 more times. Call the result X. A uniform
length bound, with slack for keeping a single starting edge, is

    E(m) = (n+1)(1+L₃(X)) + n + 1.

As in the reserve proof, take the first ordinary compulsory edge
reachable by a payment from B copies of a type at some earlier cut,
including its own input cut. Here reachability follows one unit,
allowing waiting and singleton payments on the original edges.
Write a for this edge's letter and consider copies arriving at a
source which can pay it. The threshold B is specified below.

If the source pays a over S₀, relax a throughout the remaining
ordinary edges. Each copy can wait until its assigned a payment
because every ordinary a edge has a fixed point under Φₐ.

Otherwise the operation emits some wₛ with s ≥ 1 and a ≠ gₛ.
Retain the activating edge. Through block s inclusive, before
crossing s, relax both a and gₛ on subsequent ordinary edges. A copy
can wait at the source to pay a wherever needed, again by the fixed
point property. For gₛ it changes to wₛ on the retained edge and
waits at that type. Continue at crossing s by turning copies into
wₛ₋₁. At every subsequent block i with 1 ≤ i < s, relax gᵢ.
Copies follow the successive crossings down to wᵢ, then wait to
pay the assigned edge. The only other possible ordinary letters
there are C,D. Block zero alone can have three compulsory letters.
Each reserved copy makes a distinct trip, with at most one needed
per surviving newly relaxed edge. No output is used as input on
the same step.

Thus the first case reduces the number p of unrelaxed letters
by one. The second has the easy estimate after retaining the
activating edge. The prefix and replay proof in three.md uses
only the uniform projections, the mandatory crossing bound and
these two suffix alternatives. Explicitly take Hₚ(m) = E(m)
for p ≤ 2, then for p = 3,4 take

    h' = E(m)+Hₚ₋₁(m)+1
    B = m+2h'+n+1
    Hₚ(m) = (n+1) q ((n+1)B+1)ⁿ + n + h'.

At any cut call a type large if its count is at least B.
Before the first activation any descendants of large types used
to pay ordinary compulsory steps would have given an earlier
activation. Thus at most m+h'+n large slots are required there,
including the crossing payments. The threshold B leaves the h'
further copies for the new relaxations. If there is no activation,
the same argument applies with just the m terminal requests and
the at most n crossing payments. As in three.md, the small types
contribute at most nB, and repeated controls and traced vectors
in a block allow deletion. This bounds the length of a path
admitting no deletion by H₄(m).

### Decision procedure

Minimize the number of controller nodes in an accepting tree.
On each branch record the finite controls above. A deletion
preserving its terminal demand and end controls preserves the
upward masks and the downward flags. Keep siblings on surviving
splits and replay toward the root, using the allowed sets for
any surplus. Thus such a deletion would contradict minimality.
Trace lower demands downwards from zero at the root, keeping an
input for every credited output and one selected input when
otherwise unpaid. Use 1 as an upper bound on the initial norm.
The earlier part has length at most H₄(1). Its next crossing, if
present, costs at most one extra slot and the last block uses
the [original G₄ estimate](paths.md#eliminating-one-compulsory-letter)
once. A sufficient cap is

    G₄(1+H₄(1)+1)+2.

The argument allows exponentially many finite controls. In the
fixed-set recurrences at fixed depth the binary length grows by
a polynomial in n, log₂(q+2) and the bit length of the argument.
The waiting estimate has the same bit bound on K(q). Iterating J
polynomially many times adds only polynomially many bits. The
other recurrences above have fixed nesting depth, so the cap still
has polynomial bit length.

Saturate from the empty table. A row asks for a subtree at a
particular finite control, including the inherited flags and the
mask returned to its parent. Its stock must be supported in the
allowed set and cover a requested vector of norm at most the cap.
Stops supply zero. Check the local control updates on every insertion.
An additive supply can cover any part of the request it dominates.
Split a request between the children of a split. On
a binder choose sources of credited payments, passes and at most
one additional payment if needed. The number of slots requested
from the child is at most one plus the request norm. The choices
are counts per stock type since each source has at most one
nontrivial operation at this letter. At a strict change advance all
unrequested wⱼ as well. The root request has the initial downward
flags, full mask and zero vector. The rules are sound by replay.
The minimum tree above proves completeness for that request.
Clip positive circuit values at the cap during evaluation. There
are polynomially many stock types, hence the vectors, choices and
table iterations all fit
deterministic exponential time. By the time hierarchy theorem,
a polynomial reduction printing such scripts cannot establish
2-EXPTIME hardness.

The proof depends on the single chain of obligations left by each
F use. A gate producing several new obligations at a payment or
permitting repeated payments of one compulsory letter along a
single history within an earlier block needs a separate argument.
For example the [mixed stretches](gaps.md) have longer C,D
prefixes than the gates studied here.

## A direct failure of scheduled scratch reuse

Here is a separate counterexample to a way of adapting the
[nested generator](capacity.md#a-failed-reversal-with-nested-loops).
This part uses neither the scalar estimate nor the reserve argument.
It allows k fixed scratch colours and a separate output atom O,
all distinct from the A,B clock. With C,D as scratch colours,
use exactly the tests above. For k colours extend the distinct tags
to all pairs of a threshold and a colour, using a common length
of at least one. The final checker has
data type O. These are extra assumptions for this example.

Write b(0) = 2, b(i) = b(i−1)² and Nᵢ = b(i−1) for i ≥ 1.
An intended occurrence of L(i,t) produces b(i) positions of letter t.
Its scratch colour c may depend on this occurrence. The intended
word is

    L(0,t) = +t +t
    L(i,t) = L(i−1,c) [read(c) L(i−1,t)]^(Nᵢ).

Each read uses a position from the prefix call, with a bijection
at each level. A read can use any F(s,c) applied to chronologically
ordered clock positions g₁,...,gₛ and then to the indicated c
position. Different reads can use different thresholds and share
clocks.

Assume a finite controller has a path for this intended word at
L(d,O) before comparison with the final capacity. It can insert
clock and silent instructions. Apart from the stated position uses,
all path conditions are finite state. There are no other obligations
on generated letters. Use the ordinary marker protocol above.
Protect each inserted clock, one witness for its use and a use of
each mandatory head. Allow further protected transition occurrences.
Suppose the number q of states and total number of protected
occurrences on this path are singly exponentially bounded in d.

For all sufficiently large d in such a family there is a shorter path
leaving strictly fewer than b(d) output positions. Every scratch
position is still used exactly once. Every retained read uses
its original gate and clock positions.

### Proof by deletion

There are N_d disjoint output-producing calls L(h,O), h = d−1.
Choose one containing no protected occurrence. This is possible
since N_d eventually dominates every singly exponential function
of d. In particular the chosen call contains no clock. Follow its
prefix calls down to level h−k. Among these k+1 calls pick two
i < j with the same scratch colour cᵢ = cⱼ. Each call at level
r < h on this chain has output colour c_(r+1). Put K = Nᵢ.
For large enough d, K ≥ 4q^(k+3).

For each r from i+1 through h, consider the N_r+1 iteration
boundaries of the loop at level r on this chain. Within any q
consecutive iterations there is a nonempty interval with equal
boundary states. Take disjoint groups of q iterations. By
pigeonhole some length t_r between 1 and q has at least
N_r/(2q²) disjoint removable intervals, since N_r ≥ 2q.
Use the product T of these lengths, so T ≤ q^k. At level i
record the controller state and the iteration number modulo T at
each of the first qT+1 boundaries. Remove the interval between
two equal records. Its length ℓ satisfies 1 ≤ ℓ ≤ qT and T
divides ℓ.

Let δᵢ = ℓ and set, for i ≤ r < h,

    δ_(r+1) = δ_r N_r − ℓ [r+1 = j].

The bracket equals one at j and zero otherwise. All counts are
positive and divisible by T. Since N_(r+1) = N_r², every ratio
δ_r / N_r is at most ℓ/K ≤ 1/(4q²). At each r > i delete
δ_r/t_r of its disjoint intervals. There are enough intervals
and some iterations remain. Deletions at distinct levels are
disjoint because the lower call is in the prefix, before the
affected upper loop. Silent instructions can be included between
the chosen boundaries. Each deletion preserves the controller
state at its ends.

The deletion at i leaves ℓ unused prefix positions of colour cᵢ.
Reserve those positions. Each iteration deleted at r removes N_r
outputs for the parent. Match the retained parent reads to its
remaining prefix outputs, except at j where the ℓ reserved
positions join those outputs. The recurrence gives the required
counts exactly. All rematched positions precede their reads and
all the clock arguments are older than every rematched position,
since there is no clock inside this L(h,O). Thus each gate
application satisfies the same chronological condition after
rematching. The continuation still uses the newest local marker.
Pack the remaining markers in order at the end.

The new positive output count is b(d) − δ_h N_h. The
[checker of capacity b(d) − 1](capacity.md#a-failed-reversal-with-nested-loops)
therefore succeeds by repetition. This rules out forcing a lower
bound b(d) by this generator under the stated assumptions. It
assumes the intended generator path is admitted independently
of the terminal comparison. It does not cover additional
obligations coupling the calls or arbitrary generation protocols.

## Bounded checks

Run `python3 -B research/fixed-alphabet/check_clock.py` at the
repository root and compare with [the receipt](clock.txt).
The [checker](check_clock.py) uses the [existing term checker](../../scripts/check_fixed_alphabet.py)
on two explicit split proofs, with and without the direct T variables.
Both use the binder sequence C,A,B,A,C,D and a capacity of two.
Changing the final C argument of the ABA test to the older C
violates the application condition and is rejected in each.

For L(2,O) the checker verifies two further order-three normal terms
with a single initial clock A and the same scratch colour C at both
levels. The intended proof has sixteen O positions at capacity
sixteen. Shortening the first inner loop to one iteration leaves
one scratch position and two fresh outputs of the same colour.
Three outer iterations give twelve O positions at capacity fifteen.
These small examples check the typing of supplied choices, without
claiming the controller forces the longer word.

The script also compares direct increasing lists
with the simultaneous stock rules on all four-letter contexts
of length through five, using at most two calls at arbitrary cuts.
It uses clock prefixes through ABA, both test letters and capacities
of two. It checks 77,370 eligibility conditions and 129,345 families
of lower coverage demands. A further 20,988 comparisons concern a
split after at most three common positions, with at most one new
position and one call on each arm. The two local positions have
different identities even when their letters agree.

Finally it checks 85,863 instances of the deletion arithmetic
for k through five and q through ten, starting at level six and
sampling interval lengths. It checks divisibility and the available
interval count. It does not enumerate entire controller words.
These finite checks do not prove the path estimates, the typing
equivalence or the asymptotic statements.

An independent internal Codex reader checked the test and state
protocols, the reduction to delayed credits, the disappearing
clock letter and the arithmetic of the scheduled deletions.
These arguments have no new Lean check or external review.
