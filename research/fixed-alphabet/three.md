# Carrying reserves through strict changes

Working proof for [issue 2](https://github.com/mhenglein/TLCA-2-ticket-entailment/issues/2),
15 December 2026. This Codex draft proposes an EXPTIME upper bound
for provability, infinitude and finiteness at order at most three with
at most **three** inner binder types. The alphabet outside those
positions can be arbitrary. The argument uses [paths](paths.md),
[periods](loops.md) and the control restriction in [Inner.lean](Inner.lean).
The new compression is a paper argument.

## One path with several allowed sets

Read a path upwards. Number its successive sets in reverse order,

    S_d ⊋ S_{d−1} ⊋ ... ⊋ S₀.

Write block i for the part staying at Sᵢ. For i ≥ 1, crossing i,
of letter gᵢ, takes Sᵢ to Sᵢ₋₁. There are at most n crossings.
The upward transition at a crossing must process every input
of a type outside the next set. Slots with types in the next set
may pass. As on an ordinary letter edge at least one input must
be processed. On all letter edges outputs must be supported in
the destination set. Extra slots outside that set can be processed
by a certified zero-output projection. Crossings are always retained.
All stock sizes refer to lower bounds, so additional actual outputs
in the destination set cause no obstruction.

Use q controls and the permissions of the path proof. Write
D(a,t,S) if the uniform menu at letter a with destination set S
offers a zero-output projection on t. Thus it is possible to pay
one a edge with one t. A singleton output, when
mentioned, uses the same source as the zero projection. Assume the following.

1. These zero and singleton menus persist under enlargement of S.
   Every operation used in the path has its zero and singleton
   projections in the corresponding menu.
2. Put Φₐ(S) = S ∪ {t | D(a,t,S)}. Then Sᵢ = Φ_{gᵢ}(Sᵢ₋₁).
   Every ordinary letter edge at Sᵢ has Φₐ(Sᵢ) = Sᵢ.
3. If D(a,t,S) holds and D(a,t,T) fails for T ⊆ S, there is
   a uniform singleton operation on t at a over S producing some
   u in S ∖ T. Moreover D(a,t,Φₐ(T)) implies D(a,t,T).

For now suppose every block has at most two ordinary letters.
There are at most three letters in all, including the crossings.
Allow a subset P of these three letters to be optional on ordinary
edges. Crossings remain compulsory. A shortening has the same
end controls and initial stock, retains all crossings, and covers a
specified terminal demand of norm m. Operations with positive cost
may be retained on their original edges only, without duplication.
Zero and singleton projections in the uniform menus are freely
available. We prove a length bound with polynomial bit length in n
and the bit length of m, taking q ≤ 2n².

### Paths easy to shorten block by block

Suppose that in each block at most one letter remains compulsory,
except possibly in one block where two can be compulsory. Different
blocks may have different optional letters. Shorten each block to
a shortest permitted subsequence, starting with block zero and
working downwards. At each block use its original input stock.
Trace the resulting request to that input and then through the
original crossing below the block. The request at each cut is
covered by the original stock there, so the next block can be
handled in turn. To replay forward, process any extra positions on
a crossing by passing or using the guards.

By the [fixed-set bound](paths.md#eliminating-one-compulsory-letter),
G₁ bounds the norm through each ordinary block, except for at most
one use of G₂. Each crossing adds at most one. With no compulsory
letters, tracing never increases the norm. Thus we can use the
following uniform bound. Starting at m+1 iterate x ↦ G₁(x)+1
n+1 times, apply G₂ once and add one, then repeat the first
iteration n+1 more times. Call the result M. The total length
is at most

    E(m) = (n+1)(1+L₂(M)) + n + 1.

The extra slack covers keeping a single ordinary first edge,
provided it is treated separately at the start of upward replay.
The first edge is then below all the blocks just shortened.
All these bounds have polynomial bit length.

### A chain of available payments

Suppose a reserve of copies of t is available immediately before
an ordinary compulsory edge e of letter a in block i, with
D(a,t,Sᵢ). We describe which edges can be made optional on the
suffix beginning there, using at most one copy per surviving edge.
In the first case below the suffix will be handled recursively.
In the second case retain e as a separate first edge.

If D(a,t,S₀), make all ordinary a edges optional. Each surviving
ordinary a edge at Sₕ has t in Sₕ by the fixed point property.
Hence a copy of t can wait through all preceding crossings on its
way to this edge and pay it there. This works even if e disappears.

Otherwise choose the least j ≤ i with D(a,t,Sⱼ). We have j > 0
and gⱼ ≠ a, since D(a,t,Φₐ(Sⱼ₋₁)) would imply D(a,t,Sⱼ₋₁).
By assumption 3 a copy at e can become a slot u in Sⱼ ∖ Sⱼ₋₁.
This slot pays gⱼ over Sⱼ₋₁ by assumption 2. In blocks i through j,
after e and before crossing j, relax **both** a and gⱼ.
For an a payment a copy waits at type t. Again t is present at the
payment since it is payable there and the ordinary edge has a fixed
point. For a gⱼ payment change a copy at e to u and let it wait.
The slot u is present all the way to crossing j. Thus at most one
of the three letters remains compulsory throughout these blocks.

The continuing reserve is now available as u immediately before
crossing j. In general, suppose a type u in Sⱼ ∖ Sⱼ₋₁ has been
reached this way. Put b = gⱼ and let l be the least index with
D(b,u,Sₗ), so l ≤ j−1. In every block from j−1 down to l inclusive
there is **no ordinary b edge**. Such an edge would have a fixed
point at its set, forcing u to belong to Sⱼ₋₁.

If l > 0, the same reasoning gives a different letter gₗ and a
singleton operation on b at crossing j producing a type in
Sₗ ∖ Sₗ₋₁. Relax gₗ in blocks j−1 down to l. Since b is absent,
at most one letter remains compulsory. This establishes the same
situation at crossing l and the indices strictly decrease.

If l = 0, no crossing h with 1 ≤ h < j has letter b either.
Indeed D(b,u,Sₕ₋₁) would force u into Sₕ. Hence below index j−1,
each block h has neither b nor gₕ₊₁, the latter excluded by the
strict increase immediately after this block in descending order.
This leaves at most one letter. Block j−1 itself may have two.
This is the sole exception in the block estimate.

All reserved copies follow their individual routes in parallel.
An edge can process any number of distinct inputs. On the
retained e and subsequent crossings the copies follow one
singleton operation each when required, always using the output
only on a later edge. A copy paying an ordinary edge can then be
discarded. The routes assigned to later payments never depend
on the survival of an intervening ordinary edge other than e.
The ordinary edges not present in a shortening need no payments.

### Activating the reserve

Induct on p, the number of letters outside P. For p ≤ 1 take
Hₚ(m) = E(m). For larger p put

    h = E(m) + Hₚ₋₁(m) + 1
    B = m + 2h + n + 1
    J = (n+1) B
    Hₚ(m) = (n+1) q (J+1)ⁿ + n + h.

Choose a shortest permitted path. Call a type large if at least B
copies occur at a cut. Find the first **ordinary compulsory** edge
e where a slot of a type large at some earlier cut can reach a
paying source. The route can wait while its type remains allowed,
or use a uniform singleton operation, including on crossings.
As before the test concerns one line of descent, without requiring
the rest of the path to be executable simultaneously with it.

At e apply the preceding chain argument to the prospective paying
source. Either it gives an extra optional letter for the entire
remaining path, handled by induction, or the remaining path after
e has the easy block estimate. In the latter case keep e with its original
operations in the provisional shortening. In replay retain only
its traced operations, including one for the compulsory service
if otherwise absent. Use the same e to transfer additional copies
down the chain. In either case the relaxed shortening uses at most h edges.
Trace it back to the input of e. At most m+h inputs are needed.
Only the new relaxations need to be paid by the reserves.

Trace this request through the original prefix, paying for
otherwise uncovered compulsory steps, including the crossings.
At a cut before e any traced descendant of a large type that
participated in an ordinary compulsory step before e would have
given an earlier activation. The only possible reasons for tracing
those large slots are the at most m+h requests at e and the at
most n extra services on crossings. This bounds their combined
number by m+h+n. At the witnessing cut at least h further copies
of the large type are available. Keep the prefix up to this cut.
Replay its remainder on the traced inputs while sending the
additional copies along the chosen line to e. They pay the new
relaxations as just described. Unused surplus crosses by the
uniform guards.

Hence the original suffix from e already has length at most h.
Its original tight trace requires at most m+h slots. In the
prefix large types together need at most m+h+n as above and the
small types need at most nB. If there was no e the same analysis
applies with m final requests. Thus every tight trace on the
shortest path is bounded by J. Inside each block equal controls
and traced multiplicities allow deletion as before. This proves
the claimed length estimate. The induction has depth at most
three, so log₂(Hₚ(m)+2) is polynomial in n and log₂(m+2).

The same argument works on a path admitting no deletion, without
first choosing a shortest subsequence. The reasoning at a
non-retained e uses the input cut of the original e and starts
the shortened suffix at that same control. No reserve already
consumed at a crossing is counted again.

## Menus for finite witnesses

For true layer trees, take D(a,t,S) to mean existence of a neutral
layer at (a,t) with all holes in S. The projections to a singleton
are its individual output types. Assumption 3 follows from observing
an output outside T and from the following grafting property.

### Grafting at the same newest type

In a layer with newest type a, replace any one output slot u by
the output of a neutral layer at (a,u). This gives a layer of the
original control whose cost is the sum. Induct on the first tree.
A variable has no slot. A mode change passes to its child and an
application passes to the corresponding child, except for a slot
emitted directly for the left operand. In that case replace the
right-only rule by the both rule with the given neutral layer on
the left. At an abstraction an output slot is either a passing base
slot or an output of a selected continuation. In the first case
select that base slot too, using the new layer. In the second
apply induction to the continuation, whose newest type is a.
None of these changes requires an additional application type.
The abstraction rule is still simultaneous. Repeating for distinct
original output slots replaces them all, without acting on any
slot newly produced in the replacements.

Thus any layer for D(a,t,Φₐ(T)) can use independent guards over T
to fill all holes outside T, giving D(a,t,T). This also explains
why the same-letter condition is essential.

### Certified menus in the capped table

For provability the zero-cost leaves in the minimum-witness
argument of [paths](paths.md#making-singleton-operations-available)
need a little more bookkeeping. In addition to its existing rules
use the following two insertions.

1. For each inserted row store one **actual output support** and
   the truncated counts described below. Allow the zero request
   and any singleton from this support at the same control over
   the support itself. Trigger all these singleton insertions even
   if the zero row at that support already exists. Retain the usual
   enlargement rule.
2. If a neutral zero request at (a,t) is certified over S and
   for every u in S ∖ T a neutral zero request at (a,u) is
   certified over T, insert the former zero request over T.
   Its witness grafts those guards into every corresponding
   slot of the first witness.

Insertion 1 ensures that if D(a,t,S) is certified but D(a,t,T)
is not, for T ⊆ S, some uniform singleton projection lies in
S ∖ T. Indeed otherwise the chosen witness for the zero request
would give that zero request over T by insertion 1 and enlargement.
Insertion 2 gives D(a,t,Φₐ(T)) ⇒ D(a,t,T). All new rules are
sound for true trees. Only one realization per row is needed.

Here is the cost of obtaining actual supports when a real tree
can have far more than exponentially many slots. Let U be the
demand cap and R an upper bound on the number of rows. Number
first insertions from 1 to R. For insertion i store the witness's
output counts clipped separately at

    Cᵢ = (R−i+1)(U+2).

The preceding witnesses are known through at least Cᵢ+U+2.
Keep a back pointer to a successful local choice when the
multiplicity table finds one. At a lambda insertion process the
chosen nominal positions of the actual base witness, at most U+1.
Subtract the selected positions from their base coordinates and
use the chosen continuations on those positions. Pass every
remaining position in the parent set. On each remaining position
outside that set use the certified guard for its type. The same
formula works if one first removes all nominal positions and
restores each passing nominal position. For a grafting insertion
leave every position in T unchanged and use one guard copy per
position outside T. All of these choices describe genuine trees.

A subtraction of at most U+1 from an earlier clipped count still
determines the remainder clipped at Cᵢ. All other count operations
are sums and products on nonnegative integers. Clipping inputs
and the result at Cᵢ preserves the clipped result, including the
case of a zero factor. Thus support is exact. Ordinary applications,
mode changes, projections and enlargements need no subtraction.
One need not write down the full witness or an ordering of its
slots. Existence of a matching by type suffices. All insertions
use strictly earlier rows, and a row is never replaced by a later
realization. Enumerating sets, pairs of sets, possible rows and
iterations and using the local table still takes exponential
time if U has polynomial bit length. R can be taken exponential
and every Cᵢ has polynomial bit length as well.

## Applying the bound

For the missing-row minimum in the path proof, use the augmented
table just described. A proper subtree still certifies its zero and
singleton consequences, including every projected output of an
operation occurring on the path. After enlarging all annotations
maximally, the ordinary edges and strict crossings satisfy assumptions
1–3. At a crossing, extra types are dealt with by certified guards.
The guards can also apply to surplus from a newly chosen projection.
The same accounting argument rules out any shortening deleting a
regular edge. In particular a path through a continuation retains its
reserved occurrence and original off-path base when that edge survives.
A guard that does not fill a slot is never counted as a path child.

Start with any query norm at most m₀, where m₀ ≥ 1 has polynomial
bit length. The initial rank-decreasing region uses at most n+1
base edges, so the demand norm on entry into the inner region
is at most m = m₀+n+1. Each path has at most n strict changes
there. Separate its **last** block in descending order, where
all three letters might occur, together with its entering crossing
if present. The preceding part has at most two ordinary letters per
block, since the next strict change excludes its own letter. The
global path argument bounds the length of that part by H₃(m),
in particular the norm by m+H₃(m). It applies also with fewer than
three letters by padding with absent letters. If this part is empty
there is no need to use its estimate. The entering crossing adds
at most one. In the last block use the original G₃ estimate once.

Consequently one can take, for example,

    U = G₃(m + H₃(m) + 1) + 2.

This cap has polynomial bit length. All needed credits for the
minimum witness fit it. As in the two-letter proof, induction
back up the tree using the local rules contradicts the missing
row. This proves the proposed EXPTIME upper bound for provability.

For infinitude use the true menus. Follow the proof of
[the period test](loops.md#use-for-at-most-two-inner-types) with
three letters. On the path to the marked point shorten the part
before the last block in a single application of H₃, retaining
the original lower stock as input. The initial region needs only
the n+1 allowance. The crossing to the last block retains its
original witness, with at most one extra request. For the last
block use a shortest path and G₃. Each demand is passed down to
an original stock covering it, including at the mark. These
arguments apply regardless of which child was marked, by reserving
its selection as in the period test. A period uses at most three
letters and its weight estimate still has polynomial bit length.
Use the same graph test and answer its finite demands by the
augmented table. The auxiliary support and grafting insertions
supply no graph edges. Only the original one-step justifications
and strict strengthening give those edges. This gives the proposed
EXPTIME bound for
infinitude and by complement for finiteness on valid inputs.
The arguments apply at order exactly three and at order at most
three.

## Limit

At four inner types the chain may leave two ordinary compulsory
letters in many blocks. A second reserve may have to follow the
same chain as the first. It is not justified to count two coinciding
payments as removing two different letters. The general question of
hardness on some fixed alphabet remains open. See the
[example of converging payment options](merging.md).

## Internal review

One independent Codex reader checked the path argument, in particular
the transfer chain, the terminal exceptional block and the activation
charge. Another independently checked the grafting and truncated
counts against the layer and decision rules. The clarifications on
tracing the retained first edge and extracting all singleton facts
reflect their comments. This is a paper draft without external review.
The [Lean interface check](paths.md#scope-of-the-lean-check) covers
the control restriction and proof costs only.

Run `python3 -B research/fixed-alphabet/check_three.py` from the root
and compare with [three.txt](three.txt). With three slot types and
three letters the script enumerates nested sets up to relabelling,
crossing labels and thresholds for the zero menu satisfying the
displayed monotonicity and crossing conditions. It tries every
choice of new type at each transfer. In 781,716 routes, including
25,992 with three transfers, no route had more than one exceptional
block. The script checks availability in these small tables. It
does not test realization by layers, shortening of entire paths
or any time bound.
