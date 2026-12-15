# Single-use credits with delays

Research argument for [issue 2](https://github.com/mhenglein/TLCA-2-ticket-entailment/issues/2),
15 December 2026. Codex draft for review. This is a path estimate
under a restriction on service ancestry. It does not settle the
case with arbitrarily many changes between compulsory and optional
labels on one service line.

## A scalar path problem

There are q finite controls and an alphabet of r optional letters.
An initial stock consists of individual credits with waiting words
over these letters, each of length at most n. The empty word is
ready. An edge may be any of the following.

- A signal of optional letter b deletes the first letter of each
  current waiting word beginning with b.
- A payment must consume one ready credit.
- A neutral edge does nothing to the existing credits.

Every edge then adds any fixed multiset of fresh credits. There is
no upper bound on the multiplicities. A path has designated edges
which must be retained. It is feasible if every payment can be
made. A shortening is a feasible edge subsequence forming a path
between the same controls, from the same initial stock, retaining
every designated edge. Waiting progresses greedily. If a signal is
available, advancing a credit earlier can never delay readiness.

**Claim.** At fixed r, every feasible path with h designated edges
has a shortening of length at most Kᵣ(h+1), where log₂(Kᵣ+2) is
polynomial in n+1 and log₂(q+1). There is no final stock condition.

We give an inductive proof for paths using a subset U of the signal
alphabet. Waiting words may contain letters outside U. Some
arguments concern intervals in a longer path, where all letters
may occur again after the interval. A gap has no designated edges.
A complete interval for U contains every signal in U. For nonempty
U use the greedy disjoint complete intervals, cutting as soon as all
letters have occurred and starting again. The cut edge terminates
the interval, and the part before it omits at least one letter of U.

### Signatures of future readiness

At a given cut consider the entire future signal word, ignoring
payments and other edges. The time to finish a waiting word is the
position of its last greedily matched letter, zero for a ready
credit and infinity for failure. All comparisons between such times
for words of length at most n can be recorded by a signal word of
length at most

    Pᵣ(n) = (n+1)^(r+1).

Indeed keep the union of positions visited in the greedy matches.
Each match and its success or failure are preserved, and relative
order and coincidences are unchanged. For the size bound, partition
the word at the first n greedy complete intervals, or as many as
exist. A match of length at most n must finish by the nth such
interval if there are n. Otherwise include the incomplete tail.
In the at most n+1 portions preceding the cuts or forming the tail
a match starting earlier continues by greedily matching a residual
word of length at most n. These portions omit some letter, so
induction bounds the number of kept positions by
(n+1) times the preceding bound plus n cut positions. More precisely
the recurrence p₀ = 0 and pⱼ = (n+1)pⱼ₋₁+n gives (n+1)ʲ−1,
which suffices. The empty waiting word uses no position.

Call the resulting short word the signature. With equal signatures,
the ranks of completion times for each particular waiting word agree
at the two cuts, even though elapsed times can differ. If two groups
of waiting credits give the same histogram of ranks (including
infinity) at such cuts, the earlier group can replace the later one
on the **later** suffix. The equal signatures preserve the ranks
of the earlier waiting words when evaluated on that suffix. Matching
by rank then gives the same readiness times there.

### Short intervals

We give details of the induction, including the counting bounds.
Assume the claimed estimate available with constant K for every
strictly smaller signal subset, using the original r in the signature
bound. We can increase K to cover all of them. For nonempty U, a
path with at most n complete intervals for U can be shortened to
length at most

    L(h+1),    L = [10(K+1)(n+2)²]^(n+2).

Keep its at most n cut edges and, to guarantee their completeness,
one edge per required letter in each interval. In this display
replace n+2 inside the brackets by n+r+2 when r may exceed n.
There are at most nr extra protected edges, allowing the final cut
itself as the witness of its own signal. Work backwards through
the at most n+1 smaller-alphabet pieces and the individual cut edges.

For clarity, if s future payments use specific earlier credits
at the end of a piece, retain the births in the piece of these
credits, if any, and the at most n advances per credit that occurred
in it. Set these s credits aside from the initial multiset and
additions wherever they appeared in this piece. They were not
consumed here. The smaller-alphabet induction applies to the
remaining system on that piece, with at most h+nr+(n+1)s marked
edges. On reintroducing the reserved credits each advances at
least as far as requested. To process the preceding piece, the
number to reserve increases by at most the length of the shortened
piece, one per payment. The same observation costs at most one
across a single cut edge. These requests are always for distinct
members of the original stock. Along the backwards calculation it
suffices to track their original progress as a lower bound. This
proves the estimate by at most n+1 affine updates, starting with
s = 0, bounding the accumulated length by the same recurrence.
For U empty we will not use this short-interval assertion.

### Energy in a gap

Take an irreducible path for the given protected edges. Write E
for the total number of credits, waiting and ready together. We
bound the decrease Eᵢ−Eⱼ between arbitrary ordered cuts i and j
in a gap where all signals are in U. The ambient path can contain
other letters elsewhere. Let u = |U|.

For u = 0, ready credits are the only ones spendable here. On
a same-control interval of nonpositive total gain, saved ready
credits replace any missing new waiting credits as well as any
missing ready credits. All old waiting credits are unchanged.
Such an interval could be deleted. Therefore successive occurrences
of a control in the gap strictly increase the total. From a cut
of energy e to the first occurrence of each successive record
low one needs a new control, since a step decreases total by at
most one. In particular the decrease is at most C₀ = q.

For u > 0, if the interval contains at least n complete U intervals,
apply the short-interval assertion with h = 0 to the prefix through
the first n, retaining their completeness. Connect to j from there
by a simple control path from the remaining edges of length at
most q. An old credit whose whole word is over U is ready after
these n intervals if still present. An old credit containing an
outside letter cannot have been spent, and its remaining word then
starts at its first outside letter. This is exactly its status at
j in the original path. If Eᵢ > Eⱼ + L + q, the old credits of
the first kind alone suffice for the final connector after the
shortened prefix. The old credits of the second kind are matched
separately at j, and the remaining ready credits replace every
other credit there. The original length was at least the energy
drop, so this saves an edge, a contradiction.

With fewer than n complete intervals, split at their cut edges.
Each intervening gap omits a letter, and every cut edge costs at
most one credit. Thus we can take

    Cᵤ = L + q + (n+1)(Cᵤ₋₁+1).

Use n ≥ 1 throughout, increasing a zero input bound if necessary.

### Visits in a band

We next bound the length of a gap in which the total stays in any
interval of integer width w. Use the **full** future signature on
the ambient path, including signals after this gap. For u = 0 we
can take V₀(w) = q(w+1) by the strict increase at each control.

For u positive set

    Z = (n+1)(Vᵤ₋₁(w)+1) + 1
    Y = w+Z
    P = Pᵣ(n)
    Vᵤ(w) = Z + q(w+1)(r+2)^(P+1)(Y+1)^(P+2).

Any subinterval with at most n complete U intervals has length
at most Z, by splitting at the cut edges as before. At a cut
after at least n such intervals from the beginning of the gap,
call a credit inert if its first waiting letter lies outside U.
It cannot be consumed or advance during the rest of the gap.
All other credits with nonempty waiting words are called pending.

There are at most Y pending credits at this cut. Indeed take the
suffix from the start of the nth most recent complete interval
through the cut, using the greedy partition of the gap. This
suffix has length at most Z. Every credit already present at its
start has become ready, inert or consumed. The total number of
new credits is at most w+Z by the total energy change and the
number of payments.

Record the control, the total E, the full future signature and
the histogram of the pending credits by readiness rank. There are
at most Vᵤ(w)−Z such records. If one repeats, delete the interval.
Earlier pending credits can serve as the later pending credits
by the signature argument. The earlier inert credits are still
present unchanged at the later cut. There are at least as many
ready credits at the earlier cut as at the later one, since the
number pending and the total agree, and the inert count cannot
fall. The excess ready credits replace all additional inert credits
at the later cut. This respects the full suffix, even if the
missing credits would have resumed progress there. The deletion
contradicts irreducibility, proving the band bound.

### Summing the visits

For a path with signal subset U of size u > 0, use the first cut
with

    E ≥ T = (L+q+2)(h+1)

where, for this threshold test, count only credits whose remaining
waiting word is entirely over U. A waiting word containing an
outside letter can be discarded from the outset for a path using
only U, since there is no final demand. Thus on the whole path
under consideration this is the actual total used in the preceding
arguments. Such discarding does not change feasibility or
irreducibility. Inside its shorter gaps the inert credits must
still be accounted for as above.

After this cut either the short-interval bound applies to the
whole suffix, or retain the first n complete intervals as there,
shortening their prefix with at most h marks. All remaining old
credits are then ready. The remaining protected edges and simple
control connectors between them use at most h+q(h+1) credits.
Thus the suffix length is at most T. For U empty use L = 1 and
go directly to the simple connectors.

Before this threshold, consider the portion ending immediately
before the crossing edge, or the entire path if there is no
crossing. If the initial total meets the threshold the preceding
portion is empty. Partition the portion into at most h+1 gaps
at its protected edges. If one gap starts with energy e and ends
with f, all energies in it lie between e−Cᵤ and f+Cᵤ. Between the
first and last occurrences of any one energy, the width is at
most 2Cᵤ, by applying the same drop bound in both directions in
time from the endpoints toward the queried cut. Thus each energy
occurs at most Vᵤ(2Cᵤ)+1 times in that gap. The number of distinct
energies summed over gaps is at most

    T + h + (2Cᵤ+1)(h+1),

since the differences f−e telescope except for protected edges,
each losing at most one. Counting the protected edges, crossing
edge and suffix as well, we may take

    Kᵤ = 10 (L+q+Cᵤ+4) (Vᵤ(2Cᵤ)+2).

This completes the induction. The smaller-alphabet path estimates
are used only for free terminal stock. The smaller-alphabet band
and drop arguments concern gaps of an irreducible ambient path,
even when its terminal portion uses other signals. Each displayed
update uses polynomially bounded powers and arithmetic, repeated
only a bounded number of nested times for fixed r. It follows
that the bit length of Kᵣ is polynomial as claimed.

## Use on a layer path

Take one compulsory letter A and r optional letters in a constant
set. Form a labelled graph on the slot types. Add t → u labelled b
whenever a b operation on t can emit u. Include the possibility of
a last operation on a branch with no emitted slot. Suppose

1. the type graph is acyclic, and
2. along no possible chain of operations do the labels contain
   A, some optional letter, A in this order as a subsequence.

The projections of the [path proof](paths.md) respect these two
conditions. For this argument allow an operation to move once
to another surviving edge of its own label. The whole continuation
is reused, charged once. The destination control of a continuation
is determined by the newest type and the slot type, so this
retiming at a fixed set preserves typing and the cost bound.
An additive supply must stay on its original edge.

Trace m terminal tokens. Protect every operation contributing to
them, and their additive birth edges. The number of protected
edges is at most (n+1)m because each individual ancestry has at
most n operations, where n is the number of types. Keep these
operations at their original positions. Every compulsory edge
with a protected operation is already paid.

For each remaining compulsory edge choose a paying operation in
the original execution. Trace the chosen operations through their
ancestors until reaching an initial token, an additive birth or
an unused output of a protected operation. This gives disjoint
service trees outside the protected forest. Retain only the ancestry
of those payments. On any branch, all optional operations precede
all compulsory ones by condition 2. Cut each tree at its first
A vertices. The subtrees rooted there contain only A operations.
To each such subtree associate as many credits as its number of
operations. Give every credit the same waiting word of optional
operations from the service root to that subtree. The word length
is at most n. Make the credits available at the initial cut or
just after the edge producing the service root.

Optional edges give signals. An A edge without protected operations
requires one credit. Other edges are neutral. This scalar path is
feasible. Each chosen payment corresponds to its own operation,
and its waiting word has been seen since the birth of its service
root. By the estimate the path can be shortened to length at most

    Kᵣ ((n+1)m+1).

To realize the shortening, keep the parts of the optional trees
leading to credits that are actually spent. Schedule each such
operation on the first surviving occurrence of its label after
its parent or its birth. Shared prefixes get a single schedule,
and different children use distinct outputs. In an A subtree
receiving s payments, execute the first s operations of any ordering
in which parents precede children, one at each assigned time in
chronological order. The first input is ready in time by the
greedy signal test. Every later input is available from an earlier
operation. No operation is copied on the path. The protected part
still produces all terminals. This proves the affine estimate
under the two stated assumptions.

The restriction matters. For t → u on A, u → v on B and v → 0
on A, a t can pay twice on A B A. It cannot pay twice on A A B.
Giving two immediately ready credits to t is unsound. Giving it
one ready credit and one waiting for B would wrongly allow B A A.
The timing of the **first** payment matters for the delay. The
scalar argument above has no rule for that dependence.

### Finite checks

At the root run `python3 -B research/fixed-alphabet/check_waiting.py`
and compare with [waiting.txt](waiting.txt). The [checker](check_waiting.py)
compares greedy positions with independent forward advancement on
5,340 future signal words. It checks 1,155 equal-record substitutions,
including 567 where ready stock replaces extra inert credits. The last
check concerns the two-payment example. The calculations do not test
arbitrary path shortening, minimality or the size bound.

An independent Codex reader checked the signature, energy and
induction arguments, including the distinction between a gap of
a longer path and a path without a terminal stock requirement.
There has been no Lean check or external review of these estimates.
