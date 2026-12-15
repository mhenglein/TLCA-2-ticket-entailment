# One compulsory letter and several optional letters on acyclic stocks

Codex research draft for [issue 2](https://github.com/mhenglein/TLCA-2-ticket-entailment/issues/2),
15 December 2026. For internal review. This is a paper argument.
It uses the model and two constructions of the [two-letter argument](acyclic.md).
It allows returns to a compulsory letter after optional operations.
The application to a four-letter test is given separately.

## Claim

Use [version 2 of the path model](acyclic.md#model-and-permissions)
with one compulsory letter A and any fixed number r of optional
letters. For n stock types and q controls, assume the operation
graph on the stock types is acyclic. Retain all p designated edges
and cover a terminal demand of norm m. A replacement of length

    Kᵣ (m+p+1)

suffices. The bit length of Kᵣ is polynomial in n and q at fixed r.
Here q itself must be polynomial for our application. In particular
the projection allowance for each inserted additive edge and each
repeated operation is q+1. A repeated operation is still on an
edge of its own letter. The same conclusion with version 1 holds
when **every** simple control cycle has nonpositive value as defined
below. In version 2 we include control graphs without that restriction.

Use a path of minimum length under the given permissions. We use
the [local comparison](acyclic.md#local-comparisons-and-demands) with
the original catalogue of projected copies. Projections may be
further restricted. Only the original occurrences assigned inside
the piece being compared can be reused at full size there. All
estimates also hold if the path is already shortest for these local
replacements. We argue by induction on r in version 2. In a call
on a smaller alphabet we restrict the catalogue to control edges
and operations using that alphabet. The additive edges are still
available. No induction on r is needed for version 1.

## The service forest

Protect the terminal work and the designated edges, including a
payer at each designated A, as in [the two-letter proof](acyclic.md#fixing-the-terminal-work).
There are at most

    h = (n+1)(m+p)+p

marked edges. Each marked A is paid. For the other A edges we
choose one paying operation per edge and keep the resulting
service forest outside the protected work. Its inputs come from
the initial stock, additive supplies or unused outputs of the
protected work. A service leaf is an A operation. Branches have
length at most n. The following refinement avoids any large
terminal remainder of unspent credits.

Choose the forest and its schedule with the fewest service vertices
on this fixed path for the fixed protected work. This minimum is
over feasible schedules with the local permissions, including
retiming. Every leaf pays an unmarked A. Otherwise it can be
deleted without affecting any other use. On every optional edge
execute every available vertex having that label. Advancing these
vertices does not delay any future payment. At A give internal
vertices priority over leaves, as in
[the scheduling argument](acyclic.md#priority-and-final-credits).
If a leaf is to pay while an internal A vertex is available,
the latter has to be a designated payer at some later A edge.
Indeed otherwise we could move the internal vertex here if necessary
and delete the leaf, contradicting minimality. Exchange the two
payers, the leaf moving to the later edge. This preserves the
vertex minimum. Processing edges in order gives the priority
property without leaving any unspent service leaf.

At a cut the live inputs are those present and awaiting their next
service operation, excluding the protected work. Let D be the total
number of leaves of the remaining service trees at all live inputs.
It ends at zero. An internal service operation preserves D. A birth
adds its tree's leaves. Spending a leaf decreases D by one. On a
decrease there is no internal A operation available before or
immediately after the edge. In particular there is no simultaneous
internal service A and there is no birth there. A live input to
a leaf is a ready single. A tree with s leaves has at most ns
vertices. All these quantities refer to the chosen execution only.

### No service birth

A gap has no marked edges. There is a uniform bound N on the
length of any gap without a service birth. We spell out the
extension of [the window argument](acyclic.md#counting-the-windows)
to more letters. Let N₀ = q. For j = 1,...,r+1 put

    Jⱼ = 2n + (n+1)q (n²(Nⱼ₋₁+1)+2),
    Nⱼ = (Nⱼ₋₁+1)(Jⱼ+1),      N = Nᵣ₊₁.

Induct on the number j of letters occurring in the gap, counting
A too. With none, erase control loops. With j positive, partition
greedily into portions containing all j letters, plus an incomplete
tail. Each portion has length at most Nⱼ₋₁+1 because the part before
its last edge omits a letter. If there are at least Jⱼ portions,
take cuts after portions numbered n+(n+1)t for

    0 ≤ t < q (n²(Nⱼ₋₁+1)+2).

Fix the chosen payer of every A on a surviving edge as an anchor.
For a control occurring at least n²(Nⱼ₋₁+1)+2 times, take its last
candidate cut as the right cut. The n subsequent complete portions
contain at most n(Nⱼ₋₁+1) anchors with at most n²(Nⱼ₋₁+1) ancestors
in all. Thus at some earlier candidate for the same control, the n
complete portions immediately preceding and including that cut
contain none of those ancestors. Delete between these cuts.

Every original service operation in the gap can still be executed.
Keep the anchors and use the ends of the gap as virtual times.
Between successive fixed times along a line the intervening letters
embed in order. For a crossing constraint there are n retained
complete portions on one side unless its anchors lie in the two
specified windows, the excluded ancestral pair. The same assertion
holds with an endpoint virtual. Unfixed vertices can be scheduled
greedily after their parents, so shared prefixes receive a single
schedule. This is the [timing test](acyclic.md#what-must-fit-after-a-deletion).
No deleted birth has to be reconstructed. This contradicts minimality
and proves the estimate.

## No profitable cycle

Use the value v(t) of a slot from [the cycle test](acyclic.md#the-control-cycle-test),
maximizing the number of eventual A operations over all trees on
the current alphabet, ignoring their timing. Count all templates
as reusable in this maximization. Give a control edge its additive
value minus one if it is A, with zero additive value on all letter
edges. Assume no simple cycle has positive total value.

Let F at a cut be the number of remaining **A vertices**, internal
or leaves, on the live service inputs. Between equal controls in a
gap, F cannot increase. Every service birth there comes from an
addition, its contribution to F bounded by the value of that
supply. Each A executes at least one service A operation. The
intervening closed walk has nonpositive value by cycle decomposition.
This conclusion holds on a gap omitting some optional letters even
if their operations resume after it.

### Comparing cuts in a gap

Fix a set U of optional letters containing all the optional
letters used in this gap. Classify live service inputs as follows.

- Ready singles need only one A each.
- Frozen inputs have their next operation on an optional letter
  outside U. They cannot advance in this gap.
- Active inputs are all remaining inputs.

Record the control, the vector of numbers of active inputs by
type, and the total number of A vertices remaining on the active
inputs. **No two cuts of the gap have the same record.** If they
did, match the active inputs by type and assign the later plans
to the earlier inputs. Keep the frozen inputs already present at
the earlier cut. They are unchanged. Since F cannot increase, the
earlier number of ready singles covers both the later number and
every future A operation on every newly frozen input. In detail,
subtract the identical active contribution and the unchanged old
frozen contribution from the two F values. Each remaining A can
be paid individually by a ready single with its zero projection.
Drop the plans on the newly frozen inputs, including all their
optional moves. No protected work depends on them. This would
delete the intervening walk with all remaining required payments
still possible.

With at most b remaining leaves on active inputs, the number of
records is bounded by

    R(b) = q(b+1)ⁿ(nb+1).

The estimate is independent of the numbers of frozen inputs and
ready singles, and no list of trees needs to be enumerated.

### Maturation in a smaller alphabet

A complete portion now means that every optional letter of U
occurs and that at least one decrease of D occurs. After 2n such
consecutive portions, every old line has ended or has a ready
single or frozen input on it. Indeed if its next operation is
optional in U it advances in the next portion by greediness.
If its next operation is internal A it must advance by the next
decrease by priority. Frozen inputs and ready singles remain
such until the gap ends or the single is spent. Thus even n
portions suffice. We use the larger bound below for slack.

### Downward variation and visits

For u = |U| we prove the following two estimates on gaps in an
ambient execution. The eventual A counts always use the full
ambient continuation, including after the gap.

1. The decrease Dᵢ−Dⱼ between any ordered cuts in a gap is at
   most Cᵤ.
2. If D stays in an integer band of width w, the length is at
   most Vᵤ(w).

When u = 0, just after a decrease there are no active inputs.
The record then contains only a choice among q controls. So
there are at most q decreases. In a band the total birth credit
is at most w+q, hence at most that many birth edges. We may use

    C₀ = q,   V₀(w) = (w+q+1)(N+1).

For u positive, a piece with no complete portion either has no
decrease or omits a letter of U. Its drop is at most Cᵤ₋₁. In
a band its length is at most

    B(w) = (w+1)(N+1) + Vᵤ₋₁(w).

Indeed with no decrease its birth credit is at most w. Partition
greedily into complete portions and an incomplete tail. Any
piece with at most 2n such portions has drop at most M and
length in a band at most L(w), where

    M = (2n+1)(Cᵤ₋₁+1),   L(w) = (2n+1)(B(w)+1).

This follows by splitting off the final edge of each portion.
The same bounds apply to the last 2n complete portions of a
prefix together with its incomplete tail, restarting at the
beginning of those retained portions.

Start at an arbitrary cut i in the gap. Consider the first cut
at each new record low of D thereafter. Since D falls by at most
one per step, these cuts visit every unit level of a drop. At
a drop greater than M there are at least 2n complete portions.
The last 2n with their tail have width at most M. In fact every
earlier cut of this piece has D at least the ending minimum and
at most M above it, by the piece drop bound applied to its suffix.
A suffix has no more disjoint complete portions than the whole
piece, since the greedy partition maximizes their number.
Consequently its length is at most L(M). Its total birth credit
is at most L(M) too, as the final D is a minimum. Maturation
bounds the remaining leaves on active inputs by that birth credit.
No two of these record lows can have the same record. Thus take

    Cᵤ = M + R(L(M)) + 1.

For an arbitrary gap in a band of width w, the prefix through
the first 2n complete portions, or all if fewer, has length at
most L(w). At each subsequent cut the last 2n portions and their
tail have length at most L(w). Their total birth credit is at
most w+L(w), again bounding the active leaves. Hence take

    Vᵤ(w) = L(w) + R(w+L(w)) + 1.

This proves both estimates by induction.

### Summing around marked edges

A gap in which D starts at e and ends at f sees levels only
between e−Cᵣ and f+Cᵣ. From the first to the last occurrence
of any one level the band has width at most 2Cᵣ. Thus there
are at most Vᵣ(2Cᵣ)+1 visits per level in that gap. The numbers
f−e sum over gaps to at most h since D ends at zero, starts
nonnegative and decreases by at most one at a marked edge. So

    (h + (2Cᵣ+1)(h+1)) (Vᵣ(2Cᵣ)+1) + h

bounds the length. This is the version 1 conclusion and the
nonprofitable case of version 2.

## A profitable control component

In version 2 consider an interval inside a strongly connected
component with both endpoints there. Work with just the optional
letters occurring on edges in the component, and only templates for
these letters and A. If no edge there has label A, simple connectors
between the marked edges suffice, by passing the protected inputs.
Otherwise compute v using this alphabet. The previous argument
handles the case without a profitable simple cycle.

Suppose there is such a cycle with c occurrences of A based at u.
It may use optional letters. Its additions support at least c+1
eventual A vertices. Use the construction of
[the closed walk](acyclic.md#a-closed-walk-yielding-ready-inputs)
with a detour from u through **all** letters of the component
back to u, of length at most d = (r+2)(q+1). Repeat the simple
cycle d+2 times before this detour, obtaining a walk W of length
at most

    L = (d+2)q+d.

If W has a occurrences of A, then a+1 ≤ (d+2)(c+1). Take c+1
A vertices per cycle copy with their ancestors, in parent-first
order, then keep the first a+1 A vertices overall with their
ancestors. All projections needed have norm at most c+1 ≤ q+1,
since the copies have separate additions and service trees.
Assign the first a of these A vertices bijectively to the A
positions of W, each optional vertex to any position of its
letter, and keep the last A input for later use. Vertex depth
j in the forests on repetition i is executed in repetition i+j.
The first operation below an addition has depth one. As in the
cited construction all outputs of a producer are available
strictly before use. Warm-up needs at most nL initially ready
inputs. After b ≥ n repetitions there are at least b−n fresh
ready inputs for individual payments. Late operations can be
omitted at the end.

Count live service inputs whose next vertex is A, including
internal vertices. At the first cut having at least

    T = q+nL+1

such inputs, connect to u, run W for n+q(h+1)+1 repetitions
and connect the remaining marked occurrences in original order,
finally reaching the required control. Simple connectors cost at
most q each. The protected work stays separate. Every other A
is paid by its scheduled vertex or by one of the available ready
inputs using a zero projection. All edges besides the marks can
be inserted copies. Thus the actual remaining length is at most

    P = q + (n+q(h+1)+1)L + h + q(h+1).

### Before the cutoff

Let f be the first such cut, or the end if none. If there are no
optional letters, every live input before f is counted in the
threshold. Otherwise greedily partition the prefix ending at f
into complete portions containing every optional letter plus the
incomplete tail. No decrease requirement is used now. Separate
a final part containing the last n+1 complete portions with the
tail, or the entire prefix if there are too few. This final part
splits into at most 2n+3 pieces, each omitting an optional letter
or consisting of one cut edge. In the case without optional
letters use an empty final part.

At every cut of the preceding part strictly before f there are
at most

    X = T (1+r+...+rⁿ)

live inputs, with X = T at r = 0. From each take a line to its
first A vertex. Its preceding optional word has length at most n.
By greedy scheduling, all inputs assigned the same word have
distinct A inputs waiting at the same cut, the end of its greedy
match from the current cut. For the empty word use the current
cut. Every nonempty match finishes strictly before f because of
the extra complete portion. Thus fewer than T inputs can belong
to each word. In a gap the same control and live vector cannot
repeat since the later plans could be assigned to the earlier
inputs by type. Allowing one endpoint beyond this count gives
the length bound

    (h+1) q(X+1)ⁿ + h + 1

for this preceding part.

The request at f has norm at most m+P by tracing the actual
suffix. Work backwards through the final part just separated.
For each piece missing an optional letter use induction on r
with constant Kᵣ₋₁, using a nondecreasing sequence of constants.
For a single cut edge the norm increases by at most one. If z
bounds the current request, add the piece length to z on each
update. This multiplies z+p+1 by at most Kᵣ₋₁+2. Hence when r is
positive we can add

    (Kᵣ₋₁+2)^(2n+3) (m+P+p+1)

to the length bound. With r = 0 this term is unnecessary. The
comparison for each piece only retains its original designations.
The auxiliary marks protect work in the other arguments and impose
no additional conditions in this induction.

### Combining components

For each r let K' be one plus the sum, evaluated at m = p = 1,
of the bounds for the nonprofitable case, the profitable case
including all three parts, and h+q(h+1) for the case without A.
Use the upper parameters n,q,r throughout, bounding X for the
geometric sum by T(r+1)^(n+1). These formulas are affine in m,p
with nonnegative coefficients before evaluation. Every component
interval therefore has length at most K'(m+p+1) for its own m
and using the global p. The projection allowance q+1 does not
shrink in the smaller components.

A path visits at most q components. Split also at each intervening
edge, and propagate requests backwards by adding each piece length
to the norm bound. As in the two-letter proof take

    Kᵣ = (K'+2)^(2q) + Kᵣ₋₁,

with K₋₁ = 1. There are only a fixed number of nested inductions
on optional letters and a polynomial number of bits in every
constant at fixed r. This proves the claimed estimate.

## Remaining restriction

Acyclicity bounds every service line, including between anchors.
It also bounds how much eventual A work can reside in an active
tree with a bounded number of leaves. A repeated type can invalidate
both bounds. The presence of a compulsory letter among the labels
of a type cycle needs separate analysis. The argument here does
not give an affine length bound with two compulsory letters.
