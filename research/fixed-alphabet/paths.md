# Shortening by compulsory letters

The [three-letter argument](three.md) builds on this note and
extends its proposed upper bound to three inner binder types.

Research proof for [issue 2](https://github.com/mhenglein/TLCA-2-ticket-entailment/issues/2).
15 December 2026. This draft by Codex concerns **provability**. It
proposes a deterministic exponential-time algorithm at order at most
three with at most two distinct inner binder types. This includes
every type over two atoms and allows arbitrary extra atoms elsewhere.
It excludes hardness for that fragment. Larger constant alphabets
remain open in general. [Inner.lean](Inner.lean) checks the control
restriction. The estimates for the explicit demand table are paper
arguments.

## Path setting

Use the [layer decomposition and demands](../../paper/layers.tex)
of the pumping paper, §§2, 5 and 6. An upward path at a fixed allowed
set S has at most q controls and at most n stock coordinates. Here
n is the number of distinct subformulas and q can be taken as 2n².
Stocks have nonnegative integer entries. Each unit is a distinct slot.

An additive step contributes any fixed nonnegative vector. This
includes following a continuation upwards. Its base and other
continuations are fixed, with the appropriate base occurrence reserved.
A letter step a has a menu of operations t ↦ C, consuming one input
slot of type t and producing a fixed stock C. At this step use any
number of operations on distinct slots of the input and pass every
untouched slot. Outputs are available only after the step. For some
letters, called compulsory, every step of that letter must use at
least one operation. Other letters allow an empty batch.

We allow two kinds of operation choices when shortening.

1. Retain any subset of the operations on a surviving step, without
   duplicating any occurrence.
2. From a uniform menu for a, add any number of zero-output or
   one-output operations, always with a distinct input. For every
   operation t ↦ C in use, we require t ↦ 0 and t ↦ eᵤ for each
   u with Cᵤ positive to be available in this uniform menu.

The second permission is about lower bounds on output. We justify
its cost separately below. We never copy an additive step.

A shortening is a subsequence of the original edges forming a path
between the same controls, from the same initial stock, still covering
a prescribed final vector of norm m (sum of components). The case
of an empty path is allowed.

### Tracing

Choose m individual final slots. Trace them backwards along actual
producers. A passed slot requires its input. Each operation supplying
one or more traced outputs needs its single input, regardless of the
number supplied. If no operation was needed on a compulsory step,
choose one to cover that step and trace its source too. Additive
supplies require no further history. This marks at most m + L tokens
at any cut of an L-edge path. Tracing is **tight** here in the sense
that no other source is marked. All cuts refer to individual positions.

One can replay the marked part from just the marked inputs, retaining
the same additive constants. Unused output may pass. If two cuts
have the same control and marked multiplicities, the interval can
be deleted by matching marked endpoints by type. One can first
restrict numerically to the traced stock at each cut, then execute
on the actual stocks, passing any surplus. This works also when an
unmarked source of one original operation is no longer present.

### No compulsory letters

An affine length bound in m suffices. Use

    L₀(m) = 8(q+1)(n+1)(m+1).

The trace is a forest with roots in initial slots or additive supplies
and m terminal leaves. At most m additive steps give roots, and fewer
than m productive operations have at least two traced children when
m is positive. Suppress unary vertices. There are at most 2m unary
chains, allowing one initial chain per component. On each chain
erase loops in the sequence of types. Its token may simply wait
through a deleted piece, since empty batches are allowed. At most
n operations remain per chain. Protect all surviving operations and
marked additive supplies. Between protected steps erase control loops,
using empty batches and passing unneeded supplies. There are at most
(2n+2)m protected steps and at most q connector edges per gap. This
also works with no marks.

### Eliminating one compulsory letter

For j positive define, with h = Lⱼ₋₁(m),

    B = m + 2h + 1
    Gⱼ(m) = (n+1) B
    Lⱼ(m) = q (Gⱼ(m)+1)ⁿ + h.

With j compulsory letters, there is a shortening of length at most
Lⱼ(m). The following additional fact is important. If there is no
permitted shortening deleting an edge, **every tight trace** on
the original path has norm at most Gⱼ(m) at every cut.

Call a stock type large at a cut if its count there is at least B.
A possible line of descent of one slot may wait or, on a letter step,
follow one of the uniform singleton operations. Find the first
compulsory step e, of letter a, for which a slot of some large type
at an earlier cut can reach an a-source at the input of e. This
includes the cut immediately before e and the empty line. An
a-source is a type with a uniform zero-output operation on a. The
test allows any singleton line, without requiring that other slots
could simultaneously cover the intervening steps.

First suppose such an e exists. Starting with the actual stock just
before e, relax a throughout the suffix **including e**. Induction
shortens this suffix to length at most h. Trace the shortened suffix.
At most m+h slots are needed at its start. Those slots occur among
the actual inputs to e. Trace these requests through the original
prefix, including one operation for each otherwise unpaid compulsory
step. At a cut of that prefix, a large type can supply only requests
at the end of the prefix. Any descendant paying a compulsory step
of the prefix would contradict the choice of e. More precisely,
no operation on a descendant of that large type could occur on any
compulsory step there, by the uniform menu assumption. Therefore
at most m+h slots of that type are needed at the cut.

At the cut witnessing e, reserve h additional slots of the witnessing
large type. There are enough distinct slots. Keep the original prefix
up to that cut. Replay its remaining part using only the traced
operations, sending the h reserves in parallel down the singleton
line. No reserve is a traced source and the line uses one fresh input
per copy at each move. These h slots can wait at the input of e.
Along the shortened suffix, pay for any empty surviving a-step with
one such slot, using the uniform zero-output operation. All other
choices are those of the shortened suffix trace. Thus the prefix
and a shortened suffix work together, even if e itself disappeared.

Consequently if no shortening deletes an edge, the suffix beginning
at e already has length at most h. Trace the **original** path in
this case. The suffix requires at most m+h inputs. At any earlier
cut the small types together contribute at most nB traced slots.
All large types together contribute at most m+h by the same descent
argument. If e does not exist, apply that argument to the entire path
with just m terminal requests. This proves the bound Gⱼ(m) in both
cases.

Finally choose a shortest permitted subsequence with the target
property, possibly the original path. Shortening is transitive.
All retained operations still have their uniform projections, and
the new ones are themselves uniform. Apply the preceding bound to
this shortest path. Repeated pairs of control and traced vector
would allow deletion, so its length is at most q(Gⱼ(m)+1)ⁿ.
The slack h in Lⱼ is harmless. This closes the induction.

For fixed j, log(Lⱼ(m)+2) is at most a polynomial in n and
log(m+2) when q ≤ 2n². Indeed each step multiplies the preceding
logarithmic bound by O(n+1) and adds O((n+1) log(n+2)).
In particular **G₁(m) is affine** with polynomial coefficients.

## From paths to provability

### Controls at order three

For an input written H₁ → ... → Hₛ → r with atomic r, let I be
the set of domains of the arguments of the Hᵢ. In detail, decompose
each Hᵢ along its right spine, then decompose each of its domains
along its own right spine and collect the resulting domains. These
are precisely the leaves reached by taking three domain edges from
the input root, with any number of intervening codomain edges.
All are atomic by the order bound. Count distinct types, even if
one also occurs elsewhere. We call I the inner alphabet.

Keep all normal controls with goal order at most three. Restrict
neutral results, newest types and holes to order at most two, and
all types to subformulas of the input. At an application the right
normal goal has order at most one. In both application rules require
the function type to be an arrow suffix of an Hᵢ, allowing the full
Hᵢ itself. In particular every binder in the right goal belongs to I.
The base of an abstraction of
c → b has newest c. A continuation retains the current newest type
and has a neutral goal.

These restrictions are complete for the closed query. In the
underlying normal proof all outer binders have order at most two.
A neutral head is one of the available variables. Its spine results
have order at most two and every argument has order at most one.
Any binder introduced in an argument is atomic. In particular a
function in an application must have an outer head, so the restriction
on function types is complete. The decomposition
only exposes neutral fillers and subproofs of this same proof. For
soundness the restricted grammar uses the original rules.

Down a path the initial series of normal-to-normal abstraction bases
can be as long as the outer spine. Once it ends, every normal goal on
that path has order at most one, since reentry from neutral mode
is through an argument. Until the next base step the newest type
can still be non-atomic. That next base step, if any, gives a newest type in I, and
all subsequent newest types remain in I. This also holds starting
at an arbitrary permitted control, since every argument of a
permitted application has all its binders in I. There are at most n+1 base steps before this final
region. Other edges do not increase traced norm on descent. This
statement concerns paths, so arbitrarily many intervening visits
through continuations cause no problem.

### Making singleton operations available

Saturate the one-step demand rules of the pumping paper through a
norm cap U specified below. Include weakening of the requested
vector and enlargement of the allowed set at the same control and
vector. These are sound, as is every one-step insertion. A nominal
slot in a lambda step represents either an unchanged unit or the
output of one actual continuation. Take at most m+1 nominal slots
for a request of norm m, with at least one selected. Require guards
for *every* extra type in the base allowed set, even when there is
no nominal slot of that type. The published local table accumulates
slot counts, credits and a selected bit, without enumerating ordered
lists of length U.

Call the resulting facts F. Consider finite annotated layer trees.
In addition to regular nodes, allow a leaf of cost zero at any fact
of F with norm at most one. Its output is exactly the requested
vector. Every regular node costs one plus its children. Each node is
annotated by a permitted set containing its output support. A child
inherits this set except at a base, where any superset is allowed.
For each extra type require a guard tree of output supported in the
parent set, charging its cost as well. A guard is at the corresponding
neutral continuation control. It need not occupy a slot.

An annotated witness is sound for its covered demands. Substitute real
trees for fact leaves, treating their additional outputs as surplus.
At a base, match the original slots to distinct positions, pass surplus
in the parent set and use copies of guards for all others. Conversely
any actual witness admits an annotation by taking the union with
the actual base support at each enlargement. All added types used
a continuation, which supplies a smaller guard tree. This recursion
is finite by induction on the original tree size.

Suppose some realizable row of norm zero or one is missing from F.
Among **all** such rows and their annotated witnesses choose one of
minimum counted cost. It has positive cost. Every zero or singleton
consequence of a proper subtree at its annotated set belongs to F
by minimality. In particular all its guards can be made zero-cost
leaves. Each actual operation on a base edge has all its uniform
projections in F, obtained from its continuation. Hence extra copies
for zero or one output in the path argument are free.

We may label the tree again starting at the query, at no increase in
cost. For a parent with newest type a and allowed set S, use the
following maximal base set at every abstraction,

    Φₐ(S) = S ∪ {t | ((a, neutral, t), S, 0) belongs to F}.

This contains the old base set. Indeed the original guards are
certified, and all their facts persist under enlargement. The same
reasoning inductively enlarges each descendant annotation, retaining
the old slot choices. Newly needed guards are certified leaves.
The restrictions on hole types are understood in Φ. In particular
it depends only on a and S, independently of the abstraction's goal.

Assign credits from the missing query downwards as below. On any
visited constant-set segment a permitted shortening deleting an edge
and covering the **traced demand at the top of the segment** would
now contradict the minimum cost. A retained edge keeps
its off-path witnesses, except for any discarded selections on a base
edge. The added operations of norm zero or one are certified leaves.
Uncredited slots at the top may disappear. Replay toward the root
using the recorded contributing slots plus one selected slot when
needed for nonemptiness. At any changed base match these requests to
distinct supplied slots. Discard unused continuations. Extra slots can
pass or, at a strict change, use the certified guards for that edge.
If a continuation is the changed child, its parent keeps its base and
that selected occurrence. Additive steps retain their other supplies. Thus the new annotated witness saves at least one
regular node. This is why shortening by copies of arbitrary positive
cost would be insufficient.

### At most two inner types

Pass credits down the minimum tree by tight tracing. At a base take
all slots contributing to the output request and a selected slot
if otherwise none was used. Pass the corresponding source counts
to the base and actual credits to each recorded continuation.
Ignore unneeded continuations when deriving the row. Guards require
only zero. On each path within one set this is exactly a tight trace
from its top demand, since at an additive edge the contributions of
the other children form the fixed supply.

In the final region with newest types in I, each strict growth of S
adds at least one of at most n types. On any constant-set segment
preceding another strict growth, **at most one distinct atom can
label a base step** when I has size at most two. In fact
every base letter a inside the segment satisfies Φₐ(S) = S.
If all members of I were present, no later base could be the first
to grow S. This argument counts letters on base edges, even when
the interior of a path also visits other newest types. With no
compulsory steps the traced norm does not increase.

Use the uniform bounds with q = 2n². After the initial region the
norm is at most n+2. Start with M = n+2 and repeat

    M ← G₁(M) + 1

n times, accounting for strict increases and the one extra slot at
a crossing. This gives a bound on every arrival at the final
constant-set segment. There use G₂(M), since at most two compulsory
letters remain. The bounds are monotone, and using the two-letter
estimate for a smaller alphabet is harmless. Take U = G₂(M) + 2.
All traced demands and guard requests fit this cap. The logarithm
of U is polynomial in n since the iterated update is affine with
polynomial coefficients and the final update is applied only once.

Induction back up the annotated tree now derives the missing row in
F. Fact leaves use weakening, ordinary nodes use the one-step rules,
and the guards are in F. This contradiction establishes completeness
for all realizable rows of norm at most one. In particular the closed
arrow query has norm zero and empty allowed set. A closed atomic
query fails directly. The table uses polynomial time in
q, 2ⁿ and (U+2) raised to O(n+1), by the local multiplicity table
in §6 of the pumping paper. Parsing the explicit tree, computing I
and testing order cost polynomial time. Thus the proposed bound is
in EXPTIME for both the at-most-three and exact-three conventions.

The proof gives exact answers to lower-bound demands in the restricted
grammar through any norm M₀ ≥ 1 with a polynomial number of bits. Minimize over all missing queries
through M₀, still admitting only zero or singleton fact leaves. Use
M₀+n+1 in place of n+2 at initialization. The output cap still has
polynomially many bits.

### Scope and next test

For more inner types, the counting argument permits many strict increases
separated by segments with two or more different base letters. We have
no example forcing that behavior in minimum witnesses. Iterating G₂ loses the polynomial bound on the logarithm.
An affine estimate on required norms for each fixed number of
letters would suffice. An alternative would be to limit the number
of times the larger bound is used. A bound on one segment alone does
not settle this.

The minimal-cost argument concerns the existence of a finite witness.
It does not by itself provide an upper bound for infinitude or
finiteness. In particular the costs assigned to certified leaves are
accounting devices, not the actual costs of normal proofs.


### Internal review

Two independent Codex readers checked the activation cut,
uniform projections, maximal enlargement and the use of the binary
alphabet. This version specifies how to replay all the ancestors of
a shortening when uncredited slots disappear. The extension to query
norm M₀ is an additional observation. External review is outstanding.

The refinement to the inner alphabet uses the function restriction
in the controls section. An independent internal reader
checked this refinement separately against the normal calculus and
the layer decomposition. A further reader reviewed the Lean interface,
including the need to compare controls without requiring equal stocks.

### Scope of the Lean check

[Inner.lean](Inner.lean) imports the existing project. In namespace
Ticket.Inner, letters r takes the binders of binders of binders.
Its list order and any repetitions are immaterial to membership.
Theorem atomic gives their order zero for inputs of order at most
three. Theorem closed identifies the exact normal proof costs
with one plus the output costs for the **restricted** grammar.
The parameter functions r is the concatenation of outer binder
spines. Only arrow membership in this parameter is tested by the
application rules.

The rank of a control is zero if the newest type is in I and all
possible direct binders are in I. When only the latter holds, the
rank is one. Otherwise the rank is one plus the length of the goal's
binder list. A neutral control has no possible direct binders.
Theorems bound, zero, edge and path show that rank never increases
on descent and drops on every base with positive parent rank.
Theorem cycle allows the return path to have different stocks at
both endpoints. These statements use the actual Pump.Point and
Pump.Edge. They do not address the numerical compression or the
saturation algorithm.

With the pinned Lean on PATH run
`python3 -B research/fixed-alphabet/check_inner.py` from the root.
This first runs `python3 scripts/verify.py`. The extra check tests
the eight signatures and axiom lists, replays the new module and
checks a combined single file importing only Std, including fresh
kernel replay. The project proof inventory is unchanged.
