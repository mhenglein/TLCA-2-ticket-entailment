# Ordered pops and synchronized reading

Research argument for [issue 2](https://github.com/mhenglein/TLCA-2-ticket-entailment/issues/2),
15 December 2026. Codex paper argument and finite checks. Independent
review is pending. There is no new Lean proof.

Putting the continuation **before** a list of atomic arguments
gives an exact stack for a linear script on suitable words. It also
blocks an intended use of that script for nested loops. A separate
construction forces exponentially many readers to see the same
word. We give EXPTIME upper bounds for scripts without a cycle
through a fork, scripts with identical supports at each fork,
and the proposed synchronization with recursive forks before the
linear pair readers, including different readers at different leaves.
By deterministic time hierarchy these bounds exclude 2-EXPTIME
hardness under polynomial-time many-one reductions for the respective
problems. Identical fork supports are an extra condition, so that
bound alone would only apply to a compilation with a proof that
the condition can be imposed. The fixed-alphabet question remains
open, including arbitrary recursive sharing of parts of a stack.

## Script and directions

Take distinct atoms for the stack alphabet, a delimiter D and the
three letters used to [code states](coding.md#state-words-suffice).
For each transition bind one head variable. For a nonempty list
w = x₁ ... xₕ of stack letters use the following types.

| Instruction at q | Head |
| --- | --- |
| Push w | (x₁ → ... → xₕ → S(r)) → S(q) |
| Pop w | S(r) → x₁ → ... → xₕ → S(q) |
| Go | S(r) → S(q) |
| Fork | S(r) → S(s) → S(q) |
| Stop | D → S(q) |

All heads precede a single variable D. Close this list over S(start).
There are no other heads. We also write forks with several state
arguments in order. They can be expanded using private states for
the successive left-associated prefixes. The input has order at
most three, with equality for a push.

Use [exact normal supports](../../Ticket/Core.lean) in long form
and a common length of at least one bit for all control words.
The fresh state bits cannot be used in any stack or delimiter argument
since all those arguments are variables of their own types. By
induction through child calls, the bits fill precisely the trailing
slots of their own head in order. Indeed the children use only
their own fresh bits, so all the current binders must occur in the
equally many trailing slots, in nondecreasing order. This forces the
chosen head to have the required control. Erasure leaves all comparisons
on the other arguments unchanged. Conversely the bits can always
be added locally as the newest positions.

All state calls use D since every leaf does. It is newer than every
head and older than every stack position. This ensures the comparisons
at push and go, even when the child uses only local stack positions.
Every listed head must occur at least once.

## An exact stack without forks

Give each symbol a distinct nonempty word of the same width h. Require adjacent
letters to differ even across the boundary of any two words. For
example, encode a fixed-width binary index by writing A followed
by B or C for each bit. The resulting script needs seven atoms
including the state and delimiter atoms. Push and pop whole words.
These two instructions may be arbitrarily interleaved.

On a pop, the h selected positions are strictly increasing by the
argument order. Every later read of a position already in scope at
that pop must be at most its first selected position. The continuation
is the first argument, and a position already in scope cannot be
abstracted by it. This remains true across later pushes.

Induct along a successful path. Assume earlier pops have taken their
entire then-top blocks. Of each previously popped block only its first
position could be used again. No such position can be the last
selection of the current pop, by the boundary condition. Thus the
last selection is fresh, ruling out a pop on empty.

Every fresh position above the first selection must occur in this
pop. It has never been used and cannot occur later. Thus the last
selection is the very top fresh position. The first selection cannot
be older than the top block, since that would require the h positions
of this block in addition to that selection. The block was born
contiguously, so all h selections are exactly its h positions.
At stop no fresh blocks may remain. Conversely any legal empty-to-empty
stack run covering the heads gives a proof by these selections.

This blocks the intended run of [L(1,t)](capacity.md#a-failed-reversal-with-nested-loops)
when t differs from its scratch symbol. After the first scratch read,
the two body outputs lie above the remaining scratch. A second scratch
pop cannot cross them. Even if the outputs are reserved for a final
checker, a newer position required in that continuation makes the
same comparison fail. Placing a fresh marker after each pushed block
and packing all markers only at the end would already block the first
pop from a nonempty stack.

A fork can separate the stack. Push AB and then AC. Fork, pop AB
on the left and AC on the right, and stop on both sides. The right
maximum is later and the support union is complete. Neither child
uses the whole stack. This is a closed proof with distinct controls
for these instructions.

## Several readers of one word

Fix k ≥ 1. Write each data letter a as a record a C^k with C fresh.
At exit give k reader states as successive arguments to one head.
Each reader uses pops of a,C pairs with the continuation first,
then stops. No other head consumes data or C.

In reverse call order, each reader uses strictly increasing positions
across all its pairs. The last letter of a pair differs from the first of
every pair. With m records, a reader can therefore take at most m
pairs. All km distinct C positions must occur. Hence every reader
uses m pairs and every data position. Its C for each data position
lies in the corresponding record, since the next data position, if
present, follows it. Conversely give reader j the jth C in each
record. The maxima at exit occur in the required order.

For a concrete application use only data letter A. Give a writer W
the two heads

    (A → C^k → S(W)) → S(W)
    S(1,0) → ... → S(k,0) → S(W).

Here and below a power denotes a list of domains. Reader i has
the following heads for phases j modulo i, with just one stop.

    S(i,(j+1) mod i) → A → C → S(i,j)
    D → S(i,0)

The number m of records is positive because the writer loop head
must occur. Each reader scans backwards, so m is divisible by every
i from 1 to k. Every positive common multiple works since all phases
are visited and all heads used. The minimum is

    N = lcm(1,...,k) ≥ 2^(k−1).

Indeed k times each binomial coefficient choose(k−1,t) divides N.
In the factorial quotient k!/(t!(k−1−t)!), each prime-power floor
difference is at most one since the denominator indices sum to k−1.
The prime valuation therefore fits in N. The largest coefficient
is at least 2^(k−1)/k, which gives the bound.

For the upper estimate write N(k) for this lcm. Then

    N(k) divides N(⌈k/2⌉) choose(k,⌊k/2⌋).

Any prime power between ⌈k/2⌉ exclusive and k inclusive adds one
to the binomial valuation by the factorial formula. The central
coefficient is at most 4^⌊k/2⌋, by summing the row and using the
two equal central terms when k is odd. Induction from k = 1 gives
N(k) ≤ 4^k. The printed type uses at most six atoms and
O(k² log(k+1)) bits with fixed short names.

A fresh private output U may be introduced just before A in every
record. Add a first exit argument that alone can consume U and cannot
use A or C. It must cover all m distinct U positions. The last U
precedes the last A, so the application order permits the test.
For example, with the [positive capacity call](capacity.md#construction)
G(o,U), disjoint auxiliary atoms and a common enumeration of states,
the resulting threshold is N ≤ B(o). In the positive case the
minimum record count is singly exponential in k. It is consistent with the
[bound for periodic contexts](capacity.md#a-restriction-on-a-proposed-dual).
The upper bounds below concern the stated script heads alone.

## Exponentially many synchronized readers

Take k ≥ 2 and N as above. A finite-state writer generates a nonempty
word of data letters. Use for each letter a the record

    a Y E^k (C X B^k)^m

where m is any positive integer, chosen separately per record.
Use distinct auxiliary letters Y,E,C,X,B disjoint from the data,
delimiter and state letters. The writer can introduce the header
and first pulse C X B^k on one push, then use a loop for extra
pulses. At exit, main readers precede k auxiliary readers in the
list of state arguments.

Main readers use only pairs a,C. Auxiliary reader i uses pairs X,B
which advance the phase modulo i and pairs Y,E allowed only at
phase zero, leaving it zero. It starts at phase zero and stops
only there. All consume pairs by ordered pops. No other heads
consume these positions.

Let T be the number of records and P the total number of pulses.
There are kP positions B and kT positions E. No auxiliary reader
can take more than P pairs X,B or T pairs Y,E, since its positions
are strictly ordered. Thus every reader takes all X and all Y,
and each second position comes from the same pulse or header as
its first. Each run of pulses must therefore have length a positive
multiple of N. The header test prevents a surplus in one record from
compensating for a shortfall in another.

Supply exactly N main readers. Each has at most T pairs. All P
positions C must be used. Hence

    NT ≤ P ≤ NT.

Every record has m = N. Every main reader sees the entire data word
in reverse, using exactly one C per record. Conversely, assign the
main readers the successive C positions of each record in left-to-right
leaf order. The auxiliary readers use successive B and E positions.
At the last record all the main maxima precede the auxiliary maxima.
These assignments verify the fork comparisons.

Only polynomially many heads are needed to specify N copies of a
given reader. Start with its control as level zero. Each higher
level has a single fork into two calls of the preceding level.
Use one exit argument at each set bit of N. All these fork heads
are visited. Compute N by successive gcds using O(k)-bit integers.
The auxiliary reader heads are all used since every record has
N ≥ i pulses. The extra-pulse loop is used as N ≥ 2. As always
the writer and main reader choices must cover their listed heads.
All powers of k in the types are printed explicitly. For a single
data letter and no private computations this construction uses
at most ten atoms.

### Limits on the roles of the copies

If the N main readers have the same control, the same word is
available to each and their choices are independent once the word
is fixed. With H listed heads one representative plus at most H
readers witnessing the head uses suffice to specify the choices.
The others may duplicate a representative using their allotted C
positions. With several prescribed reader types this applies
separately to each type. This counts different runs one has to
keep, while the physical number of copies is still N.

A linear reader may also push and pop private letters disjoint from
the record alphabet, using go transitions as well. A private position
introduced after the writer is newer than every record position.
It cannot occur in the continuation of an external pair pop if
already in scope there. Thus every private position born inside
a reader must be discharged by the next external pair pop, or by
the end if there is no such pop. Private computations between pair
pops are independent empty-to-empty computations, with their head
uses recorded. In particular a private word introduced on a fork
branch cannot remain readable after that reader's first external
pair pop.

Merely allowing an unbounded recursive fork in place of the N copies
breaks synchronization. With two records of N pulses, fork into 2N
copies, each reading just one pair a,C and stopping. Let the first N
copies read the first record and the other N the second. All C
positions are covered and the maxima can be ordered as before.
No main reader has read both records.

## A table for ordered scripts

Here are two EXPTIME cases. They allow arbitrary explicit stack
words and arbitrary interleaving of push and pop.

1. No directed cycle of the control graph traverses a fork edge.
   This is a restriction on actual scripts, and includes the fixed
   tree of N main readers with linear private computations above.
   It also permits private pushes along the branching paths and
   different instructions at different fork levels, provided the
   restriction on cycles holds.
2. At every fork require the two children to use exactly the same
   exterior stack positions. This is an additional semantic condition.
   In this case forks may be recursive.

Normalize words into chains of single-letter transitions. Use the
displayed order for push and the reverse order for pop, so the last
displayed letter is popped first. This gives the same nondecreasing
comparisons even for adjacent equal letters. Use private states on
each chain and count the original head once. These changes are for
the calculation after erasing the state bits.

At a state use words of exact exterior stack support, newest position
first. A push inserts its new first position, which must occur.
A pop of a requires first position a. The continuation uses either
the whole support word or the suffix after that first position.
This is because the argument must be the newest used position and
only it can be supplied outside the continuation.

A proof using a given support word embeds at any corresponding
sublist of a larger stack. Record the set of heads used by a bit mask.
The delimiter D is implicit. For an ordinary fork the two child words
are sublists covering the parent word, with overlap permitted. If
the parent word is nonempty its first position must occur in the right
child. In case 2 both child words must be the whole word.

Use the following entries.

- E(q,M) realizes empty support at q with exactly head mask M.
- F(q,a,M,v) gives a partial proof on a first position a with open
  calls of state multiplicities v. To complete it, give each open
  call a proof over a sublist of the older suffix. Their union must
  cover that suffix. In case 2 give each call the whole suffix.
  The completed proof uses the union of M and the masks of these
  calls. The entry works for every such completion.

Insert entries using earlier ones, taking unions of masks and including
the current head at each rule.

- Stop gives E. Go lifts E and F.
- Pop a to r gives F at a with just one open r. Alternatively lift
  an F entry of r at a to let the continuation share that position.
- Fork to r,s gives E from two E entries. For F at a, use F at a
  for s and either F at a for r or a single open r. Disallow the
  open-r option in case 2. Sum the vectors.
- Push x to r uses F of r at x. To give E for the parent, complete
  all those open calls by E entries. To give F at a, choose a nonempty
  submultiset of the open calls and use F at a for each chosen call.
  Add their vectors and keep the unchosen calls. In case 2 choose
  every open call.

Soundness follows by substitution. In particular the push uses x.
Each chosen call in the last rule uses a and the union of its own
residual sublists. Together with the unchosen calls these cover the
required suffix. In case 2 they all receive the same suffix.

For completeness, decompose any finite proof at its first position,
or obtain E if its support is empty. Induct on proof size with the
open calls witnessed by actual proper subproofs. For a push first
decompose the child at x, then decompose the pending subproofs using
a. If there is no a, all have empty support. For a fork the right
child must use the first position when there is one. In case 1 the
left child can be left pending if it omits that position.

In case 1 with t normalized states a path contains at most t fork
nodes. Every partial proof therefore has at most 2^t pending calls.
Cap their sum at this value. More generally the same table with
a cap b is complete for any positive input admitting a proof with
at most b leaves. Its soundness needs no such promise. Indeed the
open subproofs in the induction are disjoint in the proof tree.

In case 2 every residual call receives the same full suffix. The
vectors of F are nonempty by induction starting at pop. One can
reduce a state's positive multiplicity to any smaller positive number
without losing soundness. Fill additional places by repeating one
retained completion for that state, preserving both the support and
the union of masks. For completeness retain per state a representative
subproof and one subproof witnessing each head present in their union.
Thus clipping each coordinate at H+1 for H heads preserves a choice
of residual subproofs with the same total mask. The proof-size
induction works with these retained subproofs at every step. The
extra condition matters for completeness. With different sublists
one of the omitted calls might be the only one covering some position.

Both tables use vectors and masks of polynomial bit length. For a
push with many open calls use a local table processing one occurrence
at a time. Record the accumulated vector, union mask and a bit for
having advanced at least once. Vectors add monotonically so the cap
in case 1 can be enforced on partial sums. In case 2 coordinatewise
clipping commutes with addition. Iteration to closure costs deterministic
exponential time. Accept E at the start state with the full head mask.
The same time bound holds for any b of polynomial bit length in the
ordinary table.

## Recursive forks before the scan

For the records with pulses there is an EXPTIME bound with
unbounded recursive branching. We first give a shorter proof for
two special cases. We then handle the general case in this family.
In this section the writer is a finite directed graph whose labelled
edges generate one whole record each. A record uses a mandatory first
pulse and a repeatable loop for the rest. Keep the writer, fork and
scanner controls separate. The writer chooses a nonempty word and
ends with one main subtree followed by the k auxiliary readers.
The main subtree uses a finite grammar of go and binary fork rules,
with entries into linear main readers as its leaves. There is no
return to the grammar. The grammar introduces no private positions.
The main readers can have the private linear computations described
above. No other instructions are used.

For the shorter argument require either of the following.

1. All main leaves enter the same reader control.
2. Immediately after the last record, introduce one fresh marker.
   Every main and auxiliary reader must pop this position first.
   Allow different main reader controls at the leaves. No other
   rule uses this marker.

Under condition 1 any multiset of accepting runs can be sorted by
latest used position and distributed left to right among the leaves.
All main maxima precede the latest auxiliary positions. Under condition
2 every leaf uses the same newest position, so fork comparisons and
the final comparison with the auxiliary readers hold automatically.
In both cases the grammar may have cycles through forks. We bound
the number of leaves needed in some accepting proof.

### Normalizing the records and readers

The auxiliary argument still forces each repetition count to be a
positive multiple of N. Reduce it to N in every record. A main reader
uses at most one C in any given record, since another data letter
must separate successive C uses. Map uses of a deleted C to the last
retained C of that record. This preserves the reader's ordered pairs
even if a pair used a data letter and a C from different records.
Every retained position is still covered. Repeat the auxiliary
construction, which still uses all its heads. The writer uses its
extra-pulse loop since N ≥ 2, so the head mask is preserved.

It now suffices to consider the main positions, the data letter and
N positions C per record. A reader selects a sublist, which in
reverse order must describe a path of its pair pops. Model this by
a finite automaton reading oldest first. Begin at a stop, run the
reader graph backwards and end at the specified entry control.
Use two symbol steps per pair in the order a,C, and allow positions
to be skipped. Record head masks on transitions.

Private linear computations between external reads can be summarized
by empty-word transitions with masks. For every two controls use the
ordered table on the private edges with a designated artificial stop
at the second control. Read all possible masks at the first, dropping
the artificial stop from them. All private positions must be used in
the interval since they are newer than the next external read. The
delimiter used in the summary is supplied in the full proof by the
continuation using D. More precisely, that continuation may use old
record positions as well. They precede every position in the private
interval, so adding them to the support at the artificial stop does
not break any private pop comparison. Removing them from an actual
interval also preserves those comparisons. This proves the summary
in both directions. The automata have polynomially many states, even
if there are exponentially many different masks.

### Which reader multiplicities can grow?

Fix an accepting proof. Write s for the number of grammar controls,
H for the number of listed heads, and t for the number of main reader
entry types. In the main grammar tree put a type in U if it has a leaf
below some grammar node but outside the subtree of a proper descendant
with the same control as that node.

Such a leaf can be copied arbitrarily often. Repeat the context
between the two occurrences of the control, with the original subtree
still available. Each new side leaf has type in U. The resulting tree
can supply any finite number of extra leaves requested of types in U,
with other extra leaves allowed. The copies can run independently.
Here we use the order conditions above.

At most 2^s leaves have types outside U. To see this remove intervals
between equal grammar controls on a path by taking the lower subtree.
All discarded leaves have types in U by their original occurrences.
After all repetitions are removed a binary tree has at most 2^s
leaves. This observation counts the original leaves outside U, without
assuming that a deletion preserved acceptance.

### A bound on the number of records

Keep the runs of all leaves of types outside U, one representative
of each type in U and enough main runs to witness all reader heads
used, at most H further runs. There are at most

    K = 2^s + t + H

kept runs. The grammar tree is unchanged. Let b bound the number
of states of each main reader automaton and let q count writer
controls at record boundaries. At each boundary record the following.

- The writer control and the aggregate mask so far of the writer
  and kept runs.
- The histogram of the kept runs by entry type and current automaton
  state. Choose a point on each run between consecutive records,
  placing empty-word moves on either side of the cut.
- For each type in U, the states reachable on the prefix and the
  states from which the suffix can be accepted, ignoring masks.
  Include empty-word moves in both tests.

There are at most

    R = q 2^(H+2tb) (K+1)^(tb)

records of this information. If T > R, two boundaries after at
least one record agree. Delete the intervening records. The word
remains nonempty. Pair kept prefixes to kept suffixes by type and
state. Their used heads, together with the writer's, have the same
union as before. There is still an accepting run of every type in U.

Some surviving main positions might have been covered only by
omitted runs. Each such position is still readable by some run of
the corresponding type in U. For a position in the prefix keep the
old run up to the earlier cut. Its state admits the later suffix
by the equality of the two suffix tests. For a position in the suffix
keep the old run from the later cut and use the equality of prefix
tests. This argument concerns an individual position, so it does
not require one run to keep all the omitted uses. Supply a separate
copy for each missing position by repeating the grammar contexts.
Use the representative runs for every other leaf of a type in U
that still needs a run. The auxiliary readers work on the shortened
sequence of records. All original grammar heads remain used.
Consequently a shortest accepted record sequence has T ≤ R.

### Bounding the grammar tree

With such a word mark one main leaf for each main position it must
cover, and mark one witness of every required head in the grammar
or readers. A reader head can be witnessed by marking its leaf.
Also mark one leaf to ensure a nonempty selection. This needs at most

    J = (N+1) R + 2H + 1

marks. Keep their ancestor paths. Fewer than J unmarked forks on
these paths have two children leading to marks. Between the marks
and such forks contract repetitions of a control, leaving at most
s unmarked nodes per chain. Every unmarked side tree can be shortened
to height at most s in grammar nodes by the same contraction. Retain
the chosen runs on surviving leaves. The marked runs still cover all
main positions and supply the required reader heads. The marker or
the sorting argument again ensures the fork comparisons.

For example a cap of

    k + 16(s+1)(J+1) 2^(s+1)

on total leaves suffices, counting the auxiliary readers. Indeed
there are at most 2J marks and branching nodes together in the kept
skeleton, at most 4J+1 chains and at most two side trees at each
retained node. All remaining computations are linear. The displayed
cap has polynomial bit length. Use the ordinary ordered table with
this cap. Soundness holds on arbitrary inputs to that table and
completeness on this family follows from the bounded witness.
This proves the stated EXPTIME bound, including the example where
unboundedly many copies were proposed to enforce full scans.

## Different readers without a common marker

Keep the recursive grammar and pulse records, now with arbitrary
main reader controls at the leaves and no extra marker. The result
is still an EXPTIME bound. Here an upper bound on the maximum used
position at a fork can constrain which leaf is able to read which C.
We preserve those comparisons explicitly.

Reducing the pulse counts to N still works. Remap C positions within
each record by the same nondecreasing map as before. It preserves
comparisons of maxima. The main reader automata still apply. Keep
s,H,t,b,q as above, enlarging b for a constant number of phase flags.
Write grammar rules as a go, a binary fork, or a launch of a specified
reader type. Add a launch control if needed, with no extra mask bit
in this analysis. Take s ≥ 1.

### Events and their endpoints

Give a grammar subtree endpoint zero if its leaves use no main
positions. Otherwise its endpoint is the newest C it uses. Order
endpoints by age, with zero first. Every right child has exactly
its parent's endpoint, and every left child has endpoint at most
its parent's. Thus a grammar proof can equivalently be written as
a tree of the following events.

An event at control p follows a path through go rules and **right**
children to one reader launch. This reader uses the event's endpoint
e as its last selected position, or reads no pair when e = 0.
Each fork on the path contributes a pending left child. These
children become child events, each with endpoint at most e.
Conversely such events expand to a legal grammar tree. Only the
maximum at each fork matters. Different pending children need no
comparison with one another. An event can have many children.

For a type u, if a reader can finish at one positive endpoint, it
can finish at any later C. Move only the last C in chronological
order. The paired data letter is earlier and all other selected
positions precede it. Ignore head masks temporarily. Group the
positive endpoints into intervals by the set of reader types that
can finish there. These sets only grow. For a positive C before any
type is available the set can be empty. Include zero as its own
interval, testing readers that need no pair. There are at most
t+2 intervals in all.

Within an interval the following objects are constant.

- A control is feasible if a grammar tree from it can finish with
  endpoint **at most** the given endpoint. This depends only on the
  set above and the possible empty readers. In an existing witnessing
  tree move all positive reader endpoints to the given C, choosing a
  run of the same type there if necessary. All comparisons still hold.
- An event path to reader u is available if u can finish at the
  given endpoint and all pending controls are feasible. This is
  the exact condition, as the pending children are independent.
- Use a graph on grammar controls with an edge p to r whenever an
  available event path from p has a pending child r. Remember that
  the edge can be witnessed by that event with any other children
  filled feasibly. A path in this graph therefore builds a context
  for the last control, whose subtree may use any endpoint up to
  the given one. The empty graph path is also allowed.

All three tests concern existence, with no obligation to witness
head uses. Positive events available at one endpoint remain available
at later C positions. We only use this monotonicity among positive
endpoints, never from zero.

### Sources of extra pending calls

Fix an accepting tree of events. A pending child of control r at
an event of endpoint e can be replicated, still bounded by e,
in each of the following situations.

1. The rightward path of the event visits a control twice and
   this pending child is attached at one of the steps between
   the visits. Repeat that interval of the path. This adds the
   child, with all other new pending children feasible.
2. The event at p has a **different** pending child of control
   v in the same strongly connected component as p in the graph
   at e. Use a copy of the event at p, routing v back to p through
   that graph at e. Put the original event subtree there. This
   adds the chosen child r. Fill all other new children feasibly.
   The extra reader finishing at e exists by the original event.

These constructions leave the original tree available inside the
new one. They work for any finite multiplicity. The condition on v
uses its control and the graph at e, regardless of the actual
endpoint of the child v.

For each control r having any such source mark one source event
with largest endpoint E(r). Also mark one event witnessing each
required grammar or reader head. A reader head is witnessed by
its launch event with its run. There are at most

    j = s + H

marked events. Prune every replicable child subtree containing no
mark. Here replicable means satisfying one of the two tests at
its actual parent, including when that parent was not itself
marked. This pruning specifies what to remember. We restore the
missing pending children by feasibility when constructing a
proof.

### Boundedly many events to remember

The remaining tree has degree at most s+j. At most j children
of an event can lead to marks. Of the other surviving children,
no two are attached at the same control on the rightward path.
Otherwise the earlier attachment is covered by the first test.

Call a surviving edge ordinary if parent and child endpoints lie
in the same interval and their controls in the same strongly
connected component there. Any path has at most s(t+2) other
edges. Intervals can only decrease down the path and within one
interval every edge follows the corresponding graph.

On a path, each branching node whose followed edge is ordinary
has a mark in an off-path subtree. Indeed every other child was
replicable by the second test, so to survive it must lead to a
mark. These marks are distinct along the path.

Keep all marked events, leaves, branching events and events with a
single surviving child along a nonordinary edge. At most

    h = 2j + s(t+2) + 2

such events occur on a path. Every remaining chain consists of
unmarked unary events along ordinary edges. Keep its first and
last events too, keeping just one if the chain has length one.
After suppressing the other unary events there are at most

    K = (s+j+2)^(3(h+1)+2)

kept events by depth and degree. For each kept event retain its
entire original rightward path and the reader run. The rightward
path need not be short at this stage.

### Which additional reads can be supplied?

For each positive endpoint e, flag a reader type u in either of
the following situations. In both, the event path to u must be
available at e.

1. For a marked source of control r with E(r) ≥ e, there is a
   path at E(r) from r to the start of this event path.
2. Between two distinct kept ends of one of the unary chains
   above, e lies inclusively between their endpoints. The event
   path starts in their common component and has a pending child
   in that component.

Each omitted reader using a pair has its type flagged at its
last selected C. For a reader in a pruned subtree, use the marked
source for the root control r of that subtree. The events leading
down to the reader all have positive endpoints at most E(r).
Their edges still exist at E(r), giving the first test. For a
suppressed unary event, its ordinary outgoing edge gives the
second test.

Conversely we may request any finite number of runs whose types
are flagged at their last C positions. For the first test use
extra pending children at the marked source, traverse the graph
path at E(r), then use the requested event at e. For the second
test, bridge the two kept ends. Start at the designated pending
child of the first kept event and finish at the control of the
last. They are in the same component. Insert the requested events
in order of nonincreasing endpoint, connecting them by paths in
that component. Use the pending child in the component to continue
after each requested event. All connectors can be assigned the
endpoint of the event they lead to. Use the same bridge with
no requests when necessary. Other pending children can always be
filled feasibly. Endpoints along each constructed path never
increase. No old reader run is required at an omitted event.

Thus we can rebuild the proof if the kept events retain their
endpoints and the feasibility information is preserved there,
all required head uses remain witnessed, and each main position
is covered by a kept run or an individually possible flagged run.
Use one request for every missing position. This argument also
works after deleting records provided the relevant endpoint
orders and availability tests survive.

### Shortening the word

Protect the record of every positive kept endpoint. For each reader
type with a possible positive endpoint protect records witnessing
its earliest such endpoint. This costs at most b+1 records per
type. Take an accepting path of its automaton and erase state
loops before its final selected C. The automaton can skip the
deleted positions. The remaining selected symbols up to and
including that C have length at most b+1. These extra witnesses
are only for availability.

Deleting records outside this set preserves the endpoint tests
at every surviving C. Each earliest witness remains, and later
endpoints can use it by moving the last C. A run on the shortened
word can also skip the deleted positions in the original. The
test at zero is unchanged. Consequently the intervals, graphs
and flags at surviving positions are preserved, with the same
kept-event and marked-source data. Empty intervals can be ignored.

Record boundary information as in the shorter proof, with the
following changes.

- The kept runs are those of the K or fewer kept events. Require
  their endpoints to remain fixed. In the chronological automaton
  distinguish the phase after the final selected C, choosing that
  C when taking its transition. In this phase all remaining input
  is skipped. Empty runs begin in this phase. Only this phase can
  accept. The histogram includes the phase.
- Use prefix and suffix state sets for each reader type on an
  automaton that must select its final C at a position flagged
  for that type. Forget masks here. All other input positions are
  treated as usual, including skips. This automaton has at most b
  states after the phase enlargement.

With this K and b the same count

    R = q 2^(H+2tb) (K+1)^(tb)

bounds the possible information. There are at most F = K+t(b+1)
protected records. A shortest accepted word therefore satisfies

    T ≤ L = F + (F+1)(R+1).

Otherwise a stretch of unprotected records has more than R+1
records. Delete between equal boundaries after records within
that stretch. Kept runs before their final C are matched by
retaining the suffix's assignment to its kept event. Kept runs
past that C retain the prefix's assignment. This is legitimate
because no kept endpoint was deleted and the phases agree across
the match. The masks have the same union as in the shorter proof.
A surviving position originally covered by a flagged run still
has such a run, by the same prefix and suffix state argument.
All flags on the remaining word are unchanged. Rebuild the
event tree by the two tests above. Kept events retain all marked
grammar heads, and the aggregate run masks retain the required
reader heads. This gives an accepting proof on a shorter word.

### Bounding the grammar after shortening

Write J = (N+1)L + 2H + 1. As before mark at most J grammar
nodes or leaves to preserve coverage and head uses, including
a leaf to ensure a nonempty selection. Work in the original binary
grammar tree. Keep the ancestor paths, contracting a repeated pair
of **control and endpoint** on each unmarked chain between marks
and branching points. This preserves every comparison with other
subtrees. There are at most s(NL+1) such pairs.

An unmarked side tree whose root has endpoint e can be shortened
to height at most 2s in grammar nodes. Keep all empty readers empty
and move every positive reader endpoint to e. The root endpoint is
unchanged and every comparison still holds. Now contract repetitions
of control and endpoint within this side tree. Only zero and e occur.
No coverage or head obligation depends on these unmarked runs.

The earlier counting of chains and side trees gives the sufficient
leaf cap

    k + 16(s(NL+1)+1)(J+1) 2^(2s+1).

Its bit length is polynomial. Apply the ordinary ordered table
to obtain the EXPTIME bound.

### Arbitrary regular words with one final letter for pairs

The argument also applies to an ordinary finite-state writer of
arbitrary words over data letters and C. Let each edge push one
letter. Drop the pulses and auxiliary readers. At exit launch one
recursive grammar of the same form, with linear readers still
taking a,C pairs. There need be no bound on consecutive C positions
and no alternation condition on the writer.

Indeed use single positions instead of record boundaries. Reader
availability still grows among the C positions. All event and
flag arguments apply unchanged. Protect the selected positions of
the earliest witnesses and the kept endpoints. The same boundary
count bounds the length of the word by L. An empty word already
satisfies this bound. In the tree estimate there are at most L
positions to cover and at most L+1 endpoints. The same table with
the resulting leaf cap gives an EXPTIME bound. This covers writers
whose output need not be periodic or have bounded periods.

The proof uses the separation of branching from subsequent scanning.
It allows private pushes inside the linear readers. It gives no
general bound for private pushes inside the recursive grammar or
for recursive forks interleaved with reads of a partially shared
stack. Nor does the exact-copy
condition in the earlier table implement a second stack operation
that restores a saved stack after a subcomputation.

## Reproduction

Run `python3 -B research/fixed-alphabet/check_ordered.py` from the
repository root and compare with [the receipt](ordered.txt).
The [script](check_ordered.py) compares the position conditions
with stack execution for 1,384 scripts with equal numbers of pushes
and pops through six transitions over AB and AC. It uses the
[normal-term checker](../../scripts/check_fixed_alphabet.py) for the
disjoint fork, five cyclic examples, three two-record examples with
the prescribed number of main readers and the recursive counterexample.
A further recursive example has three readers. They read the first
record, both records and the second record respectively. The middle
reader pushes and pops a private letter between its reads.

It also compares the untruncated ordered table with direct recursion
on supports. The 9,000 comparisons use 300 acyclic graphs of five
states with two rules per state, all binary words of length at most
three and both fork semantics. They compare the entire set of possible
head masks. These tests omit go edges in the acyclic graphs.

On 100 recursive grammars the script tests the extra-reader and
chain arguments separately. The models have three controls, three
reader types and three positive endpoints with monotone sets of
available types. They allow empty readers independently. For each
tested source or chain, request one copy of every indicated pair
of reader type and endpoint simultaneously. Check by direct binary
grammar closure that a context exists with all these pairs and
exactly one hole for the continuation. This checks 399 replication
and 755 chain requests. It ignores head masks and does not test
unbounded multiplicities or record deletion.

These finite checks do not verify the bounds on recursive proofs,
the complexity estimates or the quantified statements.
