# Coding states and testing counters at order three

Working record for [issue 2](https://github.com/mhenglein/TLCA-2-ticket-entailment/issues/2),
15 December 2026. Based on `c16fde3`. These arguments are on paper.
Codex developed them. They have no new kernel proof or external review.
They leave the fixed-alphabet complexity question open.

## Source and order audit

[Schmitz, version 4, §§3–5](https://arxiv.org/pdf/1402.0705v4#page=9),
Proposition 5.1, gives 2-EXPTIME hardness for comprehensive expansive
reachability in ordinary BVASS. Use a finite tree from the designated
state at zero to leaves in a single designated state at zero. Downwards,
an increment adds one, a decrement needs and removes one, a split
partitions a vector by addition, and expansion adds one in a coordinate
already positive. Every listed rule must occur. Expansion has no such
obligation. [Figure 2](https://arxiv.org/pdf/1402.0705v4#page=10)
starts with an increment in a fresh coordinate and also introduces
one coordinate per rule of the intermediate instance. This source
theorem supplies no fixed bound on the dimension.

[Vectors](../../Ticket/Vectors.lean) uses these directions and records
the exact set of used rules. Deduplicate rule records and renumber states
and coordinates densely, including the root and leaf. Extending by zero
works in both directions since an unmentioned coordinate stays zero
under every move from the root. The source theorem concerns a vector
system. Its application to ticket entailment uses the separate marker
construction in [§4 of the paper](../../paper/layers.tex) and
[BV.reduction](../../Ticket/Encode.lean).

Use the [Lean order](../../Ticket/Shapes.lean) of the entire closed type.
Atoms have order zero and ord(A → B) = max(1 + ord(A), ord(B)).
Write Q(q) for a state, T(i) for a counter and D for the marker.
The three rule heads are

- (T(i) → D → Q(r)) → Q(q) for an increment,
- T(i) → Q(r) → Q(q) for a decrement,
- Q(r) → Q(s) → Q(q) for a split.

The other heads are D → Q(leaf) and D → D → D. There is a final
marker variable D. All these heads are abstracted, in the usual order,
over Q(root). Thus a non-atomic substitution for an incremented T(i)
has **three** enclosing domains and forces order at least four. A state
has at most two enclosing domains. The input is an explicit tree,
with polynomial-time many-one reductions in binary bit length.

## State words suffice

For s states choose distinct words w(q) of common length
h = max(1, ⌈log₂ s⌉) over fresh atoms X,Y. Substitute the curried type
w(q) → R for Q(q) everywhere, with a fresh common result atom R.
Leave D and the d distinct T(i) unchanged. This uses at most d + 4 atoms.
Each head has order at most two, and an increment still forces the
whole type to have order exactly three. Enumerating the words and
printing h domains per state occurrence takes polynomial time and
O((number of rules + 1)(h + log₂(d+2))) bits. Give X, Y, R and D
the first four identifiers, then number the counters densely.

Provability is preserved by substitution in the four schemes and
modus ponens. For reflection, use closed normal proofs with exact
positions as in [Core](../../Ticket/Core.lean). Expand to long form.
An unapplied function at an arrow goal can be applied to a fresh last
variable and abstracted over it. This is an allowed application since
the new variable is newest. Complete the spines recursively, expanding
the new variable arguments at strictly smaller types. Every original
free support is preserved outside its expansion.

After the outer binders, a state goal introduces h fresh bit variables.
An increment child also introduces its counter and marker before its
own state bits. The only heads returning R are rule heads and the stop
head. Each takes its ordinary arguments followed by exactly h bit
arguments. Every bit argument is a variable. Marker and counter
subproofs cannot use bits because the only relevant heads are the
corresponding variables and marker packing.

Induct up the finite tree of state calls. Each child uses precisely its
own bit variables among the bits available at entry to its R body.
Consequently the current h fresh bits must all occur in the h trailing
argument slots at this node. They occur bijectively, with no room for
an older bit. Their levels are nondecreasing by the right-hand newest
position condition at successive applications. Hence they occur in
binder order, forcing the head word to equal the goal word. This works
for repeated occurrences of one state and identical sibling states.
Erase the trailing applications and bit abstractions, restoring each
state type. Each remaining argument has exactly the original non-bit
support, with the same relative order. At each retained application
the function prefix and argument used no exterior bits even before
erasure. The same ordered cover therefore works. This gives a normal
proof at the original type, so [NF.sound](../../Ticket/Sound.lean) followed by
[BV.decode](../../Ticket/Decode.lean)
recovers a comprehensive run.

On this family the same equivalence holds for infinitude. In a yes
instance the unbounded normal proofs from [BV.encode](../../Ticket/Encode.lean)
remain normal proofs with the same node counts under type substitution.
Use the existing equivalence between unbounded proof costs and infinitely
many inhabitants modulo alpha-conversion. On a no instance reflection
excludes even one inhabitant. Finiteness is therefore the complementary
predicate here, including the empty case. No claim about injectivity
of arbitrary substitution on inhabitants is needed.

## Flat counter blocks fail

Consider an assignment of nonempty words v(i) over a finite alphabet
to coordinates. At +i introduce the letters of v(i) as consecutive
atomic binders, oldest to newest, before the marker. At −i request
them as consecutive arguments before the recursive state. This
preserves order three. Each use of a genuine token can supply a
whole block, but fragments can also be shared.

Suppose distinct i,j satisfy alph(v(i)) ⊆ alph(v(j)). Take five
states with the forced prefix +j, +i, +j leading from 0 through 1
and 2 to 3. At 3 allow a −j self-loop and a −j exit to leaf 4.
The source is negative since i becomes positive and can never decrease.

Call the blocks X₀, Y₁, X₂ in binder order. Use one decrement on
all of X₀. For each variable y of Y₁ choose an index r in v(j)
bearing its letter. Use another decrement with positions before r
from X₀, then y, then positions after r from X₂. Use a final decrement
on all of X₂ to exit. Each list is increasing in level. The recursive
argument uses the newest marker, so it can follow any such list.
The stop packs all markers from oldest to newest. At each increment
the recursive abstraction still uses the preceding marker. All heads
and all binders occur, including the loop. With coded states, abstract
and apply each fresh state word locally in order. This is an unintended
closed normal proof. Repacking the newest marker arbitrarily often
also gives infinitude on these negative instances.

### Even an instance-dependent word assignment can fail

Fix an alphabet of k letters. Take d > 2^k coordinates, with d ≥ 2.
Build **one** negative instance as follows. A fixed binary tree of
split rules at the root starts d+1 branches. Its internal states and
the intermediate states below are fresh. All branches start at zero.

- The main branch increments 1 through d, then d through 1, in that
  order, and reaches a common state c.
- Auxiliary branch i increments each coordinate except i twice and
  also reaches c.
- From c choose one of d paths indexed by i. Path i decrements all
  coordinates except i in increasing order, ending at the same leaf
  state. For each such coordinate b use a mandatory
  −b edge to a fresh private state with a −b loop, followed by a
  mandatory −b exit to the next stage or to the leaf. Thus at least
  two decrements of b occur. Only the first edges of the d paths
  have source c.

No run can finish the main branch because whichever path is chosen
leaves its omitted coordinate positive. This holds without the rule
coverage requirement. The system has 5d² − 2d rules.

Now choose any words for this instance. Two coordinates j < i
have the same set of letters. In the main branch the j blocks enclose
both i blocks. Choose path i. Use its two j edges on whole j blocks
and its j loop once per variable of either i block, by the same
prefix and suffix construction. Read each other non-omitted block
whole. There is no order constraint between successive lists of
decrement arguments, because each recursive state uses the newest
marker. Auxiliary branch b takes path b and uses each of its two
blocks per coordinate whole, repeating one whole block once on the
loop to cover that rule. Thus every listed rule occurs somewhere.
At every initial split both children use the same outer marker, and
each leaf packs its branch's markers. This gives a closed normal proof
using all binders for every word assignment, even if the lengths are
unbounded. The construction also works with empty words, omitting
their letter arguments and still using the required heads.

This rules out the specified flat replacement, including its combination
with state words. Other ways of compiling the machine may change the
transition structure or the protocol for reading a counter.

## Reproduction

Run `python3 -B scripts/check_fixed_alphabet.py` and compare with
[the receipt](../../checks/fixed-alphabet.txt). The checker infers
types and exact supports for explicit normal terms. It checks binary
state comparisons, three invalid terms, positive runs and all distinct
nonempty binary word pairs of lengths at most four satisfying the
inclusion condition in the five-state example. It also builds 148
complete branching witnesses with d = 2, 3, 5, including all permutations
of the five words ε, A, B, AB, BAAB. The source impossibility follows
from the missing decrement, independently of the finite tests.

Two internal Codex readers reviewed the state and counter arguments,
one also comparing the statements with the Lean declarations. Both
identified the need to specify the short identifiers in the bit bound.
The bound above incorporates that correction.
Run `python3 scripts/verify.py` for the unchanged Lean base. Its scope
does not include this note.
