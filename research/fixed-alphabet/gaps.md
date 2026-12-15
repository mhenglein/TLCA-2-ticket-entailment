# Repeated payment losses in minimum closed proofs

Working argument for [issue 2](https://github.com/mhenglein/TLCA-2-ticket-entailment/issues/2),
15 December 2026. Codex paper argument with finite replay checks.
An independent internal Codex reader checked the forcing of the
words, the cost comparison and the exposed slots. The new construction
has no Lean proof or external review.

The [loss of payment options](merging.md) can occur repeatedly on one
path of **every minimum-cost closed normal proof** of an input. Four
inner types and eight atoms suffice. With the maximal true allowed sets
there are arbitrarily many strict increases at alternating letters A,B.
Between successive increases are arbitrarily long ordinary stretches
using both C and D. Each stretch has large supplies for C and D. Their
descendants lose both options at the next strict crossing read upwards.
Even choosing smaller admissible sets leaves many long stretches with
both letters.

Here cost counts [normal proof nodes](../../Ticket/Core.lean), including
mode changes. The construction forces exponentially many leaves in a
depth parameter. Its minimum proofs have polynomial height. The multiplicities
below count actual slots. We do not show that a tight trace needs nearly
as many slots, that the activation threshold of the
[compression argument](three.md) is reached, or that a minimum witness
with free table leaves has the same structure.

## Types

Lists of domains are written oldest first. A list followed by an arrow
denotes a curried type. Use distinct atoms A,B,C,D,M,E,X,Z. Choose
positive integers r,p and put

    m = 2p,    u = (CD)^p,    L = r+m+1.

Choose a depth d with N = 2^d ≥ m+1. Let g_i alternate A and B starting
with A. For i = 1,...,r, e = 1,2 and k = 0,...,d choose distinct words
of common length h = ⌈log₂(2r(d+1))⌉ over A,B. Write Q(i,e,k) for
the word of domains ending at E, and put R(i,e) = Q(i,e,0).
For 0 ≤ j < m let W(i,e,j) be the suffix of u after j letters,
as domains ending at R(i,e).

Use one head of each following type for each allowed index. V makes
each word result R available before the mixed stretches. J forces
binary trees. F provides their cheapest leaves. The longer prefixes
on P and O make additional payment options available at specified
stages. These heads must themselves occur because they are bound.

    V(i,e)     = M^L → R(i,e)
    J(i,e,k)   = Q(i,e,k−1) → Q(i,e,k−1) → Q(i,e,k)     (1 ≤ k ≤ d)
    F(i,e)     = g_1 ... g_i → W(i,e,0)
    P(i,e,j)   = M^L g_1 ... g_i → W(i,e,j)              (1 ≤ j < m)
    O(i)       = M^L g_1 ... g_i D D → R(i,2)

Brackets with subscript i concatenate the indicated lists in increasing
order of i. The two remaining heads H0 and K use the following types.

    G  = [g_i g_i u]_i → X
    H0 = C D M [g_i R(i,1) R(i,2)]_i G → Z
    K  = M [g_i Q(i,1,d) Q(i,2,d)]_i → X

Take the closed input H → Z for this list H of outer binders.

    H0, K, all V, all J, C, D, M, [g_i M]_i, all F, all P, all O, M

The input has order three. Its [inner alphabet](paths.md#controls-at-order-three)
is exactly A,B,C,D since the arrow arguments of the heads are G and
the word types. Printing the explicit type over the fixed alphabet costs
O(r m (r+m+h) + r(d+1)(h+1)) bits. It uses one copy of each head,
independently of the number of occurrences in a proof.

## Why the words force their heads

Use the [normal calculus](../../Ticket/Core.lean). Every binder must
occur. When a head is applied to successive arguments, the maximum
free position of each argument must be at least as new as the head
and all earlier arguments. In particular a list of atomic variable
arguments must use nondecreasing positions.

First expand to long form as in the [state coding argument](coding.md#state-words-suffice).
Consider a word goal over H or over H followed by the G binders,
including word goals nested in such a proof. Only F, P, O, V and J
can head the E body. Every argument of atomic type A,B,C,D or M
must be a variable.

The letters used in the words also occur as g arguments, so the
separation of those uses needs proof. Call a bit position one bound
by a word abstraction. No C or D is bound inside a word call.
The g arguments of F, P, O precede a **nonempty** list of C,D
arguments. Hence none of those g arguments can use a bit position,
since all such positions are newer than all C,D positions. V uses
only M before its word. J has only child word calls before its word.

Induct from the leaves. Each child call uses none of the current
call's bit positions. All h fresh bits of the current call must
therefore occur in its h trailing argument slots. They occur bijectively
and in binder order. This forces the word and excludes the use of
older bits. In particular the head has the required i,e,k.

All the tag abstractions and trailing bit applications can now be
omitted. Each head applied to just its arguments before the word
has the exact required arrow type, and the exterior support is
unchanged. In a proof expanded from a shorter normal proof, these
earlier arguments were already present. At a word goal the head has
h domains remaining after those arguments. Stopping before them
would leave too many domains, even before any initial bit abstractions.
Thus a minimum-cost proof has no extra tag abstractions or bit
applications. The outer binders themselves cannot be omitted since
H ends at M whereas the only head returning Z has final domain G.
Nor can a final part of the G binders be omitted since G ends at D
whereas the only head returning X has an arrow as its final domain.

## Minimum cost

The Z body applies H0. Its R arguments can use only V, since in the
outer context there is no C or D later than any F, P or O. The G
argument binds all its positions and uses K. Each of the 2r word
arguments of K has a forced complete binary J tree with N leaves
of type R. Each leaf uses F, P, O or V of its own index, with O
available only for e=2.

All F, P and O variables must occur at least once. Only these leaves
can use them. A variable applied to s atomic variables in normal
mode costs 2+3s. A binary J node in normal mode adds four nodes
to its two child costs. F has i+m atomic arguments, while every
other choice for that leaf has at least L > i+m. Consequently the
lower cost bound uses each required P and O just once and F at
all remaining leaves.

The following proof attains this bound.

1. Apply H0 to the old C,D,M. For each i supply the old g_i and
   the two V applications using that group's old M repeated L times.
   Finally supply the proof of G.
2. After binding the G positions apply K to the final M of H.
   For each i give it the first g_i of the pair in G and the two
   J trees.
3. In each tree use every matching P once and the matching O once
   if e=2. Fill every remaining leaf with F. Use the final M of H
   for all M arguments. Use the second member of each pair in G
   for the g prefix. Use all of the current u block for F, its
   prescribed suffix for P and its final D twice for O.

In each J tree all leaves end at the same D, so the two children
of every J have equal latest free positions. The groups of K use
successive blocks. The G argument after abstraction uses the final
M of H. These comparisons and the order of the old variables at H0
verify the application condition. Every binder occurs.

Thus every minimum-cost proof uses exactly one of each P and O in
its required J tree, with N−m+1 F leaves for e=1 and N−m for e=2.
The proof cost is at least 2rN just from the leaves. The height,
counting constructors on a single proof path, is
O(|H| + r(m+2) + d + L + r), with |H| the number of outer positions.
A path uses only one branch at each J. This bound applies to all
minimum-cost proofs by the same forced spines and arities.

In every such proof the C,D arguments of each leaf occur in block
i of G. Indeed, the g prefix starts after the late F, P or O head
and needs i different g runs. Thus the first C,D argument is in
block i or later. After the whole tree the remaining g arguments
of K need r−i different runs later than its latest C,D position.
This forces block i. The leaf uses one g position from each of the
first i pairs. F uses all m positions of u in order since adjacent
letters differ.

## Allowed sets along the path

On descent follow the outer abstraction bases, the right argument
G of H0 and the bases of G. The final M of H occurs in G via P
and O. At each application using the newest position, the right
argument uses it, so this gives a path in the
[layer decomposition](../../Ticket/Layers.lean). The inner base
edges in descending order carry the positions of G up to but
excluding its final D. The X body has that final D as its newest
position. In particular each mixed stretch contributes at least m−1
base edges and both C and D occur in each stretch when p ≥ 2.

Let S_i be the subformula types with a neutral proof over a sublist
of H followed by g_1,...,g_i, allowing omissions throughout the
combined context. In particular S_0 uses H alone. These are the
maximal true sets by the [one-letter update](capacity.md#a-restriction-on-a-proposed-dual)
and the following checks.

Each W(i,e,j) first enters at S_i. The only possible heads are the
matching F, P and possibly O. The last h domains identify the pair
and index zero, and the domain just before those h is D, excluding V.
All matching heads need i alternating g arguments after the old g
positions. Conversely use F on the appended g prefix for j=0.
For j>0 use P on the final M of H repeated L times and that g prefix,
stopping before u. Likewise D D → R(i,2) is supplied by O at S_i
and is absent earlier. The first g_i therefore increases the set
strictly and its duplicate fixes the set by
[same-letter grafting](three.md#grafting-at-the-same-newest-type).

Every C or D update fixes every S_i. The V and J spines up to and
including their word results are available already at S_0 using
the old M positions. The H0 and K spines are also available there.
In particular K can use the old g_i followed by J trees with V
leaves using the old M of that group. For H0 use the constructed
proof. The only further suffixes a new C or D could supply are from
a late F, P or O after completing its g prefix. The corresponding
W types, D D suffix of O and R results are already present by then.
No final argument of atomic type A,B or M can use a newest C or D.
The variables C,D are already available in H. This proves the
claimed updates and identifies the actual chain of maximal sets.

## Stocks and payments

Read the same path upwards. After processing the last D of block i,
each F(i,e) leaf supplies one hole

    T(i,e) = W(i,e,m−1) = D → R(i,e).

The application to that D is right-only because all earlier arguments
are older. In the last block this is the exposure of the X body.
In earlier blocks it occurs when processing the neutral fillings left
by later cuts. Each occurrence supplies its own slot even when the
same head variable was used. Thus there are at least N−m copies
of each T at this cut in every minimum proof.

T(i,1) can pay C via W(i,1,m−2). That is, the right-only
application of this function hole to a newest C supplies a neutral
layer at T(i,1). T(i,2) can pay D via D D → R(i,2) using the O prefix.
Both T types can also pay g_i via P(i,e,m−1).
The copies can wait at S_i. These are menu options, independent of
which ordinary steps survive. The minimum proof need not exercise
all those choices.

Every line from either T loses both C,D options at the strict g_i
crossing. Its possible preceding arrows are suffixes of the matching
F, P or O. All their arguments are atomic and therefore variables.
One can peel C,D arguments or start peeling the g prefix. All
suffixes with a nonempty remaining C,D part and no remaining g
part are absent in S_{i−1}. Thus a line surviving the crossing must
have peeled a g_i by then. Once that happens only preceding g
letters and possibly M remain. The final word and the remaining
C,D sequence distinguish these suffixes from other heads. This
reasoning permits a both application peeling the repeated D in O.
In older blocks no descendant of either source can pay C or D.

For r ≥ 2 there are also sources for the ordinary g payments.
For example, reserve copies of T(r,1) and use the P predecessor
at the retained strict g_r crossing. The new slot is the suffix left by applying
P(r,1,m−1) through g_{r−1}, available at S_{r−1}. At each intervening
strict crossing peel one more g from this prefix. Each copy can
therefore pay the ordinary duplicate g_j in a chosen earlier block j
without relying on intervening ordinary edges. There is a separate
copy per such payment if N−m ≥ r. This route covers both A and B
along the chain when r ≥ 3, although just one of them occurs as an
ordinary g in each block.

## Smaller annotations

Allow any annotations from the empty allowed set that contain the
actual stock and use true guards for all added types as in
[the demand rules](paths.md#making-singleton-operations-available).
They are contained at every point in the maximal true sets.

Immediately after the two g_i positions in descending order,
**every** W(i,e,j) occurs in the actual stock. For j=0 use an F
leaf. For j>0 use the mandatory P of that index. The first C or D
supplied to that leaf exposes the head applied only through g_i.
This slot persists to the cut since the partial term uses no C,D
positions of the block. The same reasoning applies to the D D
suffix of O, including when its two arguments coincide. Hence these
types must already be in the allowed set at the start of the mixed
stretch. They were impossible before the first g_i. At least one
of the two g_i steps is strict for every annotation. No W can first
enter strictly inside a mixed stretch.

Other possible additions at C,D steps number at most

    A₀ = 12r(d+1)+10

over the whole path, independently of p. A neutral target is the
newest variable or the codomain of an allowed application. For V,
F, P and O a final M, g or bit argument cannot use a newest C or D.
At the remaining domains only the W, D D suffix of O and 2r types
R above are possible. H0 and K together have 6r+5 domains. The
2rd heads J each have two domains before their word. Add the two
variable cases. These counts fit A₀, and each added type enters
only once.

For example take d=r and p=r^4 for sufficiently large r. Then each
of the two T counts at the indicated cut is at least 2^r−2r^4.
Each mixed stretch contains at least m−1 base edges. Removing at most A₀
strict edges splits it into at most A₀+1 pieces. Some constant-set
piece therefore has length at least (m−1−A₀)/(A₀+1), which grows
as Ω(r²), and uses both C and D. The pieces in different blocks
are separated by forced strict changes. Smaller annotations may
introduce extra changes between the pieces.

## Reproduction and limits

Run `python3 -B research/fixed-alphabet/check_gaps.py` at the repository
root and compare with [the receipt](gaps.txt). The [checker](check_gaps.py)
uses the [existing normal-term checker](../../scripts/check_fixed_alphabet.py)
on six explicit proofs. It verifies order and inner alphabet, compares
node count with the sum over the prescribed spines, and reports proof
height. It also checks preceding arrows and follows the concrete
neutral exposures. For these particular choices all F and P leaves
end at the last D and O uses it twice. The two T multiplicities
are N and N−1 in each block.

The finite checks do not establish minimality or the statements about
all annotations. The argument rules out bounding the number of these
mixed stretches just by choosing minimum ordinary proofs or smaller
allowed sets. It gives no lower bound on the demand cap needed by
a different proof search.
