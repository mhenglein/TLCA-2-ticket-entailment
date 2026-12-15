# Positive arithmetic capacities at order three

Working note for [issue 2](https://github.com/mhenglein/TLCA-2-ticket-entailment/issues/2),
15 December 2026. Codex paper argument based on `c16fde3`. An independent
internal Codex reader checked the support, block and loop arguments.
This note has no new Lean proof or external review.

## Claim

Let C be a finite acyclic arithmetic circuit with s gates, one designated
output o, constants 1 and 2, and binary addition and multiplication.
The two inputs of a gate may coincide. Write B(i) for the positive integer
at gate i. Given C and **unary** m ≥ 1, one can print a closed type of
order at most three on at most six atoms, in polynomial time and
O(s log(s+1) + m) bits, with the following properties.

1. It is provable exactly when m ≤ B(o).
2. Its set of closed beta-normal hereditarily right-maximal inhabitants
   up to alpha-conversion is finite in either case.
3. A multiplication reachable from the output forces order exactly three.

The threshold counts distinct exterior positions. Repeated occurrences
of a position are allowed. Squaring n times from 2 gives a family with
m = 1 whose finite languages contain terms of height at least
2^(2^(n−1)) for n ≥ 1. Thus an upper bound of the form 2^poly(N) on
the height of **every** member of every finite language would fail
already here, for N the input bit length. This says nothing about a
bound on a shortest inhabitant.

## Construction

First use atoms A for data, P for scratch positions, D for delimiters,
and separate atomic states S(i,t) for gates i and modes t in {A,P}.
Put G(i,t) = D → S(i,t). Start at (o,A). For addition at (i,t), visit
(L,t) and (R,t), where L,R are its two inputs. For multiplication visit
(L,t) and (R,P). Keep each visited pair once, with exactly these heads.

| Gate at (i,t) | Head types |
| --- | --- |
| 1 | t → D → S(i,t) |
| 2 | t → t → D → S(i,t) |
| L + R | G(L,t) → G(R,t) → D → S(i,t) |
| L × R, loop | G(L,t) → D → (P → S(i,t)) → S(i,t) |
| L × R, end | D → G(R,P) → S(i,t) |

Use one variable per row applicable to the pair. In particular a product
gets both heads. Fix any order on these variables. In the closed type
the domains read from left to right as the list of heads, m copies
of A, and D, followed by S(o,A). All head variables are older than
every data, scratch and delimiter position.

We use the [exact normal calculus](../../Ticket/Core.lean). Every
lambda-bound variable must occur. At an application with nonempty
free support, the right argument must use the newest free position
of the application. Equivalently, if the function uses a position,
the argument must use a position at least as new as every one used by
the function. The [normalization](../../Ticket/Normalize.lean) and
[soundness](../../Ticket/Sound.lean) results connect these proofs to
provability. We may work with long normal forms by the expansion
argument in [the coding note](coding.md#state-words-suffice).

## The upper bound on the number of positions

In any occurrence of a long proof of G(i,t), call the A and P positions
in scope **before** its own delimiter exterior. Count the distinct
exterior positions used by this occurrence, including both kinds
together. We claim the count is at most B(i), even in the presence of
older delimiters. Induct on the circuit. The only heads returning
S(i,t) are the heads indicated for that pair. Every argument of atomic
type A, P or D must be a variable. Constants therefore give the stated
bound. At a sum the count is at most the sum of the two child counts.

At a product, after the fresh delimiter d is introduced, the body has
a chain of k ≥ 0 loop heads ending in an end head. Each loop has the
shape

    f M e (λp. N)

with M of type G(L,t), e of type D, and p of type P. The k variables
p are distinct, all newer than d. No additional delimiter is in scope
at an e on this chain, since the delimiters introduced inside M go
out of scope there. Thus e is at most as new as d. Applying f M
to e forbids M from using any scratch position introduced on this
chain, even if t = P. The remaining heads and delimiter arguments
cannot themselves use any scratch position. Consequently all k
positions must occur in the G(R,P) argument of the end head.

That argument has the k positions among its own exterior positions.
By induction k ≤ B(R), and at most B(R) − k of its positions can be
exterior to the whole product. The k left arguments use at most
k B(L) exterior positions together. The desired bound follows from

    k B(L) + B(R) − k ≤ B(L) B(R),

since B(L) ≥ 1. There is no assumption that a deeper checker
distinguishes the origins of different P positions. The count charges
all of them, and the delimiter forces coverage of the k local ones.

At the output every one of the m data binders must occur. This proves
the necessary inequality.

## Realizing the capacity

For each visited pair, supply a nondecreasing list in binder order
of B(i) positions of type t, all older than the fresh delimiter d.
Repetitions are permitted. Construct a proof of G(i,t) using exactly
the positions in this list among the exterior data and scratch
positions, no older delimiters, and all heads reachable from (i,t).
The list is nonempty. After abstraction over d the newest free position
is the final position in the list, since every head is older.

At a constant, apply its head to the list in order and then to d.
At a sum, split the list into consecutive pieces of lengths B(L)
and B(R). Apply the sum head to the resulting proofs, then to d.
The second piece ends at least as late as the first. At a product,
partition into B(R) consecutive pieces of length B(L). Use B(R)
loop heads, one per piece, with M given by induction on that piece
and e = d each time. At the end use the end head on d and on the
proof for G(R,P) supplied by induction on the list of all the newly
introduced scratch positions in their binder order.

For the product, d is newer than every free position of each M.
Every recursive argument after abstraction over its p still uses d,
via the end head. The final checker uses a scratch position newer
than d. These comparisons check the application condition, and the
final checker uses every new scratch position. Reachable heads all
occur because each gate value is positive. At the root take the m
data positions in order, padding by repetition to length B(o). This
proves sufficiency. The possibly huge list is used to prove existence
and is never printed in the type.

## Fixed alphabet, finiteness and height

Use the [state words](coding.md#state-words-suffice) on three fresh
atoms X, Y and Z, replacing each visited state by a distinct
equal-length binary word of domains X,Y ending in Z. Use length
max(1, ⌈log₂ r⌉) for r visited pairs. The proof of reflection applies
here too. At a Z body each child state call uses only its own fresh
bit positions among the bits in scope at its entry. All other
arguments except the final bit arguments are either variables of
type A, P, D or abstractions and calls of the displayed forms.
Induction from the leaves forces each body's bit binders into its
own trailing slots bijectively in increasing order. Thus the head
matches the state. Deleting those applications and abstractions
preserves the support comparison at every other application.
Conversely, adding the fresh bit binders and applications locally
in order realizes every constructed long proof with the coded states.

There are at most 2s visited pairs. Give the six atoms fixed short
names. Each head contains constantly many state occurrences, so the
claimed printing bound follows. Each G(i,t) and each P → S(i,t)
has order one after coding. Every head has order at most two and a
loop head has order two. Closing over the heads gives the order bound
under [the project's convention](../../Ticket/Shapes.lean).

The same circuit induction bounds the size of **all** long proofs
for each fixed input. At a product there are at most B(R) loop heads,
at most B(R) left subproofs and one right subproof. At the other gates
the number of subproofs is constant. Each local spine, including its
state bits, has bounded size. Eta expansion never decreases term size,
so this bounds all normal inhabitants. Bounded-size closed terms with
de Bruijn positions form a finite set. For the squaring family the
construction uses exactly B(n−1) nested loop heads at the root, which
gives the height claim even with one exterior data variable.

### A short member always exists in the positive case

For this family one can construct a member of polynomial height
whenever the language is nonempty. Induct with a list of x distinct
ordered exterior positions, where 1 ≤ x ≤ B(i). At constants repeat
the last position as necessary. At a sum with x ≥ 2, split into
nonempty consecutive parts of sizes at most B(L) and B(R). For
example take min(x−1,B(L)) in the first part. When x = 1, give
the one position to both calls. At a product take

    k = ⌈x/B(L)⌉ ≤ min(x,B(R)).

Use k consecutive nonempty pieces of size at most B(L) and run
exactly k loops. The right call receives the k new scratch positions.
All comparisons in the construction still hold, and every reachable
head occurs. No recursive argument list grows. Starting from m data
positions, each path crosses at most m loops per visited gate
and at most s gates, since the circuit is acyclic. With the bit
abstractions and applications the resulting term has height
O((sm+s+m) log(s+1)). Its size need not be polynomial.

## Limit for the lower-bound problem

In the [vector encoding](../../Ticket/Vectors.lean), read from leaves
toward the root, a source decrement supplies one unit. The construction
above has the same direction of inequality for a large supply. It
allows a call to pay for **up to** B(i) positions. With one exterior
position the same call can succeed even if B(i) is enormous. Reversing
the logic would require forcing a continuation to use **at least**
B(i) distinct positions, with no way to spend the obligations in
unrelated calls. The product proof uses the inequality k ≤ B(R) at
exactly this point.

[Demri, Jurdziński, Lachish and Lazić, §§3 and 5](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/djll-fsttcs09.pdf)
distinguish large positive entries from the large subtractions needed
in their simulation. This note proves no translation of that simulation.
Indeed the threshold question for these standalone types can be
answered by evaluating each gate with its value capped at m, since
the operations are monotone and all values are positive. Neither
the lower complexity upper bound sought in issue 2 nor its proposed
hardness follows from this example.

## A restriction on a proposed dual

There is also an obstruction to forcing a large count by inspecting
a previously generated block of atomic positions. This section uses
the [fixed-set path argument](paths.md#eliminating-one-compulsory-letter)
in addition to [the layer decomposition](../../paper/layers.tex).
It is conditional on that path argument. The arithmetic construction
above is independent of it.

List contexts here from **oldest to newest**. Fix a finite
subformula-closed set E of n types, an older context H over E and a
nonempty word w of length r over k atoms in E. Write wᵖ for p copies
of w. All proofs below use types in E. A filling of X over a context
is a family of neutral proofs, one per slot of the given type list X.
Their supports are sublists whose union covers the entire context.

**Block shortening.** If X has a filling over H wᵖ, then it has one
over H wᵖ′ for some p′ ≤ p satisfying

    p′ ≤ n + Lₖ(|H| + n r),

where L uses n stock coordinates and q = r controls in the path
argument. The bound is independent of the size of X. For fixed k its
logarithm is polynomial in n, log(r+1) and log(|H|+2). The estimate
with q = r follows directly from the displayed recurrence for L.

To see the one-letter rule, put S(J) equal to the types having a
neutral proof over some sublist of J, allowing unused positions. To
fill X over J a, select the slots whose proofs use the newest position
a. At least one slot must be selected. Each selected slot t is replaced
by the holes Y of a layer D(a, neutral, t; Y). Unselected slots pass.
The resulting list must have a filling over J. Conversely such a choice
and filling supply a filling over J a by the layer lemma, grouping
the older proofs by slot. For S alone this says

    S(J a) = S(J) ∪ {t in E | some D(a, neutral, t; Y)
                              has all its slots in S(J)}.

Individual proofs of the Y slots suffice here, since the entire
older context need not be covered in this test.

Iterating a word thus only enlarges the set, and the update for a
whole word depends on the current set alone. By n periods the set
has stabilized. During all further periods each intermediate set is
that same set S, by monotonicity. It suffices to treat p > n.

Take a filling witnessing the hypothesis. Remove positions from
newest to oldest by the one-letter rule. At the cut just above H,
mark enough remaining slots to cover H, at most |H| in all. Trace
these marks back through the nr removals nearest H. Keep the input
of each marked output and the input of one selected slot whenever
none was retained for that step. Thus at the cut above H wⁿ we need
a vector v of at most |H| + nr marked slots. Any stock supported in S
and covering v works here. Indeed, use the marked slots and their
original fillings over H wⁿ. Their traces ensure coverage of H and
of each of these nr positions. Each extra slot has a proof over some
sublist of H wⁿ by the definition of S. Reassigning slots of identical
type does not affect an ordinary cover.

The preceding part of the removal sequence starts at X and reads
the reverse of w repeatedly in the constant set S. Keep the phase
modulo r in the control. All letters are compulsory. The menu for a
consists of replacements t ↦ Y with D(a, neutral, t; Y) and all slots
in S. For lower-bound bookkeeping allow also projections to zero or
one of their outputs. A projected operation is realized by its actual
layer, passing any unrequested surplus unchanged. The menus are
uniform on each letter and a batch uses distinct inputs before any
new output becomes available. The fixed-set shortening therefore
gives at most Lₖ(|H| + nr) steps still covering v. Since the control
returns to its initial phase, the surviving sequence reads a whole
number of reversed periods. Replay on actual slots and use the
preceding coverage observation at the cut. This proves the bound.

In particular, consider an exact normal proof over H wᵖ J for a
fixed goal, where J is any nonempty list of newer positions. Expose
its layer at the newest position and use the one-letter removal rule
on the remaining J positions. This produces an X filled over H wᵖ.
The shortened filling can be inserted under the unchanged layers.
Thus even if the test uses an arbitrarily long newer suffix, it cannot
accept some count yet require p ≥ 2^(2^d) for a family indexed by d
with n, |H| and r polynomial in d over fixed k, once d is sufficiently
large. One can also take J empty. Use a single neutral slot for an atomic
goal. For an arrow goal, take the body of its first abstraction,
eta-expanding a neutral term first if necessary. The added binder
gives a nonempty suffix for the body, and subformula closure keeps its
type in E. Abstract again after shortening. A further finite-state restriction on the number of periods can
be preserved by including its states in the phase control when reading
in reverse, provided its size remains polynomial.

This argument varies an already available context. It does not
shorten an arbitrary derivation that *generates* the context while
retaining other obligations along the way. In particular a compiler
that couples the number of generated positions to correlated side
proofs has not been excluded.

## A failed reversal with nested loops

Here is a separate counterexample, independent of the path estimate.
Write b(0) = 2 and b(i) = b(i−1)². A proposed lower bound could
generate b(d) obligations of type A by a sequential program, then ask
a final proof to cover them. For each level i = 1,...,d choose a
scratch atom c(i) distinct from A. Let +t introduce one token of
type t, and let −t read one available token of that type. The following
program allows any positive number of iterations at each call.

    L(0,t)  =  +t  +t
    L(i,t)  =  L(i−1,c(i))  [ −c(i)  L(i−1,t) ]⁺

With the intended iteration count b(i−1), one can run L(i,t) leaving
exactly b(i) new tokens of type t. Use the first call's outputs for
the reads and leave all earlier tokens untouched. But if any two
levels share a scratch atom, L(d,A) can leave strictly fewer than
b(d) tokens of type A with no scratch tokens left over. This failure
already occurs with no token sharing or expansion in the generator.

For d = 2 and c(1) = c(2) = C, run L(1,C) with one iteration. The
two initial C tokens become three after one read and two additions.
Run the outer loop three times. Each iteration reads one of these
three and runs L(1,A) with its intended two iterations, leaving four
A tokens. The result is twelve A tokens instead of sixteen.

Generally take i < j with c(i) = c(j). Inside a call L(j,A), consider
its first subcall L(j−1,c(j)). Descend through a single output-producing
iteration at each intermediate level to L(i,c(j)). There choose
b(i−1) − 1 iterations instead of b(i−1). This is positive. One
unused token of c(i) remains, which has exactly the output type c(j).
Including it, the call produces

    1 + (b(i−1) − 1) b(i−1) = b(i) − (b(i−1) − 1)

output tokens. All other calls in this first subcall run as intended,
so its total output falls by the same positive amount. In L(j,A)
use exactly this smaller number of iterations, paying one of those
tokens at each iteration. The A output falls strictly. If j < d,
make this change in a single output-producing call of L(j,A) and
leave every other iteration count above it unchanged. Every enclosing
call then loses just the number of outputs lost by its one changed
child. The final number of A tokens is exactly

    b(d) − (b(i−1) − 1) b(j−1).

The counterexample survives the ordinary marker discipline. Even
grant the compiler separate control states for the full call sites
by inlining to a finite graph, without making any efficiency claim
for this inlining. Give each loop test an edge to its body and one
to its exit, returning from the body to the test. This graph also
allows zero iterations, but the particular run just constructed uses
positive counts at every site, so both edges are used everywhere.
Alternatively, if i ≥ 2 all the counts in the run are at least two.
One may then enter the body directly for a required first iteration
and still use both repeat and exit edges. Such a collision among
levels 2 through d is guaranteed if d−1 exceeds the scratch alphabet
size.

A +t edge from q to r has head (t → M → S(r)) → S(q), a −t edge
has head t → S(r) → S(q), and a control edge has head S(r) → S(q).
Use a fresh marker M, an initial marker position and the pack head
M → M → M. End with G(o,A) → M → S(end), using the capacity
construction on disjoint states, delimiters and scratch positions
for a circuit of value b(d) − 1. This value can be built using
b(i) − 1 = (b(i−1) − 1)(b(i−1) + 1), starting at 1.

All heads precede the initial marker. At the end the capacity
argument can use all the A tokens, padding with repetitions, and the marker argument packs
every marker from oldest to newest. Each recursive state still uses
the newest marker available at its entry. Thus a read can use an
older token before the recursive state, and a +t argument abstracting
the token and fresh marker still uses the preceding marker. The
[ordinary state coding](coding.md#state-words-suffice) applies with
a single disjoint enumeration of all states. The shortened run gives
a legal proof where a genuine lower bound b(d) would have failed the
final test. This refutes the proposed reversal with reused scratch
types. Additional restrictions on the lifetime of a token could
change the argument.

The final capacity can even equal the defective count, avoiding
the need to pad. Construct b(ℓ) and b(ℓ) − 1 as above, then use

    u = 1 + ∑_{ℓ=i}^{j−1} b(ℓ−1)(b(ℓ−1) − 1)
    v(j) = u b(j−1)
    v(ℓ+1) = v(ℓ) + b(ℓ)(b(ℓ) − 1)   for j ≤ ℓ < d.

Since b(ℓ)(b(ℓ) − 1) = b(ℓ+1) − b(ℓ), the first sum gives
u = 1 + b(j−1) − b(i−1). Thus v(d) is the exact defective count,
with O(d) gates when earlier values are shared. The circuit itself
uses only the specified positive operations and constants.
