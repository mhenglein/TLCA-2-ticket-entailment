# The remaining quantitative test

Research record for [issue 2](https://github.com/mhenglein/TLCA-2-ticket-entailment/issues/2),
15 December 2026. Codex paper arguments. Independent internal review
of the comparison, first estimate and example. No Lean or external review.
The link to ordinary VASS below concerns the *abstract* path question.
It does not supply a hardness result for ticket entailment.

## How much shortening suffices?

Use n, q, m, G and L from [the path proof](paths.md). Fix k ≥ 3 inner
binder types. After the initial region, on any constant-set segment
followed by a strict enlargement
at most k−1 letters can occur. In the proof of G for that segment, the
large-stock argument needs a length bound on a suffix with **at most
k−2 compulsory letters and one additional optional letter**. Optional
letters still allow real operations, and can be necessary to reach
a later source. No estimate on the whole length of a preceding
constant-set segment is required. The final segment may use all k
letters, but its existing estimate need only be used once.

For example, the following hypothetical length estimate on that
relaxed suffix would suffice, for q ≤ 2n² and every m,

    h(m) ≤ 2^p(n) · (m+2)^(1+δ(n)),
    0 ≤ δ(n) ≤ C log₂(n+2)/n,

where p is a polynomial and C is a constant depending at most on k.
Use the same permissions on retained edges as in the path proof.
Then G(m) = (n+1)(m+2h(m)+1) suffices for the preceding segment.
Each strict enlargement raises log₂(m+2) at most to

    (1+δ(n)) log₂(m+2) + p(n) + O(log(n+2)).

After n iterations the total multiplicative factor is at most
exp(nδ(n)), polynomial in n. The final L or G bound for fixed k
also preserves polynomial bit length. The [period bound](loops.md)
has only a number of nested calls depending on k. Hence the displayed
hypothesis would put all three problems in EXPTIME for that k.
The constants must give a uniform computable cap for the table.

Another sufficient form is a family of bounds with exponent 1+ε
and a coefficient whose logarithm is polynomial in n and 1/ε. One
can take ε = 1/n. An affine bound is stronger than necessary.

One can also allow an additive error p(n)(1+ℓ)^(1−ε) in the
logarithmic recurrence, where ℓ is log₂(m+2) and 0 < ε ≤ 1
is fixed. Concavity gives (1+ℓ′)^ε ≤ (1+ℓ)^ε + ε p(n) for
the next value ℓ′. After n updates ℓ still has a polynomial bound.

### Counting one letter suffices at k = 3

Suppose there is a two-letter path bound r = r(m) for the following
problem. One letter is compulsory, the other optional. Find a
shortening with at most r occurrences of the **optional** letter,
including its empty batches. The length can be greater. Use the
permissions of the path proof. In particular one can shorten the
result further to a shortest subsequence of itself. This preserves
the bound r and gives the existing affine G₁(m) for tight traces
on that relaxed path. Below we show how to replace G₂(m) by an
affine function of m+r with polynomial coefficients in n and q.
This makes the near-linear estimate above sufficient for r alone.

First consider any irreducible path with both letters compulsory
but at most r occurrences of B. We need a bound on every original
tight trace. If A is relaxed, keep B compulsory and shorten to
length at most

    h = L₀(m+r).

Indeed, mark one service per B edge and the m terminal slots.
Trace the service inputs as well as the terminals. A designated
service can itself supply other marks. Treat its input as an
additional leaf on its incoming line while keeping the actual
service vertex protected. Equivalently, attach one dummy child to
each designated vertex, with no further moves. The resulting forest
has m+r or fewer leaves. Suppress unary chains and protect forks,
all designated B services, and additive births. Erase loops on
unprotected chains and between protected edges as in L₀. The
extra r protected edges fit its factor 8.

Repeat the activation proof, looking **only** for a large type that
can reach an A service. Use threshold

    C = m + r + 2h + 1.

Before that first A, large types may still contribute to B services,
but together can require at most r slots in addition to the traced
suffix inputs. All other descents from large types lead only to
those inputs. Thus at the witnessing cut at most m+h+r units of
the large type are traced after shortening the suffix with A relaxed.
There are h additional reserves, enough for all surviving A edges.
Irreducibility forces the original suffix length to be at most h.
Tracing the original prefix again gives a uniform norm bound

    J = (n+1)C,

also valid if no such A exists.

Now start with two compulsory letters with no count restriction.
Apply the first-activation argument to either letter, using threshold

    B₀ = G₁(m) + r + 1.

Call the letter of that first activation B. The assumed shortening
with B optional and its subsequent minimization use at most G₁(m)
inputs and require at most r extra payments. These fit at the
activation cut. If the original path was irreducible, its suffix
therefore already contains at most r occurrences of B. The suffix
is irreducible from its actual starting stock since a deletion
could also be used on the whole path. Hence J bounds all tight
traces on this **original** suffix, even if the relaxed shortening
changed the operations. Before the activation, large types can
serve only the J traced inputs. The bound nB₀ + J follows for
the entire path, including the case with no activation.

A proof of the stated optional-letter estimate is still missing.
The argument does not assume that the number of unpaid steps was
unchanged by a shortening.

## Comparison with ordinary coverability

A related question asks for *linear* dependence on endpoint magnitudes
for ordinary vector addition systems with states. See
[Czerwiński's 2023 problem](https://www.opentcs.cc/problems/bounds-on-the-length-of-a-coverability-path-in-vass/)
and [Czerwiński, Guttenberg, Orlikowski, Sinclair-Banks and Zheng,
ICALP 2026, §8, Conjectures 30 and 32](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.177/LIPIcs.ICALP.2026.177.html).
The latter paper discusses a similar composition of estimates over
successive strongly connected components. Its conjectures have
different parameters. They cannot simply be used as theorems here.

The following reductions explain why a universal affine path estimate
would have implications beyond the ticket problem. Take an ordinary
d-dimensional VASS with finitely many controls and unit additions or
subtractions. Use one slot type per coordinate. Addition is an
additive step giving a single unit, and subtraction of coordinate i
is a compulsory step with the sole operation i ↦ 0. There are d
letters. An ordinary run is a permitted path. A shortening may pay
a subtraction step with several units of i, but never with zero.
Paying exactly one instead preserves all later enabling by monotonicity.
Consequently an affine L bound with coefficient depending only on n,q
would give a length bound linear in the target norm for this VASS,
independently of its starting vector. General finite integer edge
vectors can be expanded to paths, all negative units first, using
private controls. This can be costly for binary weights, so it does
not preserve every quantitative dependence in the cited conjectures.

The same conclusion follows from the abstract G bound alone, using
one extra letter. Replace every edge by a mandatory consumption of
one fuel slot followed through a private control by that edge.
Supply initial fuel equal to the length of one shortest covering
run. Ask for no fuel at the end. The resulting witness admits no
permitted shortening deleting an edge, since every path through
private controls consists of whole pairs. A tight trace must request
one fuel unit per pair at the start. An affine bound on those traces
would therefore bound the original shortest length affinely. This
argument does not assert that the unrestricted abstract edge model
is realized by any particular typed layer grammar.

## A stress case for shortcuts based on one price

Even when there is one control, a shortest **subsequence of a given
run** can be forced to retain inverse operations. The unrestricted
shortest run can be much shorter.

Write stocks in coordinates A, B, C. Start a backwards covering
calculation at (m,m,m), m ≥ 1. For a forward effect Δ a backwards
step sends x to the componentwise positive part of x − Δ. The
following arrows denote backward updates. Remove one unit on the
left if possible (otherwise stay at zero in that coordinate), then
add the listed units on the right. These updates use disjoint
input and output coordinates. Take this sequence in order.

1. Apply A → B+C exactly m−1 times.
2. Apply B → C exactly 2m−1 times.
3. Repeat the pair A → B, B+C → A exactly 4m−2 times.
4. Finish with A → B, B → C, C → ∅.

The successive demands after the first three stages are
(1,2m−1,2m−1), (1,0,4m−2) and (1,0,0). Thus zero covers the
last demand after stage four. This is equivalent to a forward
covering run from zero using the reversed sequence of forward
edges, of length 11m−3.

No proper subsequence works. During stage three A+B cannot decrease,
including when a subtraction is clipped. Stage four can decrease it
by at most one. Thus after stage two one must have A+B ≤ 1. Since
A ≥ 1, this forces all of the first two stages. The final B → C
must be used to reduce A+B, and then its new C requires the final
step. Therefore C must already be zero at the end of stage three.
This forces every B+C → A. Now the number of A units initially
present and added forces every remaining A → B. For m ≥ 2 the
sequence contains both A → B+C and B+C → A. A single linear
functional cannot decrease strictly on both. This example has
linear length and does not refute the proposed quantitative test.


For comparison, the unrestricted shortest length using those forward
effects in any order is 6m. Each forward step increases 3A+2B+C by
at most one. From zero add 3m units of C, convert 2m of them into B
and convert m of those into A. This is a concrete distinction between
allowing arbitrary paths and deleting from a supplied path.
