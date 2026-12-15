# Why bounding the number of source coordinates is insufficient

Working argument for [issue 2](https://github.com/mhenglein/TLCA-2-ticket-entailment/issues/2),
15 December 2026. Codex development with independent internal mathematical
review. This is a paper argument without external peer review. This concerns only the
source predicate [BV.Comprehensive](../../Ticket/Vectors.lean), with
finite explicit rule lists. It gives no upper bound for general ticket
types over a fixed alphabet.

For each fixed dimension d, comprehensive expansive reachability in an
ordinary BVASS is in NP. In particular, reducing from this restriction
by [compressing the states](coding.md) cannot prove 2-EXPTIME hardness
under polynomial-time many-one reductions. NP is contained in EXPTIME,
strictly below 2-EXPTIME by the deterministic time hierarchy.

## Removing expansions

Use the ancestor set from [Schmitz, §4.3, Claims 4.4 and 4.5](https://arxiv.org/pdf/1402.0705v4#page=8).
The extra obligation here is to use all rules. Let Q be the states,
R the set of distinct rules and I the coordinates. Use controls (q,S,T).
The set S ⊆ I records coordinates incremented strictly above this node.
The set T ⊆ R records rules used at or below the node. The root control
is (root,∅,R). Any leaf has (leaf,S,∅) with stock zero.

Read vectors **upwards**. A downward increment of i passes S ∪ {i} to
its child and subtracts one from i on the way up, requiring positivity.
A downward decrement of i requires i ∈ S, passes S unchanged and adds
one on the way up. A split passes S unchanged to both children and
adds their stocks. At every internal node take the union of the child
T sets and the singleton current rule. There are no expansions.
Accept any nonnegative stock at the root.

An expansive run labels S and T as stated. A positive coordinate must
have an ancestral increment. Suppress expansion nodes and recompute
stocks upwards. Each new stock dominates the corresponding old stock
because an expansion discarded one unit on the way up and all remaining
operations are monotone. No listed rule is lost.

Conversely, project each stock to its coordinates in S, zeroing the rest.
All relations are exact after projection except a first increment of i.
There the projected parent has zero at i and the child has some z ≥ 1.
Insert z−1 expansions after the increment. This restores a genuine
expansive run at zero with exactly the required rules.

## Polynomial height for fixed d

The following is the usual dimension argument for coverability
([Demri, Jurdziński, Lachish and Lazić, §3, Lemmas 4–5 and Proposition 6](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/djll-fsttcs09.pdf#page=6)),
using the number of controls on a path. The masks S and T are nested
in opposite directions. On a single path at most

    N = |Q| (1 + d + |R|)

distinct controls occur. The same is true after passing to any
subsequence. Fix siblings on an upward path, turning splits into
additions by constants. At each step a coordinate loses at most one.
There is no final lower bound beyond nonnegativity. With j coordinates
tested, a feasible path has a feasible subsequence between the same
controls of length at most

    H₀ = N
    Hⱼ = N (Hⱼ₋₁ + 1)ʲ + 1 + Hⱼ₋₁.

With no tests remove control loops. Otherwise cut when a tested
coordinate first reaches at least Hⱼ₋₁ + 1, possibly at the start.
Before the cut remove loops between identical controls and tested
stocks, keeping the crossing edge if present. Without a cut this
already suffices. After the cut omit the large coordinate from the
tests and use induction. The suffix can no longer exhaust that
coordinate. The other tested stocks follow the shortened path.
This proves the recurrence without a bound on sibling additions.

A minimum-node accepting tree therefore has height at most H = H_d
in edges. A longer leaf-to-root path could be shortened, retaining
siblings on surviving edges. Equal endpoint controls at each splice
preserve the masks, hence also total rule coverage. H is polynomial
for fixed d.

## Certificate with unmarked side trees

One can now saturate exponentially many masks. To see the sharper NP
bound, in a height-bounded witness mark one occurrence of each rule
and include its ancestors. Always include the root. The retained
skeleton has at most 1 + |R|(H + 1) nodes, plus at most twice as many
boundary children. Guess that skeleton, including rule choices and S
masks. Every listed rule must occur in it. Side trees need no T masks.

For each boundary child use a bottom-up table on (q,S), height at most H
and vectors clipped coordinatewise at H + 1. Start with leaves and use
the same operations with clipping after each update. The table is
polynomial at fixed d. Choose boundary entries and evaluate the skeleton
with the same clipping. This accepts only actual cover trees, since
real stocks dominate clipped stocks by induction. Any extra rule in a
side tree belongs to R, and all members of R are already witnessed.
For completeness use the original tree of height H. At a subtree
of height h ≤ H the clipped vector dominates the true vector truncated
at H + 1 − h. This follows by induction since each edge loses at most
one and truncating a sum of nonnegative inputs at a threshold preserves
its truncation if the inputs were clipped no lower than that threshold.
In particular no required positive coordinate is lost. This proves the
certificate bound even if the underlying tree is exponentially large.
