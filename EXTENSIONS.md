# Four extensions of the Lean proof

The [decision proof](PROOF.md) settles whether a formula has a proof.
We can also ask which tests are essential, how small a proof can be,
and whether a proof satisfying a separate condition exists. The
[verification record](STATE.md) links the checks. The
[research notes](research/sources.md) give prior work and scope.

## 1. When a short context needs no table

A context is a word of types. Every position counts. A **squeeze** shortens
each maximal run of equal letters to any positive length up to its original
length. It preserves the order and the number of runs. For example, `aabba`
can become `aaba` or `aba`. It cannot become `ba` or `ababa`.

Fix an alphabet S with m distinct letters. Let w be a word over S and
H a finite list of forbidden words. A **separator** is one forest over S
which reads w plainly and has no flexible reading equal to a word in H.
This is the branch test from section 5 of the decision proof.

**Theorem** ([short_solution](Ticket/DecideForest.lean)).
If `length w ≤ m + 1`, a separator exists exactly when H contains no
squeeze of w. The obstruction works at every length.

**Proof.** Identify two adjacent equal positions. For a cover of the old
word, assign the merged position to the union of their sides. Each child
either keeps its projection or merges adjacent copies. If the first
position must go to the right, it still does. Iterate for a squeeze.
Induction over the forest therefore preserves both plain and flexible
readings. In particular, a forest reading w plainly also reads every
squeeze flexibly.

Conversely, build a chain. The empty word uses the empty forest and a
singleton uses one leaf. For the head a of a longer word, use the tail's
chain on the left and the leaf a on the right. Label the application
with a fresh letter. There is one gap per application. At most m labels
are needed. There is no deeper occurrence of the same label to jump to.
The right leaf fixes the first position. The left side either starts
after it or shares that position with an identical letter. These are
exactly the two nonempty cases of a squeeze. The chain reads w plainly
and every flexible reading is a squeeze. It works against all of H at
once. See [exactChain and squeezes_iff](Ticket/Short.lean).

This shortcut is integrated in `feasible`. For longer words it can still
reject a squeeze. Other cases may need the full procedure. The next
section proves the length limit is exact.

## 2. Which subsequences matter?

In a different question, the target need only **contain** a flexible
reading as a subsequence. For example, the chain for `ab` fits inside
`aba`, although it cannot read the entire word `aba`. The distinction
matters because unmatched branches may share positions that other
branches already cover.

Fix a list T of m distinct application labels. Leaf letters are free.
A reduced test is a subsequence in which consecutive selected letters
differ. Write `Tests k w v` if every such test of w through length k
occurs in v. Order matters. For example, `aba` tests both occurrences
of a, even though `aa` is excluded as a test.

**Theorem** ([transfer_iff](Ticket/Transfer.lean)).
Every forest with application labels in T that reads w plainly can read
some subsequence of v flexibly if and only if `Tests (m+1) w v`.

**Proof.** Section 3 of the [decision proof](PROOF.md) proves sufficiency.
For necessity, fix a reduced test t of w through length m+1. Use the
chain above for t with labels from T. Since t is reduced, its only squeeze
is itself. Put this chain in parallel with separate leaves for all of w.
The new forest reads w plainly by sharing the selected positions with
the chain. Every flexible reading still contains t. By hypothesis one
such reading fits inside v. Thus t occurs in v.

This justifies dropping adjacent repeats from the **tests**. Exact
contexts still keep multiplicity. For example a single leaf reads `a`
but cannot supply two variables in `aa`.

### A binary lower bound

**Theorem** ([Sharp.sharp_profiles](Ticket/Sharp.lean)).
For every m and every such T, two words on two distinct letters agree
on **all** subsequences through length m, yet transfer from one to the
other fails. The two letters are leaf letters and can be chosen independently
of T.

Let `Aₘ(a,b)` alternate from a for m+1 letters. Let `Pₘ(a,b)` concatenate
m pairs, starting with `ba` and switching between `ba` and `ab` after
each pair. Take `v = Pₘ` and `w = Pₘ Aₘ`.

- Every binary word of length at most m fits inside v. Take one letter
  per pair. This includes words with repeats.
- The alternating word Aₘ does not fit. For m = 0 the target is empty.
  For the induction step, matching a must skip the first b. Even the
  earliest match leaves only the remaining pairs with a and b exchanged.
  The remaining alternating word cannot fit by induction.
- Thus w and v have the same full profiles through length m. The reduced
  test Aₘ, of length m+1, separates them. Apply the theorem above.

At m = 2 the two words are `baababa` and `baab`. Both contain `aa`,
`ab`, `ba` and `bb`. Only the first contains `aba`.

### Exact separation for a family closed under subsequences

Write `domain H` for every subsequence of every word in H, including
the words themselves. Use the same distinct alphabet S of size m for
leaves and application labels, and take w over S.

**Theorem** ([solution_domain_iff](Ticket/Transfer.lean)).
At any length, a separator against `domain H` exists exactly when each
v in H misses a reduced test of w of length at most m+1.

**Proof.** If one v passes all the tests, transfer forces every candidate
to read a forbidden subsequence. Otherwise choose one missing test per
word in H. Put all their chains in parallel with the leaves for w.
The chains can reuse the same labels because no jump crosses from one
parallel branch into another. They can also share positions in w. Every
flexible reading contains every chosen test. Hence it fits inside none
of the words in H. The empty family needs only the leaves.

**Corollary** ([Sharp.short_limit](Ticket/Sharp.lean)).
For every S containing distinct a and b the short-context shortcut can
fail at length m+2. Take `w = Aₘ₊₁` and forbid every subsequence of
`Pₘ₊₁`. The only squeeze of w is itself, and that word is missing from
the forbidden family. But every shorter test is present in `Pₘ₊₁`, so
there is no separator. With S = {a,b}, use `w = abab` and forbid the
subsequences of `baabba`.

These are bounds for forest readings. They make no assertion about
which histories a particular formula reaches, or the running time of
the full search. Actual ancestor lists can omit subsequences.

## 3. A smallest normal proof

Each [certificate](Ticket/Best.lean) records the mode, exact context
and result type at every node, with zero, one or two children. A leaf
is a variable. A unary node is an abstraction or a change from neutral
to normal. A binary node is an application. A cover must exist locally.
The tree does not record a particular assignment between identical
positions. Count every node, including the change of mode.

For example, the three nodes proving `p → p`, read from the root down,
are an abstraction in the empty context, a change of mode in `[p]`
and the variable in `[p]`.

**Theorem** ([minimumProof_correct and minimumProof_none](Ticket/Minimum.lean)).
On any type A, `minimumProof A` returns `none` exactly when A is
unprovable. A result `some c` passes `verifyCert A c`, has a normal
proof of exactly `c.nodes` nodes and costs at most as much as every
closed normal proof of A in the `NF` calculus.

**Proof.** The checker compares the root to the requested goal and each
list of child goals with the local rule list. It uses no search history.
The [rule inversions](Ticket/Steps.lean) build a normal proof of exactly
the stated size by induction over any passing certificate. Hilbert
soundness follows from `NF.sound`.

The search checks the branch test, tries every listed rule, recursively
builds the required child certificates, and picks a smallest success.
The same well-founded history relation as in the Boolean search proves
termination. Any result passes the checker by construction.

For the lower bound on all competitors, suppose the goal has a proof of
size n and every proof of every ancestor is strictly larger than n.
The replacement lemma lets the current goal pass. Choose a mathematical
least size m ≤ n here and inspect a proof of that size. Its immediate
premises have proofs strictly smaller than m. Each such proof is smaller
than every proof of the new ancestor and every older one. Induction
therefore returns child certificates no larger than these premises.
Reassembling this rule costs at most m. The search chooses a result at
least as good. This is `best_bound`. At the root there are no ancestors,
so the bound applies to every normal proof. Normalization then proves
the `none` statement.

The checker certifies validity and size. Minimality follows from the
search theorem. The metric counts rules in a normal proof tree. It
does not minimize a Hilbert derivation, a combinator expression, a
shared graph or bare lambda syntax.

## 4. A finite-state condition on a normal proof

A [monitor](Ticket/Machine.lean) computes one of d states at each node
from the bottom up. Its transitions see the rule and the following data.

| Rule | Inputs |
| --- | --- |
| Variable | Type |
| Change of mode | Type and child state |
| Abstraction | Domain, codomain and child state |
| Application | Argument type, result type and ordered child states |

A Boolean function selects accepting root states. For a fixed formula,
all observed types are subformulas. There is no access to variable names,
whole contexts or the way a cover shares positions.

**Theorem** ([Monitor.certificate_iff](Ticket/Constraints.lean)).
For any such machine M and type A, `M.decideConstrained A` terminates
and returns true exactly if some ordinary certificate c satisfies both
`verifyCert A c = true` and `M.final (M.eval c) = true`.
[Monitor.synth_correct](Ticket/Constrained.lean) also gives a smallest
accepted proof, with states on its nodes. Use `M.verify A` to check that
marked certificate. If every root state is accepted, the decision agrees
with the original logic.

**Proof.** Add one state to each normal rule. Forgetting the state
gives an ordinary proof of the same size. Conversely, evaluating the
machine annotates any such proof. Induction on ordinary certificates
and on annotated derivations gives `Monitor.accepts_iff`, preserving size
in both directions.

For search, label the result of each application with the pair consisting
of its result type and its output state. Lean encodes a pair (A,i) as
`A → atom(i)` for use as a label. This code is injective. It may coincide
with an ordinary hypothesis type. Leaves and applications are different
constructors. Search starts at a marked goal and generates only marked
premises. That invariant makes decoding safe. The raw function `moves`
alone cannot tell whether an arbitrary arrow-to-atom type was meant as
a code. Contexts remain ordinary. The enlarged alphabet is finite.

Now a flexible jump preserves the state needed by the enclosing proof.
The [replacement lemma](Ticket/Machine.lean) works again. At application,
the chosen occurrence justifies exactly its recorded result and state.
At abstraction the same discharge argument restores the bound variable
and the child state. Each transition thus receives the same inputs
required by its rule. No monotonicity of the machine is assumed.

[Enumerate](Ticket/Transitions.lean) the ordinary rules and all finite
tuples of child states giving the requested parent state. The marked
replacement lemma permits the same pruning argument and the same
minimum proof search. Minimize over all accepting root states. The
state-forgetting and annotation results give the claimed equivalence
with ordinary certificates. This decides existence under the specified
constraints. It does not show that the full language of proofs is regular.

### A fixed type with unbounded minimum cost

Take the [machine](Ticket/Constraints.lean) that counts applications,
capped at b. Variables give zero, unary rules keep their child's state,
and application returns `min b (i+j+1)`. Accept exactly state b. Induction
proves that this accepts precisely certificates with at least b
applications.

For an atom p, keep the type `(p → p) → p → p` fixed.
[Monitor.iterator_minimum](Ticket/Family.lean) proves an exact formula
for every natural number b.

| Required applications | A smallest proof in lambda notation | Rule count |
| --- | --- | --- |
| 0 | `λf. f` | 3 |
| 1 | `λf x. f x` | 7 |
| 2 | `λf x. f (f x)` | 10 |
| b ≥ 1 | `λf x. fᵇ x` | 3b + 4 |

**Lower bound.** By induction a neutral proof in state i costs at least
3i+1, and a normal one at least 3i+2. Application combines one of each
and adds one node. Capping the count only weakens this bound. The
outermost rule must abstract f because a closed neutral proof needs a
variable. A neutral proof of `p → p` with just f available can only be
f itself. Applying f would return the atom p. This case has cost three
and zero applications. A positive threshold forces the second abstraction,
so the body costs at least 3b+2 and the whole proof at least 3b+4.

**Attainment.** For b = 0 take the identity on functions. For b positive
start with `f x`. Each further application of f shares f across the two
branches and uses x on the right. It adds a variable, an application and
a change of mode. The two abstractions give exactly the stated total.
Minimum search attains the bound.

In particular, finding the unconstrained minimum and testing just that
one proof would already fail for b = 1. The state has to be part of
the search. This example concerns a changing condition on one formula.
It gives no general algorithm for deciding whether the set of inhabitants
of an arbitrary type is infinite.
