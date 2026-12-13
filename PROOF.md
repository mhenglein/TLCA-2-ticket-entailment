# A decision procedure for implicational ticket entailment

## An example to read first

Let `f : A → A → B` and `x : A`. In the term `f x x`, both arguments
are the same variable. Write contexts newest first. The first application
uses the left list `[f]` and the right list `[x]`. Together they cover
`[x,f]`. The second application uses `[x,f]` and `[x]`. Together they
again cover `[x,f]`. This time the newest position is shared.

Each application uses its newest variable on the right. We can discharge
`x`, then `f`. The result has type `(A → A → B) → A → B`, the W scheme.
For `p → q → p` with atomic p and q, discharge would require a normal proof
of p using both variables. Neither can head an application. A variable alone
uses one position. So the decision must be negative, even if p and q are
the same atom. The files [Basic](Ticket/Basic.lean) and
[Examples](Ticket/Examples.lean) check these examples.

## Statement and proof strategy

Consider [the exact fragment in TLCA Problem 2](https://tlca.di.unito.it/opltlca/opltlcasu9.html).
A formula is a finite tree with numbered atoms at its leaves and implication
at each fork. Arrows associate to the right. Take all substitution instances
of the four schemes

- I gives `A → A`.
- B gives `(A → B) → (C → A) → C → B`.
- B′ gives `(A → B) → (B → C) → A → C`.
- W gives `(A → A → B) → A → B`.

The only inference takes `A → B` and A to B. For any input formula A,
write `Prov A` when such a derivation exists.

**Theorem.** For every A, the program `decideTicket A` terminates. It
returns true exactly when `Prov A`. This is also equivalent to the
existence of a closed term of type A built by application from B, B′, I, W.

The decision result is known. We follow [Vincent Padovani](https://arxiv.org/abs/1106.1875v6)
on normal inhabitants, stable application trees and shortening. We prove
a finite test with short subsequences and use it in a different search.
See [the source comparison](research/sources.md) for the history and limits.

## 1. Exact contexts and normalization

A context is a word of types. Every position represents one used variable.
Equal letters at different positions remain distinct. A cover of a word z
by l and r assigns each position to the left, to the right, or to both.
The two projections must read l and r in order. A right cover also assigns
the first position to the right if z is nonempty. Empty words are allowed.
In search we try giving each tail position to the argument first, then
the function, then both. This only changes enumeration order.
See [Core](Ticket/Core.lean) and [Merge](Ticket/Merge.lean).

A neutral proof starts with a variable of type A and context `[A]`.
It may apply a neutral function of type `A → B` to a normal proof of A,
using a right cover of the result context. A normal proof is a neutral
proof viewed as normal or an abstraction. Abstraction takes a normal proof
of B in `A :: z` to one of `A → B` in z. Count each rule as one node,
including the change from neutral to normal. The two modes, list of types
and conclusion determine the search goal. No variable naming convention
is needed in the formalization.

**From these proofs to the four schemes.** Close a goal by discharging its context
head first. B transports a theorem `A → B` through any number of common
outer hypotheses. Given closed proofs for the two inputs of an application,
induct on the length of the combined context. At length zero use modus ponens.
For a first letter C used only on the right, the remaining contexts have
an ordinary cover. If its right side has the new first position, use B
to turn the function into a map from `C → A` to `C → B` and recurse.
Otherwise turn the argument of type `C → A` into a map from `A → B` to
`C → B` by B′ and recurse with the sides exchanged. Both transformations
take place under the corresponding remaining hypotheses. When the first
letter is shared, first use B′ on the right input. Apply the preceding
right-only calculation to the copy on the left. This gives `C → C → B`
under the remaining context. Use W there to identify the copies.
The variable case uses I. Abstraction already has the required closure.
This proves [NF.sound](Ticket/Sound.lean).

**From the four schemes back to normal proofs.** All four schemes have closed normal
proofs. To handle modus ponens it suffices to normalize a cut, an
application of two normal proofs using a right cover. Order cut types by
their number of nodes. If the function is neutral, just apply it. Otherwise
substitute the argument proof for the variable bound by the abstraction.

Here is the precise induction in [Normalize](Ticket/Normalize.lean).
Let the cut type be D and argument context be u. Within the body a context
can stay unchanged or change from `p ++ [D] ++ t` to `p ++ o` for a right
cover of o by t and u. A binder extends the prefix p. At an application
project this change to its two premises. While p is nonempty preserve its
assignments. At the replaced position give u to each side using that
position. A suffix position shared by u and t keeps all its old assignments
and gains those of u. If the replaced position is first, the right side
receives u. When o is nonempty, u contains its first position. This
reestablishes the right cover. If o is empty the empty cover suffices.
The full case analysis is `RMerge.replace`.

Induct on the body proof. Replacement at a variable gives the argument.
At a neutral proof the result remains neutral or becomes normal at a type
of size at most that of D. In the latter case, applying the result at
type `X → Y` needs a cut at X, which is strictly smaller than D. The result
type Y still satisfies the bound. This proves the invariant, including
under binders, and completes the outer induction. Take empty contexts for
modus ponens. Hence `Prov A` is equivalent to a closed normal proof of A.
Independently, label each axiom with its combinator and every modus ponens
with application. Erasing those labels is the inverse at the level of
existence. This proves `prov_iff_has`.

## 2. Readings of a forest

Fix the finite set S of subformulas of A. A neutral conclusion occurs on
the right spine of a used variable type, the types found by removing leading
arguments. It is therefore a subformula. Inverting abstraction introduces
only subformulas. Applying a neutral proof takes its argument type from the
function type. These facts give a finite list of rules at any goal and
ensure that the proof stays over S. See [Rules](Ticket/Rules.lean).

Use four forest constructors.

| Forest | Plain reading |
| --- | --- |
| Empty | The empty word |
| Leaf labelled D | The one-letter word D |
| Parallel pair | A cover by readings of the children |
| Application labelled D | A right cover by readings of the children |

A **flexible** reading uses the same clauses with one extra option. On
reaching an application labelled D, choose any application with label D
in its subtree, including itself. Read the chosen children flexibly and
take a right cover. A jump therefore stays at the same result type.
Plain readings are flexible. The forest language allows arbitrary finite
forests, including ones which never come from typed proofs.

**Replacement lemma.** A proof with n nodes has a forest that reads its
context plainly. Every flexible reading gives a proof of the same mode
and result type with at most n nodes in that reading's context.

For the induction, also record that every application occurrence in the
forest can justify its labelled neutral conclusion, given any compatible
flexible readings of its two children, within the same bound.
A variable supplies a leaf. At application join the two forests under a
new labelled node. The new root is justified by the two induction hypotheses
and application. Old nodes keep their justifications. This accounts for
all possible jumps. Changing mode adds one proof node.

At abstraction remove the first letter of the given plain reading.
At a leaf replace it by the empty forest. In a parallel pair recurse on
the children using that letter. At an application the right child must
use the letter. Recurse on it and on the left child if shared. Replace the
application by a parallel pair. The remaining projections form an ordinary
cover. Every flexible reading of the remainder lifts to one of the original
forest by restoring the letter with the same assignments. Retained
application occurrences keep their justifications. Discharging the
restored letter finishes the proof. See `discharge` and `NF.witness` in
[Forest](Ticket/Forest.lean).

## 3. A finite test for spare branches

Write `u ⊑ w` if u is a subsequence of w, with gaps allowed. A word
is **reduced** if consecutive letters differ. Write `Tests k w v` if
every reduced subsequence of w of length at most k occurs in v. Apply
the condition to the selected subsequence itself. In `aba` the test
`aba` counts, but the subsequence `aa` is excluded.

**Short-subsequence lemma.** Let the application labels of a forest
belong to a list with m entries. If it reads w plainly and
`Tests (m+1) w v`, it has a flexible reading on some subsequence of v.
Leaf labels need no restriction here. The number m is an upper bound.
In the termination proof we use the full subformula alphabet S,
even if some labels never occur.

Call this conclusion weak fitting. Its head-preserving form starts with
a plain reading `a :: w` and `Tests k (a :: w) (a :: v)`. It returns a
flexible reading `a :: u` with `u ⊑ v`. The tests include the shared head.
At any fixed k, weak fitting for every forest over the labels implies
head-preserving fitting by structural induction. In a parallel pair
select a side using the head, and in an application select the right
side. Fit that side preserving the head and the other side weakly into
`a :: v`. Take the union of the selected positions. The distinguished
side provides the first letter. Both children can use that position.

Now induct on m, and within that induction on the forest. The empty
forest is immediate and a leaf needs just one letter. For a parallel
pair fit both children and take the union. For an application labelled D,
choose a deepest occurrence of D. Its plain reading t is a subsequence
of w. Neither child has label D anywhere among its applications. For
empty t use the empty reading there. Otherwise write `t = a :: t'`.

Choose the first occurrence of a in v and write v' for the suffix after
it. Then `Tests m t (a :: v')` holds. A reduced test starting with a
already fits there, since no earlier position could supply its first
letter. A test starting with another letter, or the empty test, fits
inside t'. Prefixing it with a gives a reduced test of length at most
m+1, so it fits after the chosen a. This is the key to dropping tests
with adjacent repeats. Fit the chosen right child preserving the head
and the left one weakly, now with one application label removed. Take
their union and jump to the chosen occurrence of D. See `Tests.first`
and [reducedWeak](Ticket/Fit.lean). The [converse and sharp lower
bound](EXTENSIONS.md) explain exactly what this test captures.

For words over S the **profile** of w records its reduced subsequences
through length `|S| + 1`. There are only finitely many profiles and only
finitely many sets of them. Record, for a forest, the profiles of its
plain readings. If every profile of F is also recorded for G, each plain
word w of F admits a flexible reading of G on a subsequence of w.
Indeed, choose a plain reading of G with the profile of w and apply the
lemma. This conclusion supplies the spare branches in the next step.
Profiles are used only in the proof. The program does not enumerate them.
See [Parts](Ticket/Parts.lean).

## 4. Almost fullness

A relation is almost full if every infinite sequence has an earlier
element related to a later one. We do not assume transitivity. Put
`F ≼ G` when every plain reading of F is a flexible reading of G.

We use three facts proved here in [AF](Ticket/AF.lean) and
[Minimal](Ticket/Minimal.lean).

1. Almost-full relations are closed under intersection. In any infinite
   subsequence there is an entry related to infinitely many later ones.
   Otherwise, repeatedly advancing past all remaining matches for each
   chosen entry builds a bad sequence. Retain only the infinitely many
   later matches and repeat. The resulting subsequence is homogeneous
   for the first relation. Apply the second relation there.
2. Suppose a relation lifts along an immediate child in its right argument,
   and every child has smaller natural rank. If the relation fails to be
   almost full, there is a bad sequence on which the union of the immediate
   children is almost full. At each position choose a least-rank entry
   permitting a bad continuation. Each prefix of the resulting sequence is
   bad. If its children had a bad sequence, choose an entry whose parent
   index is least among all their chosen parent indices. Prepend the
   original prefix before that parent to the bad tail starting at the
   chosen child. A mixed match would lift to a match in the original
   sequence. We now have a smaller possible entry at that parent, a
   contradiction.
3. The subsequence embedding of an almost-full relation is almost full
   on finite lists. Apply step 2 with the tail as child. No entry of a bad
   sequence is empty. Intersect the relations on heads and tails to get
   a match, a contradiction. This proves the form of Higman's lemma used here.

**From roots to forests.** Flatten only parallel pairs and empty forests.
A forest becomes a list of rooted trees. Suppose ≼ is almost full on a
collection of roots. By step 3 and step 1, find an embedded pair of lists
whose sets of profiles are also ordered by inclusion. Every plain reading
of the earlier forest can be read by the matched roots of the later one
at the same positions. By section 3 the entire later forest has a flexible
reading using a subset of those positions. Use the latter reading only
for the unmatched roots. These roots may share positions already used.
The union still covers the required word exactly. The formal argument
`padSpan` uses associativity of covers.

**Roots.** For an application tree X, relax comparison to Y by allowing a
match to any application in Y with the root label of X. Require ≼ between
X and that application. For a leaf on the left allow all matches. When
the root labels and constructors agree the relaxed relation implies ≼,
by a flexible jump or identical leaves. This extra equality is a finite
test. The relaxed relation lifts from any root among the components of
either child to the whole tree. Rank trees by node count.

If it admitted a bad sequence, step 2 gives almost fullness on its
component children. Intersect with root-label equality to get ≼ there.
The preceding forest argument applies to the left and right forests of
the sequence. Intersect their comparisons with equality of root labels.
This gives a match already at the two roots, a contradiction. Hence ≼
is almost full on roots, then on all forests over S.
See [afForest](Ticket/Tree.lean).

## 5. Computing the branch test

Record every earlier goal on the branch. For a new goal with context w,
take the earlier contexts with the same mode and result type. Call this
list H. Allow the goal only when the result type belongs to S and some
forest over S reads w plainly and none of H flexibly. This test does not
assume access to an inhabitant.

First reject a word using a letter outside S. Next reject if any word
in H can be obtained from w by shortening runs of equal letters, leaving
at least one letter of every run. For example, `aabba` can become `aba`.
If these checks pass and w has at most `|S| + 1` letters, accept. Here
we count distinct labels in S. One chain with fresh labels at each gap
certifies this shortcut. See the [proof and its limit](EXTENSIONS.md).

For longer words, try the parallel forest of leaves spelling w. It
always reads w plainly. If it reads no forbidden word flexibly, accept.
Otherwise use the general finite table procedure.

Take all subsequences of w and of each word in H. On this finite domain
store the answers for plain and flexible reading, and for every D in S
whether an application labelled D anywhere below or at the root can
read the word using flexible readings of its children. Each answer is
Boolean. The table for a constructor depends only on its child tables.
Indeed all covers use subsequences, and the additional query is the
disjunction of a match at this node and answers from below it.

Start with no representatives. Generate the constants and apply every
binary constructor to known representatives. Return success if any
candidate separates the words. Otherwise add a representative for one
unseen table. Each addition strictly decreases the number of missing
Boolean tables. If none can be added, induction on forests shows every
table is represented, so failure is conclusive. See [Read](Ticket/Read.lean) and
[DecideForest](Ticket/DecideForest.lean).

## 6. Termination and correctness

**Termination.** An infinite allowed branch would supply one separating
forest at each position. Intersect ≼ with equality of mode and result type,
a finite test. At some earlier and later positions both comparisons hold.
The earlier plain context would then be a flexible reading of the later
forest, contrary to separation. If any history were inaccessible, repeatedly
choosing an inaccessible successor would give such a branch. This proves
well-foundedness of allowed extension in [Termination](Ticket/Termination.lean).
Each step has only finitely many rule choices and premises.

**Soundness.** If search returns true, one listed rule succeeded with
every premise true. Induction on the well-founded history relation
supplies their proofs. Reassemble the rule and close the root proof.

**Completeness.** Suppose the current goal has a proof of size n, and
every proof of any ancestor has size strictly greater than n. This is
vacuous at the root. Its forest from section 2 passes the test, since a
forbidden reading would give a proof of an ancestor of size at most n.
Choose a smallest proof of the current goal and expand its first rule.
Each premise has a proof smaller than *every* proof of the current goal
and smaller than every proof of every older goal. The induction hypothesis
applies to each premise with the extended history. Hence search succeeds.

Apply this to the normal proof from section 1. The result is
[Ticket.ticket_iff](Ticket/Search.lean). Negation and the combinator
equivalence give the other two statements. Nothing about the truth of
the four-scheme decision problem is assumed by the procedure.
