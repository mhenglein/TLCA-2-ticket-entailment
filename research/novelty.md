# What may be new, and what remains open

13 December 2026 · [Paper](../paper/ticket-entailment.pdf) · [Verified statements](../STATE.md)

The strongest mathematical candidate is the order-two complexity argument on pages 17–18. The strongest completely checked results are the order-two versus order-three boundary and the typed lower bound on short tests. We found no exact earlier statement for those results in this search. That does not establish priority.

| Finding | Assessment |
| --- | --- |
| [Decision procedure](../Ticket/Search.lean) | A Lean verification of a known theorem. The proof develops a variant of Padovani's method. |
| [Transfer](../Ticket/Transfer.lean) and [typed sharpness](../Ticket/TypedWitness.lean) | The equivalence between reduced tests and uniform transfer, and the realizable obstruction for every label count, are candidates for distinct mathematics. The order-two examples sharpen our earlier order-three construction. |
| [Regularity](../Ticket/Boundary.lean) and [finite constraints](../Ticket/Intersection.lean) | A fixed target can have a nonregular language even though all regular intersection questions are decidable. This holds for the particular projection defined in [Shapes](../Ticket/Shapes.lean). |
| [Finiteness](../Ticket/Inhabitants.lean) and [height](../Ticket/Height.lean) | The explicit polynomial height window avoids reasoning via the much larger set of states of the recognizer. The same decision works for terms with distinct bound positions. |
| [Smallest proofs](../Ticket/Minimum.lean), [iterator](../Ticket/Family.lean) and [timings](benchmarks.md) | Verified implementation, example and measurements. Little basis for a separate priority claim. |

## Prior decisions and verification

[TLCA Problem 2](https://tlca.di.unito.it/opltlca/opltlcasu9.html) concerns pure implication with B, B′, I, W and modus ponens. [Vincent Padovani, Theorem 6.1](https://arxiv.org/pdf/1106.1875v6#page=33) gives a decision proof. [Katalin Bimbó and J. Michael Dunn](https://doi.org/10.2178/jsl.7801150) proposed an independent sequent procedure. [Jeremy Dawson and Rajeev Goré, §5 and Figure 4](https://users.cecs.anu.edu.au/~jeremy/pubs/ticket/final/final-ticket.pdf) isolated a missing justification for Lemma 11 in the latter argument.

[Branden Fitelson's companion paper and Isabelle/HOL archive, v3, 11 December 2026](https://doi.org/10.5281/zenodo.25103088) give a counterexample for a specified synchronized reconstruction and a repaired procedure. See Theorems 3.1 and 5.5. The repair compares proofs with matching information about a distinguished hypothesis. This is a useful precedent for finite annotations. The failure concerns that reconstruction. Padovani's decision theorem stands independently. I inspected the archive and the reported statements, without replaying Isabelle. [Detailed comparison](sources.md).

## The exact difference from Padovani

Write `u ⊑ v` when deleting zero or more positions from v gives u. A reduced word has unequal adjacent letters. Fix a set T of m application labels. Leaf letters are unrestricted. A plain reading uses all branches. A flexible reading may jump down from an application to another with the same result label. [The Lean theorem](../Ticket/Transfer.lean) says the following two conditions are equivalent.

1. Every forest over T reading w plainly has some flexible reading u with `u ⊑ v`.
2. Every reduced subsequence of w of length at most m+1 occurs in v.

The quantifiers matter. The comparison is between **two words**, uniformly over all such forests. The matching reading may use only part of v. A single leaf for a can fit inside aa but cannot read aa exactly.

| In [Padovani, arXiv v6](https://arxiv.org/pdf/1106.1875v6) | In this project |
| --- | --- |
| Definitions 2.11–2.13, p. 14 | A squeeze is his iterated adjacent contraction. Reversing the words moves his final right-hand position to our first position. |
| Definition 3.6 and Lemma 3.7, p. 20 | Replacing a subtree by a same-label descendant underlies the flexible reading and its size guarantee. |
| Lemmas 4.11–4.12, p. 26 | Horizontal compression preserves short **whole extractions** up to a chosen width. Here the length bounds **tests on two words**. |
| Definition 5.1 and Lemmas 5.7–5.10, pp. 27–31 | His relation compares two blueprints. His follower lemma bounds compressed tree depth by a triangular number in the label count. The deepest-occurrence step and retention of one endpoint are close to our sufficiency argument. The converse here forces any missing test by a chain with distinct labels. |

A useful direct comparison works on forests corresponding to Padovani's blueprints, with nonempty children of application nodes. Flatten parallel groups and reverse the extracted words. Expand each shared position into consecutive copies to get a shuffle before contraction. Conversely, in a contracted shuffle, a block may contain several copies from one child. Contract the corresponding adjacent copies inside that child first. The resulting block uses each participating child once, exactly a cover. At an application the argument still participates in the distinguished endpoint. A same-label jump selects the root that survives vertical compression. Recurse inside its children. This explains the overlap. A full Lean translation would also have to specify the allowed empty components and the treatment of tree addresses.

The bounds measure different things. The project has no quadratic-to-linear running-time result. [The short test](../paper/ticket-entailment.pdf#page=7) works for arbitrary forbidden words through source length m+1. With a shared alphabet of size m ≥ 2, it can fail at m+2. For arbitrary source length the reduced tests give an exact answer for families containing every subsequence of each forbidden word. Applying that answer to an arbitrary exact list could incorrectly reject a valid separator.

## The word combinatorics already existed

- [Klíma and Polák, §3(i) and Proposition 5.9](https://www.numdam.org/item/ITA_2008__42_3_583_0.pdf#page=5) use exactly the pattern languages with consecutive selected letters different. [Fleischer and Kufleitner](https://doi.org/10.4230/LIPIcs.MFCS.2018.62) discuss Simon's congruence, which compares all subsequences through a length bound in both directions.
- [Day, Fleischmann, Manea and Nowotka, Theorem 4 and Proposition 5](https://arxiv.org/pdf/1904.09125#page=8) treat binary words formed by choosing `ab` or `ba` in each of m blocks. Their example even uses `baabba`. [Fazekas, Huang and Mercaș, Corollary 2.2](https://doi.org/10.4204/EPTCS.451.10) state the shortest universal binary word characterization.
- [Kosche, Koß, Manea and Siemer, Theorem 3.4 and p. 205](https://fi.episciences.org/12396/pdf#page=7) study shortest absent subsequences and alternating forward and reverse permutations. Their extremal discussion there assumes an even alphabet size of at least four. The binary claim has direct support in Day et al.

One simplification follows. Let `inflateₖ(v)` replace each position by k copies, and `red(t)` collapse equal runs to single letters. For `|t| ≤ k`, we have `t ⊑ inflateₖ(v)` exactly when `red(t) ⊑ v`. Different consecutive letters require different original positions. In reverse, each run fits in one block. Therefore `Tests k w v` is just one-way inclusion of ordinary subsequences through k from w into `inflateₖ(v)`. This observation concerns the tests only. Exact proof contexts keep multiplicities.

## What the monitor adds

[Schubert, Dekkers and Barendregt, Theorems 10 and 15](https://doi.org/10.4230/LIPIcs.CSL.2015.128) use machines with variable registers for simply typed normal inhabitants and prove intersection closure. [Alves and Broda](https://doi.org/10.4230/LIPIcs.FSCD.2018.5) study generation and counting with grammars. [Dudenhefner et al.](https://doi.org/10.4230/LIPIcs.TYPES.2023.2) discuss regular tree languages for finite combinatory logic and decidable predicate constraints for another type system. These works use different proof objects. A finite list of ticket combinator schemes permits unbounded type instantiation.

Here [the machine](../Ticket/Machine.lean) sees the rule, its types and ordered child states. It cannot inspect binder identity, sharing or the context. The crucial step marks an application by its result type **and** output state so a jump preserves both. For a fixed input the subformula property gives a finite alphabet of observed rule labels. The decision theorem therefore tests whether the language of valid proof shapes meets any given regular tree language on those labels. Complementing the accepting states also decides whether every valid proof passes. A smallest counterexample is available whenever the answer is no.

Minimum search alone has a short abstract justification. Decide existence first, then enumerate finite proof trees by increasing size until a witness appears. [Padovani, Lemmas 3.9 and 5.15](https://arxiv.org/pdf/1106.1875v6#page=33) already gives compactness and effective enumeration. [Larchey-Wendling](https://ticamore.logic.at/publications/Larchey-Wendling2020_Article_ConstructiveDecisionViaRedunda.pdf#page=14) develops everywhere-minimal proofs by height. [Bimbó and Dunn, §6](https://doi.org/10.1007/s11787-014-0099-z) extract witnesses and discuss the iterator type. Our metric counts four normal rules, including the change of mode. The formula 3 at threshold zero and 3b+4 for positive b concerns that metric only. The checker certifies validity and size. Optimality comes from the search proof.

## Scope of the low-order results

The target fixes the type alphabet. The number of live positions in proofs is a separate issue. With order at most two the positions fit into the list of outer domains. At order three the [counterexample](../Ticket/Nonregular.lean) can require arbitrarily many fresh variables of the very same type. A recognizer that erases their identities must still detect whether the leaves suffice.

[Asada et al., Definition 4.1](https://arxiv.org/pdf/1801.03886#page=39) bound order, internal arity and variable names in their regular grammar. [Moreau and Nguyễn](https://arxiv.org/abs/2308.00198) study a different notion of regularity via finite semantics. [Broda et al.](https://doi.org/10.1016/S0304-3975(04)00091-X) study the 1-unary fragment. As [Padovani explains on page 2](https://arxiv.org/pdf/1106.1875v6#page=2), this bounds the arity of maximal negative subformulas. The order-two result permits unbounded arity at those positions.

The interesting complexity question here involves a **varying** target, encoded explicitly. For an order-two target, the search may have exponentially many contexts. The paper avoids listing them in an NP certificate. One retained occurrence per binder covers all mandatory positions. At unmarked siblings, the maximum position is enough to preserve the order condition. The [position lemma](../Ticket/Positions.lean) allows repeated types and sharing. A polynomial-size table certifies which unmarked siblings can exist. The full upper bound remains a paper proof.

The matching hardness argument uses two variables of each clause type. An older argument of a forced head prevents one part of the term from using the newer copy. The rest of the term must choose literal signs that use all newer copies. The input uses polynomially many distinct atoms. No fixed-alphabet lower bound follows. The order-two reduction also gives hardness without an order restriction. The upper bound depends on the restriction.

[Gabbay and Olivetti, introduction](https://www.doc.ic.ac.uk/rr2000/DTR97-12.pdf#page=13) describe a procedure for a Horn fragment involving relevant conjunction and implication. [Schmitz, page 15](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/Schmitz-jsl15.pdf#page=15) distinguishes the complexity question for ticket entailment from his 2-EXPTIME result for implicational relevance logic. Further searches for Horn, order two, lower bounds, NP-hardness, finiteness, BB′IW and hereditarily right-maximal inhabitants did not locate the same classification. Bibliographies, inaccessible texts and later work may still hide an overlap.

## What did not work and what to pursue

1. **Finish the complexity verification.** Formalize the table with marked paths and the reduction. Begin with a checked translation of 3-CNF into the displayed arrow formula. Include the polynomial encoding cost. The [test](../scripts/check_reduction.py) independently enumerates small cases, using exact sets of positions. It supplies evidence only.
2. **Above order two, find a certificate of unbounded growth.** The [node test](../Ticket/Finiteness.lean) confirms any genuine bound and thus recognizes finite languages eventually. It need never halt on an infinite one. Repeating a type along a path does not guarantee that the contexts agree. The [quadratic argument](../Ticket/Height.lean) needs decreasing position sets, which can fail when fresh binders occur inside argument subtrees. Failure of finite-state recognition by itself gives no undecidability result.
3. **Test transfer against real histories.** The typed lower bound constrains the surviving labels at one sequent. The larger alphabet of a whole input and the pairs of contexts actually reached on one retained branch require further analysis. Finding all missing tests by direct enumeration is also unnecessary in principle. A candidate search tracks the next positions in the two words and the most recent chosen letter, using earliest matches. A checked implementation and comparison with saturation are outstanding.

**A useful failed shortcut.** Replacing the exact list of forbidden words by its closure under subsequences changes the problem. A single leaf reading `a` fits inside `aa` and cannot read `aa` exactly. This is why the exact characterization for downward-closed families does not replace the general separator algorithm. Counting only distinct labels already follows from the fitting theorem.

**Earlier typed construction.** Another way to realize the obstruction uses functional letters `p → p` and `p → p → p`, an alternating chain and a new atom binder. A padding variable acts directly on the accumulated argument, optionally taking the fresh atom first. Closing raises order to three. Giving each padding atom a separate older helper instead reuses a result label and lowers the order to two. The latter construction is the checked version on main.

## Evidence and limits

The [search inventory](search-ids.tsv) lists 152 distinct OpenAlex records screened by title. This is a discovery log, including unrelated matches, preprints and published versions. Only selected papers were read in detail. I checked the closest statements in the linked texts. Bibliographic indexing and searches cannot certify priority.

- OpenAlex search for `"ticket entailment"`, `"hereditarily right-maximal"` and `"BB′IW" AND "inhabitation"` returned 110, 9 and 5 records, respectively, covering 115 distinct IDs.
- Forward citations from 13 seeds returned 58 distinct IDs. Of these, 21 also appeared in the phrase searches. All returned result sets fit on one page at 200 per page. Padovani's arXiv and journal lookups resolved to the same ID. The work records for Padovani, Bimbó–Dunn and their extraction paper reported 13, 23 and 3 citations. The citing-work queries yielded 11, 21 and 2.
- I checked Crossref's top 40 title matches for each of three related queries, using title filters for relevance. Zenodo's ticket and right-maximal searches each returned the same current Fitelson deposit, version 3. DBLP's API did not return usable JSON. I also searched web and preprint sources for proof grammars, constraints, finiteness, nonregularity, shortest absent subsequences and later results.
- GitHub repository search returned two hits for the ticket phrase, including this project, and none for the right-maximal phrase or BBIW with Lean. GitHub code search restricted to Lean gave zero hits for `"ticket entailment"`, `TicketEntailment`, `"hereditarily right-maximal"` and `"BB′IW"`. BBIW and Padovani each returned two unrelated paths. The phrase search missed this project's own Lean code. This is weak negative evidence.

Each forward query used the OpenAlex works endpoint with filter `cites:ID`. The inventory labels use the prefix `forward-` followed by the key below.

| Key | OpenAlex ID | Seed | Returned |
| --- | --- | --- | ---: |
| pad | W2060988679 | Padovani | 11 |
| bd | W2156168582 | Bimbó and Dunn, decision | 21 |
| dg | W2752354736 | Dawson and Goré | 4 |
| extract | W2135096857 | Bimbó and Dunn, extraction | 2 |
| F | W7247652925 | Fitelson, original indexed record | 0 |
| bb | W2161429818 | Broda et al., BB′IW fragment | 4 |
| ifree | W1969075264 | Bimbó, I-free right-maximal terms | 5 |
| PW | W1975531498 | A lambda proof of the P-W theorem | 2 |
| PWi | W2579272254 | The proofs of α → α in P–W | 3 |
| formula | W247023568 | Formula trees and game semantics | 5 |
| lit | W2102559399 | Literally idempotent languages | 4 |
| sas | W3198339414 | Absent subsequences in words | 13 |
| fcl | W7223737180 | Finite combinatory logic with predicates | 3 |
