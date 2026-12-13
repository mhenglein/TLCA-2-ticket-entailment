# Sources and choice of proof

Checked on 13 December 2026. The research question is the decision problem
for the arrow-only logic. The theorem was known before this project.
The contribution here is a Lean verification and a variant of the proof.
I make no priority claim for the variant or for a Lean formalization.

## Exact target

[TLCA Problem 2](https://tlca.di.unito.it/opltlca/opltlcasu9.html), submitted
by Roger Hindley and attributed there to Robert Meyer, flags the problem
as solved. Its formula language, four schemes and modus ponens appear
in [Core](../Ticket/Core.lean). The alternate reading is simple-type
inhabitation by application of the four combinators. [Sound](../Ticket/Sound.lean)
checks both translations at the level of existence. In particular B′ has
type `(A → B) → (B → C) → A → C`. Reordering those two premises would
change the question. The program takes any finite arrow formula, with
natural numbers as atom names. There are no other connectives or truth
constants. The proof makes no claim for full propositional ticket entailment.

## Comparison

| Route | Search and termination | What matters for completeness |
| --- | --- | --- |
| Bimbó and Dunn, 2013 | Move from ordered antecedent trees to finite multiset proof search with contraction built into the left rule. Try to reconstruct ordered proofs. | A negative answer requires that at least one recoverable proof survives pruning whenever the input is a theorem. |
| Padovani, 2013 | Use normal hereditarily right-maximal terms. Bound the search by compact labelled trees, using Higman's lemma, Melliès' form of Kruskal's theorem and König's lemma. | Smaller inhabitants are available when a later compressed blueprint can read an earlier context. A minimum inhabitant avoids these repetitions. |
| Fitelson, December 2026 | Refine the multiset test by an annotation at each node. Compare nodes only for matching annotations. | Preserve the distinguished hypothesis when shortening. Establish a clean reconstruction for a surviving proof at the exact root. |
| This Lean development | Search normal sequents on exact ordered lists. Decide an ancestor test by finite tables. Prove termination from almost fullness of a relation on forests. | Every minimum proof passes. The same relation gives flexible readings that can be turned into actual proofs without increasing size. |

### The sequent route and its repair

Katalin Bimbó and J. Michael Dunn describe their reduction in
[On the decidability of implicational ticket entailment](https://doi.org/10.2178/jsl.7801150),
*Journal of Symbolic Logic* 78 (2013), 214-236. Their earlier
[consecution calculi](https://doi.org/10.1215/00294527-1722719) underlie
the reduction. I checked the argument in
[Dunn's public copy of the article](https://www.researchgate.net/publication/236620990_On_the_decidability_of_implicational_ticket_entailment).
On pp. 215-216 the authors report independent work on the problem.

- Definition 3 and Lemma 4 on pp. 220-222 flatten an ordered proof.
  This forgets grouping and order and can replace contraction on a
  whole structure by several contractions on formulas.
- Section 3.1 starts reconstruction from **irredundant** bracket proofs.
  It restores the contractions implicit in each left implication step.
  Section 3.2 removes uses of the axiom with empty antecedent and
  conclusion t. Pages 227-229 describe rebuilding ordered proofs,
  including the partition of a block of consecutive contractions.
- Lemma 11 on p. 231 requires one ticket proof somewhere in the union
  of all these reconstructions for a ticket theorem. Its proof points
  to the choices of arrangement and contraction at each step. Section 4
  uses the existence claim to justify rejection when every reconstructed
  proof needs one of two extra rules. The local choices concern the steps
  of a retained proof. The remaining question is why at least one
  retained proof has suitable steps in the first place.

Jeremy E. Dawson and Rajeev Goré,
[Issues in Machine-checking the Decidability of Implicational Ticket Entailment](https://users.cecs.anu.edu.au/~jeremy/pubs/ticket/final/final-ticket.pdf),
TABLEAUX 2017, [published version](https://doi.org/10.1007/978-3-319-66902-1_21).
Sections 3 and 4 verify supporting calculus results in Isabelle/HOL.
Their conclusion reports success on Bimbó and Dunn's Lemmas 8-10, with
9 depending on 10. Section 5, Figure 4, step 12 identifies a further
obligation for Lemma 11. The passage to an irredundant proof can delete
subproofs and move contractions relative to left implication. Searching
all rearrangements of the surviving proof does not establish that it
retains a ticket derivation. The strong identity proposed as Assertion 2
is one possible sufficient condition. Recovering some clean proof would
suffice. Their [Isabelle instructions](https://users.cecs.anu.edu.au/~jeremy/isabelle/2005/bimbo-dunn/ticket-instructions.html)
document the original toolchain. The report leaves a step in this
argument open. It supplies no negative result about decidability itself.

Dominique Larchey-Wendling discussed the issue as further work in §6 of
[Constructive Decision via Redundancy-Free Proof-Search](https://doi.org/10.1007/s10817-020-09555-y)
([author manuscript](https://www.loria.fr/~larchey/papers/JAR-2019.pdf)).
His mechanization of related proof search should not be attributed the
ticket theorem on this evidence.

Branden Fitelson, [Episode 7 and companion paper, version 3](https://doi.org/10.5281/zenodo.25103088),
dated 11 December 2026. I retrieved the PDFs and archive via the Zenodo
API, verified their deposited checksums and examined the paper,
certificate, theory statements and audit description. The web index did
not surface this record in the first searches. A forward-citation search
for the Dawson and Goré paper did. The archive is in Isabelle/HOL.
Its verification reports are the author's. I did not rebuild Isabelle.

- Definition 2.1 fixes synchronized reconstruction. It specifies how
  logical steps and ordinary contractions correspond, including choices
  about auxiliary units and when rearrangements can occur.
- Theorem 3.1 supplies an order-six theorem Z. On this reading, no
  irredundant bracket proof of the required root can reconstruct a clean
  proof. The proof forces two comparisons. Avoiding the first uses the
  available unit difference, leaving the second repetition unavoidable.
  This is stronger than failure to recover one particular original proof.
  The counterexample concerns the specified relation. The historical
  Isabelle constant for reconstruction was uninterpreted.
- Definition 4.7 distinguishes a quiet producer from one with a designated
  top hypothesis, recording the type of that hypothesis. Lemma 4.8
  restricts shortening to equal kinds. Corollary 4.11 obtains a surviving
  proof and clean lift. Theorem 5.5 gives the repaired decision result.
  The finite palette lets a branch argument pass to one recurring kind.
- Section 6 and the archive distinguish eight assumptions preserved in a
  historical session from the dependencies of the repaired proof.
  The checked statement in `Repair_Decision.thy` has premise
  `pordinary A` and conclusion `decide_ticket A ↔ ticket_H A`.
  The archive separately states `Z_counterexample` in `CE_Main.thy`.
  These are reports about prior work. This project imports none of it.

The [Lean example](../Ticket/Examples.lean) replays the positive side
of the certificate. For distinct atoms a, c, d set

```text
K = c → c
S = K → d
R = S → (S → d) → d
Z = K → (R → a) → ((K → a) → a) → a
```

Each use of a certificate line is an independent type instance.
`Examples.provZ` proves the formula by 12 applications of modus ponens
in the shared derivation. `Examples.acceptZ` then proves the answer
from completeness. [Bench.lean](../Bench.lean) also evaluates the
Boolean program on Z independently of this certificate. See the
[measurements](../STATE.md). The negative reconstruction result is
outside the Lean formalization.

### The selected route

Vincent Padovani, [Ticket Entailment is decidable](https://arxiv.org/abs/1106.1875v6),
[2013 publication](https://doi.org/10.1017/S0960129512000412).
References here use the numbering in arXiv v6. Padovani credits the
earlier work of Trigg, Hindley and Bunder, Bunder, and Broda, Damas,
Finger and Silva e Silva on combinatory abstraction and restricted
inhabitation. His Definition 1.1 and Lemmas 1.5-1.10 motivate the
exact-context calculus. Sections 2 and 3 supply the stable part,
extraction and shortening ideas. Sections 4 and 5 supply compact shadows,
horizontal compression, residuals and the almost-full relation of
Definition 5.1. The key finiteness statements are Lemmas 5.14-5.15.
Theorem 6.1 proves decidability.

This route connects both directions directly to the four Hilbert schemes.
It needs no interpretation of reconstruction and no transfer of an
Isabelle development. [The proof](../paper/ticket-entailment.pdf) uses hereditary substitution
on sequents, a derivative of a forest for discharge, a short-subsequence
fitting lemma and finite tables for the actual test. It proves the
required tree comparison by a minimum bad sequence argument. These are
implementation and proof choices. The formal result covers the original
domain. It does not assert decidability of a larger logic or verify every
intermediate lemma in any of the papers.

## Context for the extensions

**Shortest proofs and extraction.** Padovani's [introduction and §§3–5](https://arxiv.org/abs/1106.1875v6)
already use minimal normal inhabitants and prove that minimal inhabitants
are compact. Bimbó and Dunn's [2014 paper on extracting BB′IW inhabitants](https://doi.org/10.1007/s11787-014-0099-z)
gives an extraction algorithm starting from a sequent proof. Section 6,
p. 161 of the [author copy](https://www.researchgate.net/publication/263162391_Extracting_BB%27IW_Inhabitants_of_Sinple_Types_from_Proofs_in_the_Sequent_Calculus_LT-t_of_Implicational_Ticket_Entailment)
already discusses multiple inhabitants of `(A → A) → A → A`, including
I and W(B′BI). The example type and the idea of extracting witnesses
are established. Here the input is a formula, with an optional finite
machine. The output minimizes a specified count of normal sequent rules,
including mode changes. The Lean theorem for the example gives that
minimum as a function of an application threshold.

**Subsequences.** Lukas Fleischer and Manfred Kufleitner describe
[Simon's congruence](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2018.62)
using equality of all scattered subwords through a given length.
Ondřej Klíma and Libor Polák study [literally idempotent languages](https://numdam.org/articles/10.1051/ita%3A2008020/),
which are invariant under replacing two adjacent copies of a letter by
one. These give useful comparisons. In the Lean proof `Tests` compares
reduced subsequences in one direction. The transfer theorem characterizes
it by flexible readings on subwords. Acceptance of an exact context is
sensitive to multiplicity. Only the direction from longer runs to shorter
ones is automatic. The binary lower bound even gives equality for
Simon's full tests at the smaller cutoff.

**Finite machines.** Andrej Dudenhefner, Christoph Stahl, Constantin
Chaumet, Felix Laarmann and Jakob Rehof discuss regular tree languages
and richer predicate constraints in [Finite Combinatory Logic with Predicates](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.TYPES.2023.2).
Their calculus has different typing rules. A finite product with a
tree automaton is an established technique. The point requiring a proof
here is that changing a ticket context during shortening still leaves
the requested machine state available. The [proof](../paper/ticket-entailment.pdf#page=9)
covers exactly the rule observations defined by `Monitor`.

I searched for work on ticket and HRM inhabitation with automata,
regular constraints, shortest proofs and bounded subsequences, and
checked the sources above. This was a targeted search. The extensions
are additional statements verified in this project. I have no basis
for claiming first publication or a first formalization.

## Search record and limits

I checked the named sources, searches for the theorem, Lemma 11, HRM
inhabitation, BBIW, Lean, Isabelle and later responses, and citation links.
The OpenAlex citing-work queries returned 4 records for Dawson and Goré,
21 for Bimbó and Dunn and 11 for Padovani. The latter two paper records
showed 23 and 13 citations respectively. Those totals need not agree with
the searchable citing records. I used the links for discovery. The Zenodo
search for ticket entailment returned the Fitelson archive. Its 138 ZIP
entries included no Lean source file.

Public GitHub code searches for the exact phrase and `TicketEntailment`
restricted to Lean returned zero hits. The extension-based exact phrase query also returned zero.
After an initial rate limit I checked both pages of 20 right-maximal
hits and the two hits each for BBIW and Padovani. The returned paths
and excerpts did not identify an implementation of this result. I found
no exact Lean proof to pin and replay. This bounded search provides no
exclusivity or priority guarantee.

## Local reading copies

The untracked `sources/` directory is optional and excluded from the
reproduction archive. No paper or archive is needed at build time.
SHA-256 digests identify the copies examined.

| Copy | SHA-256 |
| --- | --- |
| Padovani v6 | `d145077de5ca702c3cdd7bfd7a0b4ed7f340d0ba18a75e706f9be126fcaf6a8d` |
| Dawson and Goré author PDF | `34853b2695d992a8a688bb98de8ff69a1c53e4edc9da9e0cf55396d458176317` |
| Fitelson companion | `c528b6db64c8d230e3e3f0fd345b8542ece6e636617faa50609aa77c5790b240` |
| Fitelson episode | `72692a0d5621815fa298aa7f56e367184f1a9242be55d16e0522e3906be67ac6` |
| Fitelson verification archive | `2d647367dfa48a7270e025e69efa26061e1a89321f1882da4eaf1c8147d9df7d` |
