# Independent mathematical review of the baseline

This review covers the [original decision checkpoint](https://github.com/mhenglein/TLCA-2-ticket-entailment/commit/04540ecee6c2f8ad5d10b192b757a22310ac6129).
See the [follow-up review](extensions.md) for the revised algorithm.

13 December 2026. A separate read-only Codex reviewer inspected the
argument, the Lean sources and the write-up. This was an internal
review. The reviewer did not run the build.

The reviewer found no inconsistency in the projection of a substitution
through a cover, the decrease of the newly exposed cut, the short-word
lemma, the passage from roots to forests, or the final argument using
minimum proof size. The reviewer also examined the quantifiers in the
infinite-branch argument. Each chosen forest excludes all matching
ancestors on its branch, including the earlier context supplied by
almost fullness.

## Findings and responses

- The proof strategy differs from a line-by-line translation of Padovani.
  The introduction and source comparison describe the differences.
- The Lean proof replays the positive certificate for Z. The counterexample
  to synchronized reconstruction and the repair are credited to Fitelson
  and their reported Isabelle verification is kept separate.
- The source comparison was missing when first reviewed. It is now
  [available here](../research/sources.md), with the Dawson and Goré
  objection and both later sources.
- The alphabet size in the fitting lemma is an upper bound. Section 3
  now states explicitly that the proof applies the lemma with the full
  subformula list.
- The executable search has a classical termination proof. This is stated
  in the README and verification record.
