# Independent Lean review of the baseline

This review covers the [original decision checkpoint](https://github.com/mhenglein/TLCA-2-ticket-entailment/commit/04540ecee6c2f8ad5d10b192b757a22310ac6129).
See the [follow-up review](extensions.md) for the revised algorithm.

13 December 2026. A separate Codex reviewer rebuilt the proof modules
in a private output directory, with warnings treated as errors. The
reviewer ran Lean's kernel checker on `Ticket.Search` and
`Ticket.Examples`, inspected the dependencies and checked the current
recursion and finite-table search. This is an internal review.

## Findings and responses

- The reviewer found no missing proof, custom axiom or trust bypass.
  The main results use only `propext`, `Classical.choice` and
  `Quot.sound`. The [full inventory](../checks/axioms.txt) also covers
  the positive certificate and the individual normalization lemmas.
- In [DecideForest](../Ticket/DecideForest.lean) searching the reversed
  list of representatives preserves candidate membership. Testing
  candidates before adding a new table returns a verified witness.
  The final well-founded recursion in [Search](../Ticket/Search.lean)
  compiled and replayed.
- Two evaluations exceeded the reviewer's 30-second limit, one for
  `((a → b) → b) → a → b` and one for Fitelson's Z. Neither run
  provides a Boolean answer. The positive result for Z follows from
  a separate Hilbert derivation and completeness. The
  [verification record](../STATE.md) distinguishes that theorem from
  the short runtime examples.

The reviewer reported no unresolved correctness issue. The main build
also checked the module manifest and replayed the combined standalone
file from an empty environment.
