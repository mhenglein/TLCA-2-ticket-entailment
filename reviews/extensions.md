# Review of the extensions

Two separate internal Codex reviewers checked the extensions on
13 December 2026. They reported no unresolved proof or elaboration
error. These were internal reviews. There has been no external peer
review.

## Mathematical review

The reviewer checked the [supplement](https://github.com/mhenglein/TLCA-2-ticket-entailment/blob/123efd40060c7df475804be02db4725c14004b09/EXTENSIONS.md) and compared
the claims to their formal statements. The review covered both length
bounds, the converse to fitting, separation against families closed
under subsequences, minimum certificates, preservation of machine
states, and the lower and upper bounds for every threshold.

Three details were checked in particular.

- [Transfer](../Ticket/Transfer.lean) restricts application labels to
  a list of distinct types. Its leaf alphabet is free. The theorem for
  a forbidden family additionally requires the requested word to lie
  in the given alphabet.
- [Sharp](../Ticket/Sharp.lean) gives equality through length m even
  for the full profiles. The actual test in [Fit](../Ticket/Fit.lean)
  keeps just the reduced subsequences.
- An arbitrary arrow ending in an atom can look like a marked type.
  The reviewer asked for a clearer explanation. The supplement now
  identifies the invariant. A marked root and the rules in
  [Transitions](../Ticket/Transitions.lean) give marked premises at
  every reachable step. The raw decoder alone cannot enforce that.

The minimum in this review counts rules of the exact normal proof
calculus, including changes of mode.

## Lean review

A different reviewer rebuilt the modules in a separate output directory
with warnings treated as errors and ran kernel replays. The reviewer
checked the dependency chain from rule inversion through the minimum
bound, state-preserving replacement, acceptance on ordinary certificates
and recovery of unrestricted provability when all states are final.
The reviewer reported no extra assumption, admitted proof or unchecked
implementation. The reviewer also checked the additional bounds in
[Sharp](../Ticket/Sharp.lean) and the exact minimum in
[Family](../Ticket/Family.lean).

In the reviewer's runs with the short-context shortcut, Z took
32,088 ms before changing the enumeration order and 6 ms afterwards.
The reviewer checked that the change in [Merge](../Ticket/Merge.lean)
preserves membership, replayed the revised proof, and reran the runtime
checks. I compared the revised reviewer's 50 axiom answers and all 33
runtime checks byte for byte with the final clean build. The final
source files match all 36 recorded input hashes. See the [verification
record](../STATE.md) for the main measurements and their limits.

## Paper review

The mathematical reviewer also checked the [paper](https://github.com/mhenglein/TLCA-2-ticket-entailment/blob/123efd40060c7df475804be02db4725c14004b09/paper/ticket-entailment.tex).
I clarified that the later record need only contain the earlier one,
specified the common alphabet for the corollary to Theorem 3 and defined
the certificate node count explicitly before Theorem 4. These wording
changes leave every formal statement unchanged.
