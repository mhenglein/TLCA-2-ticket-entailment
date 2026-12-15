# Test repeated letters on acyclic operation graphs

15 December 2026 · [Issue 2](https://github.com/mhenglein/TLCA-2-ticket-entailment/issues/2) · [Source](research/fixed-alphabet/copies.md)

Main reference [c16fde3](https://github.com/mhenglein/TLCA-2-ticket-entailment/commit/c16fde31644bd29965215210dfadf14b789e0ed0) at `c16fde31644bd29965215210dfadf14b789e0ed0`. Extends [the previous draft](https://github.com/mhenglein/TLCA-2-ticket-entailment/commit/e5409bb8013f42def214e978928363bce44517c2). Research tracked through `db86778a0bb83dab3daa6d448a7f00e27fad58a9`.

The proposed order-three upper bound now allows repeated letters in the restricted four-type argument when the operation graphs are acyclic. The paths, three, clock, gaps and waiting transcripts matched. The extension is under review. The earlier Lean checks do not cover the complexity argument.

## Additional work in progress

The [ordered reading argument](research/fixed-alphabet/ordered.md) and its [finite controls](research/fixed-alphabet/ordered.txt) were preserved separately from the last committed worker revision. The transcript matched, including 1,384 scripts and 9,000 support comparisons. Independent review is pending. The finite tests do not establish the recursion bounds or a complexity theorem.

## Next test

In cyclic histories test the case where a slot must return to a specific type. Check that a payment leaves the required return path available.

Can a bounded supply of persistent workers handle a service path that returns to the same type? Both the unrestricted four-type case and fixed-alphabet hardness remain open.

Keep this resumption note off main. Use the current main revision when reviewing any further result.
