# Test the two-letter complexity bound and the layer restriction

15 December 2026 · [Issue 2](https://github.com/mhenglein/TLCA-2-ticket-entailment/issues/2) · [Research note](research/fixed-alphabet/paths.md)

Main reference [c16fde3](https://github.com/mhenglein/TLCA-2-ticket-entailment/commit/c16fde31644bd29965215210dfadf14b789e0ed0) at `c16fde31644bd29965215210dfadf14b789e0ed0`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-2-ticket-entailment/commit/42c6b50443679ed9e7ce9572646fd982a4fa8758) with research tracked through `ed7e07e50eb0117cf796a61bd0c8cf42b1e0defc`.

The notes propose an EXPTIME upper bound for the binary order-three problem, including finiteness and infinitude in loops.md. Both finite control transcripts matched. The project rebuild, eight added axiom checks and module and fresh standalone replays passed for Inner.lean. These cover the layer restrictions only. The full complexity argument needs separate review.

## Next test

Check whether a single optional label suffices to control the three-letter estimate in dimension.md. Hardness for a fixed alphabet remains open.

Keep draft notes off main. Integrate reviewed results separately.
