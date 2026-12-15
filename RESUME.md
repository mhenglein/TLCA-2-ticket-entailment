# Test the two-letter complexity bound and the layer restriction

15 December 2026 · [Issue 2](https://github.com/mhenglein/TLCA-2-ticket-entailment/issues/2) · [Research note](research/fixed-alphabet/paths.md)

Main reference [c16fde3](https://github.com/mhenglein/TLCA-2-ticket-entailment/commit/c16fde31644bd29965215210dfadf14b789e0ed0) at `c16fde31644bd29965215210dfadf14b789e0ed0`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-2-ticket-entailment/commit/42c6b50443679ed9e7ce9572646fd982a4fa8758) with research tracked through `d53feaa8856ed527be1a64c4c52b9764fce0b3db`.

The notes propose an EXPTIME upper bound for the binary order-three problem, including finiteness and infinitude in loops.md. Both finite control transcripts matched. The project rebuild, eight added axiom checks and module and fresh standalone replays passed for Inner.lean. These cover the layer restrictions only. The full complexity argument needs separate review.

[Test a four-type obstruction to independent reserves](research/fixed-alphabet/merging.md) · An example with four inner types blocks the proposed independent reserve count. It leaves both compression by other means and hardness open.

## Next test

Test whether a joint reserve representation remains valid when two sources lose the same payment options.

The [three-type proposal](research/fixed-alphabet/three.md) is under review. Check the reserve accounting at each strict change of allowed sets and the compression of periods. The earlier Lean replay covers the restrictions only. Hardness for a fixed alphabet remains open.

Keep draft notes off main. Integrate reviewed results separately.
