# TLCA 2 · Research checkpoint

15 December 2026 · [Main](https://github.com/mhenglein/TLCA-2-ticket-entailment/tree/c16fde31644bd29965215210dfadf14b789e0ed0) · [Issue 2](https://github.com/mhenglein/TLCA-2-ticket-entailment/issues/2)

This is a provisional research checkpoint. Keep the review notes on this branch. Integrate only reviewed changes into current main.

## [Test fixed-width encodings of ticket entailment](scripts/check_fixed_alphabet.py)

The finite checker transcript matched, including 1,364 binary state comparisons and 662 false positives under mixed codes. The [coding argument](research/fixed-alphabet/coding.md) is included for review. These examples only test specific encodings.

## Next check

Find a way to enforce the same coordinate across uses without increasing order. The fixed-alphabet hardness question remains open.

Research checkout through `3f772f96dd643e57b7b346310b63f41173a49054`. Check current ownership before resuming.
