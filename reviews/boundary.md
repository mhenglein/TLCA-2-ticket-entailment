# Review of the boundary, sharpness and finiteness results

13 December 2026 · [Paper](../paper/ticket-entailment.pdf) · [Theorem map and exact checks](../STATE.md)

Two internal Codex reviewers worked separately. Each reviewed the other contributor's principal example and the connecting arguments. Neither review constitutes external peer review. The build and replay receipts provide a separate check on the Lean statements.

## Mathematical review

- The finite machine reads only rule tags, observed types and child states. It cannot inspect variable identities. The reviewer compared the language, monitor product, height argument and table with their Lean statements.
- The first reading caught that the order-three argument still lacked its converse. The completed [counting proof](../Ticket/Nonregular.lean) forces the wrapper argument type even after erasure. Each layer adds an atomic position. The spine supplies at most as many as it has atomic leaves. The reviewer rechecked the unconditional [boundary](../Ticket/Boundary.lean).
- The reviewer queried whether all outer abstractions were forced. The term `λf.f` at `(p → p) → p → p` shows why expansion matters. [Outer](../Ticket/Outer.lean) bounds the increase and proves both atomic-body tests. The reviewer checked the revised argument.
- The [height bound](../Ticket/Height.lean) uses a repeated mode, type and potential length only along one decreasing chain of words. Equal lengths alone do not identify goals in different branches.

## Lean and construction review

- The second reviewer checked the typed example, including discharge of the newest position. The rigid chain remains a separate component. Each helper application left in the forest has the final label of the chain. The example measures labels at this point in a proof. There is no claim about a pair of retained search histories.
- The first formulation used a list of distinct labels of minimum length. The reviewer asked to see both directions of occurrence explicitly. [TypedWitness](../Ticket/TypedWitness.lean) now proves `exact_labels` by deleting any supposedly unused label. The audited `exact_two` combines the occurrence equivalence, the exact order, a generated forest, a search witness and failure of transfer. The reviewer rechecked this change.
- The head in the paper has full arrow arity `m + 1`. The surviving chain supplies `m` arguments and the parent supplies the last one. Zero labels have a separate leaf example. The lower bound on order assumes a positive label count.
- [Inhabitants](../Ticket/Inhabitants.lean) keeps levels and drops mode changes. It proves a size comparison and finiteness equivalence. Several terms can have the same shape.

## Complexity review and open steps

Both reviewers examined the certificate and 3-SAT arguments. They raised the need to track the newest position of a nonempty subtree, repeated types, the order of binders, and the effect of filling a hole. [Positions](../Ticket/Positions.lean) proves the sublist invariant, the ordering test and the exact membership of the union after plugging two witnesses. The final review confirmed these lemmas. The argument uses distinct levels even for two variables of the same type.

In the reduction, the sole final argument of type Z in the auxiliary branch lies before the new clause positions. That excludes all those positions from the auxiliary branch. Every such position must therefore occur under a selected sign. The extra oldest loop can occur only above the root head. Neither reviewer reported a counterexample after checking these details. The [small-case test](../scripts/check_reduction.py) checks concrete instances separately.

**Formal boundary.** The proof in Lean stops short of the full NP and coNP results. It does not yet propagate the scope invariant through an entire annotated certificate, formalize the polynomial verifier and path bound, or verify the 3-SAT translation and its bit cost. The paper gives the mathematical reasoning. No classification at unrestricted order is claimed.
