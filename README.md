# TLCA 2. Deciding implicational ticket entailment

**[Read the paper (PDF)](paper/ticket-entailment.pdf)** · [Editable LaTeX](paper/ticket-entailment.tex) · [Download LaTeX package](https://raw.githubusercontent.com/mhenglein/TLCA-2-ticket-entailment/main/paper/ticket-entailment-source.zip) · [Standalone Lean proof](standalone/Standalone.lean) · [Verification record](STATE.md)

**Is provability from B, B′, I, W and modus ponens decidable? Yes.**
For every finite implication formula, Lean proves that `decideTicket` terminates
and returns true exactly for theorems. It accepts `p → p` and rejects `p → q → p` for atoms p and q. This answers [TLCA Problem 2](https://tlca.di.unito.it/opltlca/opltlcasu9.html).
It verifies a known result using a variant of [Vincent Padovani’s proof](https://arxiv.org/abs/1106.1875v6).
The [source comparison](research/sources.md) explains Bimbó and Dunn’s separate approach,
the concern raised by Dawson and Goré and Fitelson’s Isabelle work.

**What remains open here?** We have no general decision for finiteness of normal inhabitants or general complexity classification. The paper gives the bit-machine simulation of our formal computation model. Lean does not yet check that simulation.

## What the project adds

- **Complexity through order two.** Provability and infinitude of normal inhabitants are NP-complete. Finiteness is coNP-complete. Lean proves [completeness in the paper’s program model](Ticket/Classification.lean), including [CNF completeness](Ticket/Names.lean), [polynomial bounds](Ticket/Time.lean), [short bit witnesses](Ticket/Verifier.lean) and [hardness from clocked machines](Ticket/Clocked.lean).
- **Higher orders.** We can decide [finiteness under a finite constraint on binder histories](Ticket/Slice.lean). When the constraint includes every proof this decides the original finiteness question. It settles a [nonregular order-three example](Ticket/Beyond.lean). A [second order-three example](Ticket/Limit.lean) has infinitely many inhabitants, yet every such finite constraint captures only finitely many shapes.
- **Proof languages.** At every fixed target of order at most two, a finite machine recognizes all normal proof shapes. At one order-three target this fails even with types erased. [Lean theorem](Ticket/Boundary.lean)
- **Sharpness.** A test on subsequences of length up to `m + 1` is sometimes necessary with `m` application labels. For every positive `m`, order two is the least order of a closed typed example. [Lean proof](Ticket/TypedWitness.lean)
- **Finiteness.** A quadratic height bound gives an executable decision for provability and infinitude of normal inhabitants through order two. [Table](Ticket/Table.lean) · [Terms with binders](Ticket/Inhabitants.lean)
- **Constraints.** At any order the search can find a smallest normal proof accepted by a given finite machine. [Lean proof](Ticket/Intersection.lean)

See the [literature and remaining questions](research/novelty.md) and [internal reviews](reviews/complexity.md). Codex developed and reviewed this work. There has been no external peer review. We make no priority claim.

## Reproduce

Use [Lean 4.33.1](lean-toolchain) with bundled Std and `leanchecker`, and Python 3.9 or later. The first command checks the single file. The second builds from source, audits axioms, replays both forms and runs the examples. The third tests the reduction independently.

```sh
lean -DwarningAsError=true standalone/Standalone.lean
python3 scripts/verify.py
python3 scripts/check_reduction.py
```

The [source archive](paper/ticket-entailment-source.zip) contains the complete LaTeX and build instructions. Regenerate it with `python3 scripts/package_paper.py`. Use Tectonic 0.17.0 with its standard bundle. It may fetch TeX resources on first use.

```sh
mkdir -p build/paper
RAYON_NUM_THREADS=1 SOURCE_DATE_EPOCH=1797120000 tectonic --untrusted -Z deterministic-mode --outdir build/paper paper/ticket-entailment.tex
cmp build/paper/ticket-entailment.pdf paper/ticket-entailment.pdf
```

[Proof map and hashes](STATE.md) · [Worked Lean calls and timings](research/benchmarks.md) · [Paper checksums](checks/paper.sha256)
