# Proof target and dependencies

For all finite arrow types over numbered atoms, compute a Boolean equivalent
to provability by the four TLCA schemes and modus ponens. Work locally with
Lean 4.33.1 and Std. Padovani proved the theorem. Bimbó and Dunn independently proposed a
different argument. This project uses a variant of Padovani's route.

1. Use normal and neutral sequents with a list of exactly the used variables,
   newest first. An application covers that list with two sublists. Its right
   input must take the first element if there is one. Discharge a variable
   by removing the head. Show Hilbert soundness by B, B', I and W and
   completeness by hereditary substitution. Prove the subformula invariant.
2. Attach a forest to every such proof. Plain readings describe the variable
   occurrences, parallel union merges contexts, and applications require a
   right merge. A flexible reading may jump to a descendant application
   of the same type. Show that reading a different word gives a proof
   with no more nodes. Discharge is a derivative of a forest at one letter.
3. Prove almost fullness of plain-to-flexible language inclusion over a finite
   alphabet. Use a minimal bad sequence of rooted trees and Higman's lemma
   for lists. For unmatched roots use a finite test for fitting into a
   subword. Keep only short subsequences with no adjacent repeats.
4. Use a finite table of readings on the current and forbidden contexts and
   their sublists. Compute whether any forest accepts the current context
   plainly and rejects all forbidden contexts flexibly. Prove this test
   exact by finite saturation. For a short context use a chain with
   distinct application labels to avoid building the table.
5. Search normal sequents recursively. Record every ancestor with its mode
   and type. Reject a node if its context cannot pass the test for ancestors
   of the same mode and type. Almost fullness forbids infinite extensions.
   A smallest proof passes all tests since replacement at an ancestor would
   strictly reduce its size. Verify both directions and the original question.
6. Prove the converse for transfer to a subsequence using rigid chains.
   Show sharpness with alternating binary words. Characterize separation
   against families closed under subsequences and prove the length limit
   for the cheap test.
7. Use the same well-founded recursion to synthesize a smallest normal
   proof tree. Verify the result by the local rules. Extend the replacement
   lemma to result labels paired with a finite state. Minimize over all
   accepting states and relate acceptance to ordinary certificates.

The [current status](../STATE.md) maps these steps to the checked declarations.
The [paper](../paper/ticket-entailment.pdf) gives the arguments. The [follow-up note](novelty.md) explains which complexity results Lean checks and which part of the bit-machine simulation remains a paper proof.
