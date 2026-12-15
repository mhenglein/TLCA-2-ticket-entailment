# Two reserves can lose the same payment options

Working example for [issue 2](https://github.com/mhenglein/TLCA-2-ticket-entailment/issues/2),
15 December 2026. A Codex paper argument about the menus in
[the three-letter proof](three.md). There is no new Lean check here.

The following family has four inner types and eight atoms in all.
Two independent sources can pay distinct ordinary letters at one
set. After a single strict crossing, neither source nor any of its
descendants can pay either of those letters. This happens at
arbitrarily many changes in one chain of sets. The example concerns
real neutral layers. It does not establish a lower bound on the
size of witnesses for a closed goal.

## Spine construction

Let g₁,...,gᵣ alternate A and B, starting with A, for r ≥ 1.
For each i from 1 to r and x in {C,D} choose a distinct word
over U,V of common length h = ⌈log₂(2r)⌉. Let T(i,x) be that
word of domains ending at E. Let F(i,x) be

    g₁ → ... → gᵢ → x → T(i,x).

All eight atoms A,B,C,D,U,V,E,Z are distinct. Write H for a
context in **oldest to newest** order. Put the variables of types
A,B,C,D first, followed by variables of every T(i,x), every F(i,x)
and a single variable of type

    (A → B → C → D → Z) → Z.

Close this list over Z to specify the input type. Its order is
three and its inner alphabet is exactly A,B,C,D. The final variable
places these letters in the inner alphabet. No provability of the
chosen closed input is needed.

Let Sⱼ consist of the subformula types obtainable by a neutral
proof over any sublist of H followed by g₁,...,gⱼ, allowing
arbitrary omissions from the combined context. This is the true
zero-demand update used in the [block lemma](capacity.md#a-restriction-on-a-proposed-dual).
It uses the same application restriction as the order-three proof.
All the displayed stages are well defined even if the closed query
is negative.

Write W(i,x,s) for the suffix of F(i,x) after s of its initial
g domains, 0 ≤ s ≤ i. In particular W(i,x,i) = x → T(i,x).
Each W is a different type, since the last h domains distinguish
the pair and the lengths distinguish s. For all j,

    W(i,x,s) ∈ Sⱼ   exactly when   s ≤ j.

Indeed the only possible head is F(i,x) and every atomic argument
A,B,C,D has to be a variable. None of the functional heads returns
one of those atoms. The first argument must be at least as new
as the head, ruling out all four old variables. Successive arguments
are in nondecreasing order and adjacent letters differ. Thus the
first s g domains require at least s appended positions. The
positions g₁ through gₛ suffice.

It follows that the update at each gⱼ is strict. Appending C or D
does not enlarge any Sⱼ. It cannot extend a g prefix. If it supplies
x after a completed prefix the resulting T(i,x) is already in H.
No domain U or V can be supplied. The final variable cannot
produce Z. In long form this would require a smaller proof of Z
using the same head, in a context extended only by A,B,C,D.
No other neutral result involving Z can be newly reached. Appending
the last gⱼ again also has no effect, either by contraction or
by the fixed point property for that letter.

## Payment options

At Sᵢ, a source T(i,x) can pay x and emit W(i,x,i), by applying
the function hole to the newest x. That hole can then pay gᵢ on
the crossing to Sᵢ₋₁, emitting W(i,x,i−1). For both x the second
payment therefore has the same label.

These are the only possible first and second payments from those
types on the given alphabet. To see this, consider the final
application of a neutral layer with newest type in {A,B,C,D}
and target T(i,x) or W(i,x,s) for positive s. It cannot be a
variable. The application restriction and the distinct equal-width
tags force the immediately preceding arrow to be respectively
W(i,x,i) or W(i,x,s−1). Its atomic argument uses the newest type
and must be a variable of that type. The both rule would require
a neutral layer at the same newest type for that preceding arrow.
This is impossible since its preceding letter, if present, differs
from the current one. At the full F(i,x) there is no preceding
arrow. The right-only rule therefore emits precisely the stated
predecessor slot. In particular there is no alternative projection
onto another tag.

After crossing i, a T(i,x) which waited can no longer pay x,
since its required W(i,x,i) is absent. A slot which did pay x
before the crossing has only the successive alternating g letters
available thereafter. W(i,x,i) cannot pass across that crossing.
Discarding credit for outputs cannot improve these options.
Consequently even with arbitrarily many copies of the two sources
there is no way to use their descendants to pay C or D in any
older block. In each earlier block h ≥ 1 the same situation can
arise afresh with sources T(h,C), T(h,D).

This rules out counting each new activation as a permanently
distinct optional letter through all older blocks. It does not
rule out another shortening, nor does it require any minimum
closed proof to follow the displayed sequence of controls.

An independent internal reader checked the predecessor arrows,
absence of the both rule and exact scope of this example. No
external review has taken place.
