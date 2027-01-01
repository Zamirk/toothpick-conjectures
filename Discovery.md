# How the count became a proof

[The question](README.md) · [The 32-edge proof](Power.md) · [The formula proof](Formula.md)

Omar E. Pol already gave the two conjectures. The investigation here asks how those predictions follow from the way the figure grows.

## A number that needed checking

The first obstacle was a disagreement. The published increments and a direct simulation agreed through round 55. At round 56 the table said 376 and the graph said 392. Changing how edges meet can change the entire pattern, so we checked the geometry before attempting an induction.

![A shared endpoint, a duplicate edge and a blocked crossing.](figures/contacts.svg)

The important distinction is between two sticks and two tips. When two sticks end at the same new point, both sticks count. The point has two neighbors, so it cannot grow. A rule that discards both sticks at such a meeting goes wrong as early as round 4.

An [earlier investigation](https://github.com/lefttosolve2/open-math-agents/issues/340430) had already spotted the mismatch. We independently compared every edge and birth round against David Applegate’s generator. Our [round 56 audit](checks/round56.md) also checks the alternative conventions. This gave us confidence in the rule to formalize. The reason for the printed value remains unknown.

## Look one step back

In the simulator, step from round 17 to 18. The 16 teal dots in the round 18 picture mark the tips that grew from round 17. Each adds two orange edges. Step forward to round 19 and the dots move to the 24 fresh tips left by round 18. The table pairs each set of tips with the round in which it branches.

| Round before | Tips that can grow | Next round | New edges | Total after |
|---:|---:|---:|---:|---:|
| 9 | 16 | 10 | 32 | 209 |
| 17 | 16 | 18 | 32 | 709 |
| 33 | 16 | 34 | 32 | 2,753 |
| 65 | 16 | 66 | 32 | 11,025 |
| 129 | 16 | 130 | 32 | 44,253 |

This suggests what to prove. At these times the incoming edges are diagonal. The outgoing arms are straight and cannot cross an existing diagonal in its interior. A parity argument prevents two tips from proposing the same straight arm. It remains to find **every** tip.

Round 11 also adds 32. The conjecture gives a sufficient condition for that count. It leaves room for other occurrences.

## Why a plus sign helps

A plus sign has more symmetry than a single diagonal. [Earlier work](ATTRIBUTION.md) proves that, at precisely the useful time, its growing tips are confined to the outside of a square. Inside the square the branches have already stopped.

![Round 9 of the single diagonal compared to two different ages of the plus sign.](figures/comparison.svg)

Look at the blue and teal regions in the middle. They belong to the same drawing, but their matching plus signs are **two rounds apart**. The orange zigzag is the key. It is forced by the speed at which a tip can move across the lattice. Once a stick is there, a later diagonal cannot cut through it.

Consequently, a tip inside a region sees the same neighbors and crossing tests in both drawings. This lets the proof extend the match by one step, whatever the round. The plus-sign theorem then rules out hidden tips. Working in one quarter gives four exact locations, and symmetry gives the other twelve. The [first proof](Power.md) explains the few points near the center that need separate attention.

## Reuse the comparison at every round

For the second question, keep the same regions and count all their new edges. Grow the wide triangle from a horizontal stick and the narrow triangle from a diagonal. Keep each stick’s back end fixed. A tip may branch on or inside its triangle, even if an arm lands outside.

![Round 3 in each triangle. Two orange branches in each drawing land outside the shaded region and stop.](figures/triangles.svg)

Each of the eight parts can now be grown separately. Two of the narrow parts are two rounds ahead of the other two. That explains why the formula contains both $c(n)$ and $c(n+2)$.

![At round 13 the sum of all eight contributions exceeds the actual count by 16.](figures/wedges.svg)

The pieces overlap. Counting the shared tips gives a promising correction, but tips and edges are different things. If two tips propose the same edge from opposite ends, could it be counted in two regions even though neither tip lies on a shared boundary?

The [reciprocal proposal lemma](Proofs/Reciprocal.lean) rules that out. Both ends belong to exactly the same regions. From round 4 on, the eight shared boundaries each contribute two extra counts. Round 3 can be checked directly. The [second proof](Formula.md) shows how the correction becomes Pol’s original alternating formula.

## What changed when we formalized it?

The formal statements start with one diagonal and define the figure recursively. Lean checks the comparisons, the edge counts and the quantifiers for every allowed index. [Both.lean](Proofs/Both.lean) joins the results without changing the definition of the graph.

The diagrams illustrate finite examples. Identifying the boundary convention in the original drawings remains a [modeling judgment](Audit.md). The [source record](ATTRIBUTION.md) separates earlier work, the contributions here and the role of AI.
