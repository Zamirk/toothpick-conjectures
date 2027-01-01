# Why 32 toothpicks keep coming back

[![Lean verification](https://github.com/Zamirk/toothpick-conjectures/actions/workflows/verify.yml/badge.svg?branch=main&event=push)](https://github.com/Zamirk/toothpick-conjectures/actions/workflows/verify.yml)

**Start with one diagonal on squared paper. At rounds 10, 18 and 34 the pattern adds exactly 32 edges. Does this happen two rounds after every power of two from 8 onward?**

**Yes.** One round earlier, exactly 16 tips can grow. Each adds two distinct edges.

The [second proof](#2-why-subtract-16) counts new edges in **every round from 3 onward** using two triangle patterns. In both, the back end of the first stick stays fixed at the origin and never branches. A branch must **start inside the triangle or on its boundary**, but it may end outside. [Why these rules?](Audit.md#which-boundary-rule-fits)

**[Try the growth explorer](https://zamirk.github.io/toothpick-conjectures/)** · [Interactive proof walkthrough](https://zamirk.github.io/toothpick-conjectures/proof.html) · [Illustrated note · PDF](Toothpick-conjectures.pdf) · [Both theorems](Proofs/Both.lean) · [Lean audit](verification/cleanup.txt) · [Earlier work](ATTRIBUTION.md)

![The 16 tips from rounds 9, 17 and 33 produce 32 new edges in rounds 10, 18 and 34, respectively.](figures/powers.svg)

**Teal dots mark the previous round’s tips. Orange marks this round’s new edges.** Each drawing uses its own scale.

In the middle picture, 16 tips from round 17 produce 32 edges in round 18. That leaves **24 fresh tips** for round 19.

**Samir Kahvedzic** · AI-assisted research with OpenAI Codex

## How the pattern grows

Place the first stick along a diagonal. Both ends can grow. After that, a tip must be new and have just one stick attached. Follow the incoming direction, turn 45° left and right and draw to the next grid point.

![The first four rounds add 1, 4, 8 and 16 edges. The fourth drawing contains 29 edges.](figures/growth.svg)

All the tips act together. Two sticks can meet at an endpoint, but that point cannot branch. Identical edges count once. Reject interior crossings.

Write $a(n)$ for the number of edges added in round $n$.

## What this project contributes

Omar E. Pol [described the growth rule](https://oeis.org/A194270) and [conjectured both formulas](https://oeis.org/A194271). Earlier work on related patterns supplied a boundary theorem for a plus sign, a way to compare regions and models for the two triangles.

- **For the single diagonal**, we locate all 16 tips one round after each power of two from 8 onward. The proof rules out extra tips inside the figure.
- **For the triangle formula**, we match the new edges of eight pieces to the full pattern and prove exactly where the extra 16 counts come from.

Both [Lean proofs](Proofs/Both.lean) start from the same growing graph. [Source credits](ATTRIBUTION.md) identify the code we adapted. [Priority remains unconfirmed](PRIOR.md).

## 1. Why exactly 32?

$$
a(2^k+2)=32 \qquad (k\ge 3).
$$

Finding sixteen tips near the outside is only half the problem. **How do we know there are no more inside?**

Grow another pattern from a plus sign. At round 9 the teal part of the single-diagonal figure matches part of the plus sign at round 8. The blue part matches a different region at round 10. These comparisons persist as the patterns grow. [Try both overlays in the walkthrough.](#walk-through-the-proof)

![The two highlighted regions in round 9 match translated portions of plus rounds 8 and 10. The shared boundary is orange.](figures/comparison.svg)

An [earlier boundary theorem](https://github.com/lefttosolve2/open-math-agents/pull/266994) controls the plus sign just before a power of two. The comparison gives exactly four tips per quarter of the single-diagonal figure, including their incoming directions. Four quarters times four tips times two arms gives 32.

[Read the proof](Power.md) · [Exact tip classification](Proofs/A194271.lean) · [Growth rules in Lean](Proofs/Actual.lean)

## 2. Why subtract 16?

Grow two smaller patterns on separate grids. In each, keep the back end of the first stick fixed at the origin. Use the same branching and collision rules as before, with one extra restriction. **A fresh tip can branch if it lies in the shaded region or on its dashed boundary.**

- Start the **[wide triangle](https://oeis.org/A194441)** with a horizontal stick pointing right. Its new edge count is $b(n)$.
- Start the **[narrow triangle](https://oeis.org/A194443)** with a diagonal pointing up and right. Its new edge count is $c(n)$.

![At round 3 both triangles send orange branches from the two teal tips of round 2. Two branches in each pattern end outside the shaded region.](figures/triangles.svg)

The boundary test applies where a branch **starts**. In the wide triangle, both orange edges from $(2,1)$ count. The tip at $(3,1)$ can branch next round. The tip at $(2,2)$ lies outside and stops. [Four alternative rules](Audit.md#which-boundary-rule-fits) disagree with both tables by round 4.

Under [these boundary rules](Formula.md#1-three-independent-growth-rules), the second conjecture simplifies to

$$
a(n)=4b(n-1)+2c(n)+2c(n+2)-16 \qquad (n\ge 3).
$$

At round 13, use four copies of the wide triangle’s new edges from round 12, two narrow copies from round 13 and two narrow copies from round 15. That gives $48+16+26=90$ contributions, yet the drawing has only 74 new edges.

![A diagram places the three kinds of contributions in round 13. The 16 shared edges are orange.](figures/wedges.svg)

From round 4 onward, **eight boundaries each share two edges**. Each orange edge counts twice in the sum and once in the drawing. Round 3 follows by direct calculation. The 16 shared edges here play a different role from the 16 tips in the first proof.

[Read the proof](Formula.md) · [Original signed formula in Lean](Proofs/Identity.lean) · [Triangle definitions](Proofs/WedRules.lean)

## Walk through the proof

**[Open the interactive walkthrough](https://zamirk.github.io/toothpick-conjectures/proof.html)** to see how 16 tips produce 32 new edges.

1. Choose **8**. Find the four fresh tips in the right quarter of round 9.
2. Select **Earlier plus** and drag the slider. All 71 highlighted edges fit. Repeat with **Later plus** for another region of 29 edges.
3. Follow the shared zigzag. In **Count the arms**, reveal all 16 tips and their 32 branches.

Switch to **16** or **32** to try larger examples. Each step has an expandable explanation of the [general argument](Power.md). The diagrams illustrate the proof for selected rounds.

## Try the explorer

**[Open the growth explorer](https://zamirk.github.io/toothpick-conjectures/)** to step through the pattern, zoom in or compare the eight wedges.

1. Step from **17 to 18 to 19**. Watch the teal dots change from 16 in the round 18 picture to 24 in round 19.
2. Select **Eight wedges** at round **13**. Choose **Counted twice** to isolate the 16 shared edges.
3. Jump to **56** to examine the difference between the table and the growth rules.

The explorer computes the geometry through round 130. [How we went from those examples to a proof](Discovery.md) explains the jump from finite evidence to a statement about every index.

**Offline access** · [Download the project ZIP](https://github.com/Zamirk/toothpick-conjectures/archive/refs/heads/main.zip), extract it and open `explorer/index.html` or `explorer/proof.html`. Keep the extracted files together.

## What the proof covers

| Question | What we checked |
|---|---|
| What happens at round 56? | The [OEIS snapshot](data/A194271.seq) lists **376**. Direct growth, the triangle formula and Applegate’s generator give **392**. An [earlier review](https://github.com/lefttosolve2/open-math-agents/issues/340430) reported this discrepancy. Its cause is unknown. [Inspect the calculation.](checks/round56.md) |
| Do the triangles match Pol’s descriptions? | The drawings suggest a fixed origin and a boundary test on the source of each edge. All 247 published triangle values in the snapshots agree. The [interpretation](Audit.md) remains a human judgment. |
| Is the result new? | The [prior-work search](PRIOR.md) found no earlier proof of either full statement. This does not establish priority. See [credits and AI involvement](ATTRIBUTION.md). |

## Verify the proofs

From the repository root with Bash, Git, Python 3.10+ and [elan](https://github.com/leanprover/elan) installed, run the joint check or choose one proof.

```sh
./verify             # Both theorems together · 35 modules
./verify --power     # Question 1 · 32 new edges · 23 modules
./verify --formula   # Question 2 · all rounds from 3 · 20 modules
```

Each command downloads the pinned dependencies, builds the selected modules from source, replays each with Lean’s kernel and checks the reported axioms. The [local replay](verification/cleanup.txt) used Lean 4.33.1 and Mathlib v4.33.1. The [reproduction guide](verification/README.md) also preserves the original build records. The [joint theorem](Proofs/Both.lean) quantifies over all admissible indices. It uses only propositional extensionality, classical choice and quotient soundness.

For quick checks with Python and Node.js 20+, run `./test`. It checks the source manifest, numerical examples, triangle rules, simulator, walkthrough and figures. It does not compile Lean.

[Reproduction guide](verification/README.md) · [Power-of-two audit](Verification.md) · [Formula audit](Audit.md) · [Verification workflow](.github/workflows/verify.yml)

## License and credits

The proofs, code, notes and illustrations use the [Apache License 2.0](LICENSE). The [OEIS excerpts](data/README.md) remain under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).

[Cite this project](CITATION.cff) · [Contributors and sources](ATTRIBUTION.md)
