# Why 32 toothpicks keep coming back

**Start with one diagonal on squared paper. At rounds 10, 18 and 34 the pattern adds exactly 32 edges. Does this happen two rounds after every power of two from 8 onward?**

**Yes.** One round earlier, exactly 16 tips can grow. Each adds two distinct edges. A second proof counts the new edges at **every round from 3 onward** using two smaller patterns.

[Illustrated note · PDF](Toothpick-conjectures.pdf) · [Interactive explorer](#try-the-explorer) · [Both theorems](Proofs/Both.lean) · [Lean audit](verification/lean.txt) · [Earlier work](ATTRIBUTION.md)

![Rounds 10, 18 and 34 add 32 edges each although the totals grow from 209 to 709 to 2,753.](figures/powers.svg)

The teal dots are the tips that can grow. The orange edges are new. Each drawing uses its own scale.

**Samir Kahvedzic** · AI-assisted research with OpenAI Codex

## How the pattern grows

Place the first stick along a diagonal. Both ends can grow. After that, a tip must be new and have just one stick attached. Follow the incoming direction, turn 45° left and right and draw to the next grid point.

![The first four rounds add 1, 4, 8 and 16 edges. The fourth drawing contains 29 edges.](figures/growth.svg)

All the tips act together. Two sticks can meet at an endpoint, but that point cannot branch. Identical edges count once. Reject interior crossings.

Omar E. Pol described [the growing structure](https://oeis.org/A194270) and posed [both conjectures](https://oeis.org/A194271). Write $a(n)$ for the number of edges added in round $n$.

## 1. Why exactly 32?

$$
a(2^k+2)=32 \qquad (k\ge 3).
$$

Finding sixteen tips near the outside is only half the problem. **How do we know there are no more inside?**

Grow another pattern from a plus sign. At round 9 the teal part of the single-diagonal figure matches part of the plus sign at round 8. The blue part matches a different region at round 10. These comparisons persist as the patterns grow.

![The two highlighted regions in round 9 match translated portions of plus rounds 8 and 10. The shared boundary is orange.](figures/comparison.svg)

An [earlier boundary theorem](https://github.com/lefttosolve2/open-math-agents/pull/266994) controls the plus sign just before a power of two. The comparison gives exactly four tips per quarter of the single-diagonal figure, including their incoming directions. Four quarters times four tips times two arms gives 32.

[Read the proof](Power.md) · [Exact tip classification](Proofs/A194271.lean) · [Growth rules in Lean](Proofs/Actual.lean)

## 2. Why subtract 16?

Grow a [wide triangle](https://oeis.org/A194441) and a [narrow triangle](https://oeis.org/A194443) separately. Let $b(n)$ and $c(n)$ count their new edges. For the [specified triangle boundaries](Audit.md), the second conjecture simplifies to

$$
a(n)=4b(n-1)+2c(n)+2c(n+2)-16 \qquad (n\ge 3).
$$

At round 13, four wide copies contribute 48 edges. Two pairs of narrow copies contribute 16 and 26. That makes 90 contributions, yet the drawing has only 74 new edges.

![A diagram places the three kinds of contributions in round 13. The 16 shared edges are orange.](figures/wedges.svg)

From round 4 onward, **eight boundaries each share two edges**. Each orange edge counts twice in the sum and once in the drawing. Round 3 follows by direct calculation. The 16 shared edges here play a different role from the 16 tips in the first proof.

[Read the proof](Formula.md) · [Original signed formula in Lean](Proofs/Identity.lean) · [Triangle definitions](Proofs/WedRules.lean)

## Try the explorer

Open [explorer/index.html](explorer/index.html) in a browser from a local copy. No installation or server is needed. GitHub’s file viewer shows the source.

1. Step from round **9 to 10**. Use **18**, **34**, **66** or **130** to compare larger patterns.
2. Select **Eight wedges** at round **13**. Choose **Counted twice** to isolate the 16 shared edges.
3. Jump to **56** to examine the difference between the table and the growth rules.

The explorer computes the geometry through round 130. [How we went from those examples to a proof](Discovery.md) explains the jump from finite evidence to a statement about every index.

## What the proof covers

| Question | What we checked |
|---|---|
| What happens at round 56? | The [OEIS snapshot](data/A194271.seq) lists **376**. Direct growth, the triangle formula and Applegate’s generator give **392**. An [earlier review](https://github.com/lefttosolve2/open-math-agents/issues/340430) reported this discrepancy. Its cause is unknown. [Inspect the calculation.](checks/round56.md) |
| Do the triangles match Pol’s descriptions? | The drawings suggest a fixed origin and a boundary test on the source of each edge. All 247 published triangle values in the snapshots agree. The [interpretation](Audit.md) remains a human judgment. |
| Is the result new? | The [prior-work search](PRIOR.md) found no complete earlier proof of these two claims. Priority remains unconfirmed. See [credits and AI involvement](ATTRIBUTION.md). |

## Verify the proofs

From the repository root with Bash, Git, Python 3.10+ and [elan](https://github.com/leanprover/elan) installed, run

```sh
./verify
```

This downloads the pinned Lean and Mathlib dependencies, builds all 34 proof modules from source, replays each with Lean’s kernel and checks the reported axioms. The [local build and replay](verification/lean.txt) passed with Lean 4.33.1 and preinstalled Mathlib v4.33.1. The [joint theorem](Proofs/Both.lean) quantifies over all admissible indices. It uses only propositional extensionality, classical choice and quotient soundness.

For quick checks with Python and Node.js 20+, run `./test`. It checks the source manifest, numerical examples, simulator and figures. It does not compile Lean.

[Reproduction guide](verification/README.md) · [Power-of-two audit](Verification.md) · [Formula audit](Audit.md) · [Verification workflow](.github/workflows/verify.yml)
