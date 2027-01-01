# Verification and source audit

**Formal result.** Lean proves the identity for every natural number $n\ge3$ for the three independently specified growing graphs. The central interpretation question is what counts as an eligible tip in each of Pol’s two triangles. Their OEIS descriptions give drawings and data but no explicit coordinate inequalities. The proof uses the fixed-end interpretation detailed below.

## What Lean checked

[Identity.lean](Proofs/Identity.lean) proves both a counting equality in natural numbers and the formula with integer subtraction. In particular there is no cutoff at 56. This proof works independently of the power-of-two theorem and of all conjectured values for the triangles.

- [Actual.lean](Proofs/Actual.lean) defines the graph from one diagonal, the simultaneous batch, and $a(n)$ as the difference between successive graph sizes. It proves equality with the implementation that revisits all degree-one points.
- [WedRules.lean](Proofs/WedRules.lean) defines $b$ and $c$ by two further recursions. No full-figure or plus-sign count enters either definition. [WedFresh.lean](Proofs/WedFresh.lean) verifies that every eligible source with a free branch is fresh and that no pair of simultaneous proposals crosses.
- [Wedges.lean](Proofs/Wedges.lean) and [ChartCounts.lean](Proofs/ChartCounts.lean) relate the three graphs by actual edge sets. [Partition.lean](Proofs/Partition.lean) addresses double proposals. [Seams.lean](Proofs/Seams.lean) proves the boundary correction. The exceptional round 3 is computed directly in the kernel.
- The [rebuild record](verification/formula.txt) covers all 20 modules of the standalone formula proof. The verifier hashes the sources, compiles into an empty directory and replays each named module with `leanchecker`. These replays use the same Lean kernel. The local run used Lean 4.33.1 and a preinstalled Mathlib v4.33.1, with previously compiled project modules excluded from the search path.
- The final axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. These are propositional extensionality, classical choice and quotient soundness. There are no custom axioms, unproved placeholders or native-decision shortcuts. The source scan supplements the kernel check. The trusted base includes Lean and its imported libraries.
- [Both.lean](Proofs/Both.lean) checks the conjunction of Questions 1 and 2, using exactly the same $a$. The [initial replay](verification/both.txt) used the separately compiled modules from both proofs. A [fresh joint build](verification/lean.txt) subsequently compiled and replayed all 34 modules together. The standalone proof of Question 2 has no import of the large boundary theorem for Question 1.

## Does the theorem match the source?

| Source | Interpretation and evidence |
|---|---|
| [A194270](https://oeis.org/A194270) and [A194271](https://oeis.org/A194271) | Unit square lattice. Both ends of the initial diagonal grow. Successive turns are ±45° forward, giving 135° measured back to the parent. Shared endpoints are allowed. Equal undirected segments merge. Crossing interiors and overlap are forbidden. [Applegate’s original generator](https://oeis.org/A139250/a139250.anim.html) and an independent simulation agreed edge by edge through round 56 in the [first audit](checks/round56.md). |
| [A194440](https://oeis.org/A194440) and [A194441](https://oeis.org/A194441) | The wide triangle starts along an axis. Use local coordinates $(u,v)$ with forward direction $u$. Hold the origin fixed and allow sources with $u\ge2\lvert v\rvert$. This is the wide model of the [A194693 formalization](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a194693.lean) after a coordinate swap. |
| [A194442](https://oeis.org/A194442) and [A194443](https://oeis.org/A194443) | The narrow triangle starts along the diagonal. Hold the origin fixed and allow sources with $u\le2v,\ v\le2u$. This follows the [A194443 formalization](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a194443.lean). Lean stores its vertices at $(u-1,v-1)$. The eligibility test explicitly undoes this translation. |
| [A010694](https://oeis.org/A010694) | Offset zero, 2 at even indices and 4 at odd indices. The integer equality $d(n)+d(n+1)=6$ is proved for every index. |
| [Original formula](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A194/A194271.seq) | The argument shifts are $n-1,n,n+2$. The corrections use $d(n),d(n+1),d(n+1)$, with coefficients 4, 2 and 2, followed by +8. The lower bound is inclusive. |

For both triangles the endpoint at the back of the seed never branches. A permitted source may send an edge beyond a sloping boundary. The destination can grow later only if it qualifies as a source. Each of these choices is explicit in the recursions. Identifying these graphs with the OEIS names requires human judgment. That identification is separate from Lean’s mathematical premises.

## Which boundary rule fits?

[Regrow both triangles](checks/boundaries.py) with one change at a time. For each variant the first disagreement with the published increments occurs at the same round in [A194441](data/A194441.seq) and [A194443](data/A194443.seq). All counts in this table are **per triangle**.

| Change to the rule | First disagreement | New edges | Published |
|---|---:|---:|---:|
| Let the back of the seed branch too | 2 | 4 | 2 |
| Exclude tips on the boundary | 3 | 0 | 4 |
| Require both ends of a branch to be inside or on the boundary | 3 | 2 | 4 |
| Allow every fresh tip after round 1, even outside the triangle | 4 | 8 | 4 |

![The two boundary tips in each triangle produce four edges in round 3. Two end outside.](figures/triangles.svg)

The point $(2,1)$ is a boundary tip in both drawings. Its two new branches end at $(3,1)$ and $(2,2)$ in the wide triangle, or $(3,2)$ and $(3,0)$ in the narrow one. Each pair has one endpoint outside. Clipping those branches loses half the edges. Allowing those endpoints to branch next round doubles the count.

Run `python3 -B checks/boundaries.py` from the repository root. The program generates each graph before comparing counts. The comparisons rule out these four alternatives. Finite agreement cannot uniquely determine a growth rule.

## Independent finite evidence

The [Lean evaluation](checks/WedEval.lean) computed the first 15 increments directly with the definitions of $b,c$. It then iterated the identical wedge update once per round for the longer lists. The [comparison](checks/Values.txt) matched all 247 published values in the four triangle snapshots.

| Sequence | Checked indices | Matches |
|---|---|---:|
| A194440, cumulative wide | 0–53 | 54 |
| A194441, new wide | 0–68 | 69 |
| A194442, cumulative narrow | 0–55 | 56 |
| A194443, new narrow | 0–67 | 68 |

The separate [Python calculation](checks/check_charts.py) compared tips, directions and accepted edge sets in the translated figures through global stage 514. Its [finite results](checks/Finite.txt) include 392 at round 56. Substituting $b(55)=64, c(56)=60, c(58)=16$ into the proved equality gives

$$
4\cdot64 + 2\cdot60 + 2\cdot16 - 16 = 392.
$$

An [independent Lean evaluation](checks/Increment.lean) keeps just two successive full graphs and uses the exact `batch` definition. The kernel proves `increment_spec`, which says that its result at input $t$ equals $a(t+1)$. The [evaluation at input 55](checks/Increment.log) returned 392. This number is an executable evaluation. The unrestricted identity itself has a kernel-checked proof.

The [direct table check](checks/Stage56.txt) also reproduces the signed formula across all available indices from 3 to 56. The [A194271 snapshot](data/A194271.seq) lists 376. The disagreement was already reported in [issue 340430](https://github.com/lefttosolve2/open-math-agents/issues/340430). No cause for the printed value has been established. If the printed values themselves were imposed as immutable definitions, round 56 would contradict the formula. The theorem concerns the structure specified by the growth rule.

## Check against Pol’s drawings

The plotted seed, the two slopes and the boundary endpoints were compared visually with Pol’s scans. The links below are those in the OEIS entries. In the wide drawings the forward direction points down the page. In the narrow drawings the two coordinates point right and down. We also [sampled the ink](checks/measure.py) at the positions of all modeled segments and at the other possible unit segments within the bounding rectangle.

| Pol’s drawing | Modeled positions above threshold | Other positions above threshold |
|---|---:|---:|
| [Wide 32](http://www.polprimos.com/imagenespub/poltp062.jpg) | 437 / 437 | 0 / 3,723 |
| [Wide 64](http://www.polprimos.com/imagenespub/poltp063.jpg) | 1,677 / 1,677 | 24 / 14,835 |
| [Narrow 32](http://www.polprimos.com/imagenespub/poltp064.jpg) | 364 / 364 | 0 / 3,796 |
| [Narrow 64](http://www.polprimos.com/imagenespub/poltp066.jpg) | 1,320 / 1,320 | 7 / 15,192 |

This is a visual consistency check. The grid calibration, sampling width and threshold were tuned while examining the scans. For each candidate, seven samples cover the middle 60% of the segment. The score uses the weakest sample along the best of nine nearby parallel lines, each measured at five transverse sample positions rounded to pixels. Darkness is 255 minus the red channel, with a threshold of 100. The scans include pen thickness, guide lines and grid marks. The [31 additional high scores](checks/Ink.txt) in the denser drawings make the test inconclusive for those locations. The test does not identify any particular extra segment with certainty. The original images are not bundled.

The drawings and finite matches strongly support these boundary rules. They cannot establish their uniqueness as an interpretation of the prose. The all-round claim rests on the formal proof for the explicit rules.

## Prior work and attribution

This proof builds on substantial prior work. The [source record](ATTRIBUTION.md) gives the provenance of the nine shared files. The grid primitives come from [A194435](https://github.com/lefttosolve2/open-math-agents/blob/a9be4ed30f90dbf56b33f1bf7da81c58718220ff/statements/oeis-a194435.lean). The plus-sign geometry and comparison method draw on [PR 266994](https://github.com/lefttosolve2/open-math-agents/pull/266994), especially [its H2 file](https://github.com/lefttosolve2/open-math-agents/blob/a9be4ed30f90dbf56b33f1bf7da81c58718220ff/proofs/oeis-a194435.R1.H2.R1.H2.lean), at commit `a9be4ed30f90dbf56b33f1bf7da81c58718220ff`. The conventions for the wide and narrow figures also appear in [PR 262196](https://github.com/lefttosolve2/open-math-agents/pull/262196) and [PR 263293](https://github.com/lefttosolve2/open-math-agents/pull/263293). The code retains contributor credits. The upstream [license](LICENSES/Apache-2.0.txt) is included.

The [search record](PRIOR.md) and follow-up checks of OEIS, public literature and repository references found no earlier proof of this exact all-round identity. Priority remains unverified. The [Left to Solve listing](https://lefttosolve.com/p/oeis-a194271) previously checked a bounded table statement for the other question. Neither its proof nor a table definition of the wide triangle is used here.

The [numeric excerpts](data) retain the OEIS Foundation’s revision and offset information. They were extracted from the [OEIS repository](https://github.com/oeis/oeisdata/tree/main/seq) under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). The data were left unchanged.
