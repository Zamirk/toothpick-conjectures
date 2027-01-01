# Why the correction is always 16

The second question asks whether eight smaller patterns can count every new edge of the single-diagonal figure. First we need to say how each pattern grows.

## 1. Three independent growth rules

Place the seed at round 1 on an empty integer lattice. From a newly reached endpoint with exactly one incident edge, turn 45° to either side of the incoming direction, and step to the nearest lattice point. The angle measured back toward the parent is 135°. All proposals use the same old figure.

An edge is undirected. Merge equal proposals, exclude occupied edges, and reject crossings of open interiors. Only opposite diagonals of a unit square can cross. A shared endpoint is allowed, but a point hit twice at birth cannot branch. Check both old diagonals and new proposals before adding the batch.

| Increment | Seed from $(0,0)$ to | Which tips may branch? |
|---|---|---|
| $a(n)$, [A194271](https://oeis.org/A194271) | $(1,1)$ | Both ends of the seed, then all fresh tips |
| $b(n)$, [A194441](https://oeis.org/A194441) | $(1,0)$ | $(u,v)\ne(0,0)$ and $2\lvert v\rvert\le u$ |
| $c(n)$, [A194443](https://oeis.org/A194443) | $(1,1)$ | $(u,v)\ne(0,0)$, $u\le2v$ and $v\le2u$ |

![The wide and narrow triangles at round 3. Teal dots mark the tips from round 2, and orange marks the new edges.](figures/triangles.svg)

The wedge inequalities apply to the **source**. A new edge can end beyond a boundary. Its far endpoint then stays inactive. Pol describes the wedges with drawings and prose. The [source audit](Audit.md) explains the interpretation and the evidence for it.

Each count is a first difference of a cumulative graph. The single seed uses [Actual](Proofs/Actual.lean). The triangle recursions in [WedRules](Proofs/WedRules.lean) scan eligible degree-one points. The equivalence with scanning only fresh tips follows from `same_graph` and [wedgeFresh](Proofs/WedFresh.lean). All sources of accepted edges are fresh. A blocked tip cannot lose its blocker later.

### The counting formula

**Theorem.** For the single diagonal in [A194270](https://oeis.org/A194270) and the two independently grown triangles above, the number of new edges in every round $n\ge3$ satisfies

$$
\boxed{a(n)+16=4b(n-1)+2c(n)+2c(n+2).}
$$

The four wide wedges and four narrow wedges fit together with shared boundaries. From round 4 onward each of the eight boundaries contributes two edges to both neighboring wedges. Counting the figure once therefore removes 16 from the sum. The first case, round 3, gives the same correction by direct calculation.

![The 74 new edges in round 13. Orange edges occur twice in the wedge sum.](figures/wedges.svg)

At round 13 the wide triangle contributes 12 edges per copy. Two narrow copies contribute 8 each and two contribute 13 each. The sum is 90, including 16 extra counts. There are 74 different new edges. This illustration is a finite example. The [Lean theorem](Proofs/Identity.lean) covers every round from 3 onward.

## 2. Compare each wedge to a plus sign

Let $P_r$ be the figure after $r$ rounds starting from the four unit axis edges incident to the origin at round 1. This is a fourth, auxiliary growth process. Its role is geometric. No formula for its size is needed.

In plus coordinates the wide triangle is unchanged. Translate the narrow triangle by $(-1,-1)$. Its seed runs from $(-1,-1)$ to $(0,0)$. By its second round its first two branches match the east and north arms of $P_1$. This is the reason for the one-round difference between the two comparisons.

For every $r\ge1$, the induction in [WedRegion](Proofs/WedRegion.lean) and [Wedges](Proofs/Wedges.lean) proves these two statements for the wide triangle at age $r$ and the translated narrow triangle at age $r+1$.

1. Every edge in that triangle is in $P_r$, apart from the narrow seed itself.
2. Every edge of $P_r$ with both ends in the triangle's eligible sector, including the origin for the wide sector, is in that triangle.

Here is why these statements persist. The sector boundaries in plus coordinates are the zigzag path

$$
B(j)=(j,\lfloor j/2\rfloor)
$$

and its reflection across the horizontal axis or the line $x=y$. The point $B(j)$ is the extreme point reached at time $j$ along the path. Its only possible incoming edge at that time is from $B(j-1)$. One round later it already has a successor. Every such path edge lies in both compared figures. The origin has at least two neighbors in the narrow comparison and is fixed in the wide triangle.

A point strictly inside a sector cannot have a neighbor across the whole zigzag. A unit diagonal making that jump would cross a path edge that is already present. The precise bounds are `confined` in [Plus](Proofs/Plus.lean). Thus interior neighbors agree. For a proposed diagonal from the interior, both opposite corners of the square lie in the sector, so the two figures agree on the crossing test too. At a boundary tip both branches are free. The narrow seed cannot cross an eligible proposal.

Consequently, the triangles add exactly the edges that the corresponding sector of $P_r$ proposes and accepts. This preserves both induction statements. It gives the wide increment $b(r+1)$ and the narrow increment $c(r+2)$ as counts of edges proposed in their respective plus sectors.

## 3. Place the wedges in the single-seed figure

Write $S_t$ for the full single-seed figure after $t=n-1$ rounds. For now take $t\ge3$. We count the edges about to be added. In the table, $x,y$ are coordinates in $S_t$. A region counts edges with at least one proposing source in that region, retaining each undirected edge once.

| Representative region | Conditions on its source | Plus coordinates and age | Next count |
|---|---|---|---|
| East, $E$ | $x\ge2,\ x+2y\ge3,\ x-2y\ge-1$ | $(x-1,y-1)$ at $t-1$ | $b(n-1)$ |
| Northeast, $N$ | $x,y\ge1,\ x\le2y,\ y\le2x$ | $(x-1,y-1)$ at $t-1$ | $c(n)$ |
| Southeast, $D$ | $x+2y\le4,\ 2x+y\ge-1,\ x-y\ge2$ | $(x+1,2-y)$ at $t+1$ | $c(n+2)$ |

The translations come from an induction on **all rounds**, shared with the [first proof](Power.md). In [Walls](Proofs/Walls.lean) and [Transfer](Proofs/Transfer.lean), corresponding edges agree inside each of two larger regions. One uses $x+2y,2x+y\ge3$, the other uses the southeast region above. The comparisons begin at $S_2$ against $P_1$ and $P_3$. In the second one we also reflect across the horizontal axis to put the plus sector in the northeast.

The separating path is $(j,1-\lfloor(j-1)/2\rfloor)$. It reaches the largest possible first coordinate and the largest possible coordinate difference in round $j$. Its incoming edge is forced. As in the triangle comparison, it prevents jumps and preserves the local tests for the next edge. The few exceptional points near the center stay empty. [Holes](Proofs/Holes.lean) checks a finite barrier and proves its permanence by induction. The lemma `Single.shot` therefore transfers the entire decision to add an edge, including its direction.

One further check is necessary in the southeast. The restriction $x-y\ge2$ cuts off plus points with coordinate sum below 5. All these points in the narrow sector are already present by plus round 3 except $(1,1)$. That point is absent at round 4. Every later possible parent is old or its incoming path would cross an existing diagonal. Thus no eligible proposal is lost. [ChartCounts](Proofs/ChartCounts.lean) proves the resulting three bijections of undirected edge sets.

![Regions in round 9 compared with plus signs at rounds 8 and 10.](figures/comparison.svg)

## 4. Count shared edges exactly

Swapping coordinates and applying the half-turn $(x,y)\mapsto(1-x,1-y)$ give four copies of $E$, two of $N$ and two of $D$. Assign the shared boundaries to the narrow pieces. What remains of $E$ is precisely

$$
x+2y\ge5,\qquad x-2y\ge1.
$$

The four remaining wide interiors and the four narrow pieces are disjoint. They cover the lattice except $(1,0)$ and $(0,1)$, which are permanent holes. See [Regions](Proofs/Regions.lean).

A disjoint partition of sources alone would be insufficient. Two sources can propose the same edge in reverse. [Reciprocal](Proofs/Reciprocal.lean) shows that the two sources then belong to exactly the same regions. An axial edge would change checkerboard color, while all active sources have the same color. A diagonal leaving a boundary tip advances beyond the current extreme, so the far end cannot propose back. An interior reciprocal edge stays in its sector by the zigzag obstruction. This makes the partition valid for **edges**, as [Partition](Proofs/Partition.lean) proves.

The two strips removed from $E$ are

| Strip | Exact condition | Unique proposing tip at time $t$ |
|---|---|---|
| $E\cap N$ | $x\ge2,\ -1\le x-2y\le0$ | $(t,1+\lfloor(t-1)/2\rfloor)$ |
| $E\cap D$ | $x\ge3,\ 3\le x+2y\le4$ | $(t,1-\lfloor(t-1)/2\rfloor)$ |

After translation these are the two extreme paths of $P_{t-1}$. Each tip adds two distinct edges. Each wide contribution loses four edges in the disjoint partition. This proves the correction $4\cdot4=16$ for $n\ge4$. See [Seams](Proofs/Seams.lean).

In round 3 some boundary tips coincide. Direct evaluation of the growth rules gives $a(3)=8, b(2)=2, c(3)=c(5)=4$. The count is $8+16=4\cdot2+2\cdot4+2\cdot4$. Lean checks this base case in its kernel.

## 5. Recover the exact OEIS formula

With offset zero, [A010694](https://oeis.org/A010694) alternates 2 and 4. Thus $d(n)+d(n+1)=6$, and the combined adjustment is $-4\cdot6+8=-16$. Substitution into the count gives

$$
a(n)=4(b(n-1)-d(n))+2(c(n)-d(n+1))+2(c(n+2)-d(n+1))+8
\quad(n\ge3).
$$

The differences here are signed. At $n=3$, $b(2)-d(3)=-2$. Truncating this difference to zero would change the question.

The theorem is [Mosaic.A194271_formula](Proofs/Identity.lean). It does not assume the power-of-two result, any wedge conjecture or a table of sequence values.
