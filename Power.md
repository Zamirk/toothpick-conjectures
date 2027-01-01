# Why 32 sticks appear

Omar E. Pol’s [A194271](https://oeis.org/A194271) counts the sticks added to [A194270](https://oeis.org/A194270) each round. The question concerns rounds 10, 18, 34, 66 and so on.

**The key is the round just before the count.** At round $2^k+1$, exactly 16 newly reached points have just one incident stick. Each has a diagonal coming in and can send out two ordinary sticks. That gives $16\times 2=32$ new sticks.

![The teal dots mark 16 tips from the previous round. They produce the 32 orange edges shown at rounds 10, 18 and 34.](figures/powers.svg)

The difficult part is ruling out extra tips inside the figure. We do this by comparing pieces of the figure with a second pattern, grown from a plus sign. The comparison uses that pattern at two different ages. It works round by round, so an interior tip cannot escape the count.

This is a guide to the proof, with the longer auxiliary argument in the linked Lean files. The [verification record](Verification.md) identifies the theorem, its dependencies and the scope of the checks.

**Try the comparison.** Open [the walkthrough](explorer/proof.html) from a local copy. Slide the two regions into place, follow the shared boundary and reveal all 32 branches. The expandable text under each diagram connects the examples to the proof below.

## 1. The model

Start with the single segment from $(0,0)$ to $(1,1)$. A *fresh tip* is a vertex absent before this round and incident to exactly one stick after the round. Both ends of the first stick qualify. From each fresh tip, turn the incoming direction by 45° to either side and go to the nearest grid point. This makes an angle of 135° measured back toward the parent.

All proposals use the same old figure. Identical undirected edges merge. Old edges cannot be duplicated. Any intersection of two distinct open interiors must involve opposite diagonals of one unit square, so the two ends of the opposite diagonal provide a complete crossing test. Touching a vertex is legal. A shared landing does not give a new tip.

Induction shows that every new edge is diagonal at odd rounds and axial at even rounds. Every fresh tip at round $t$ has $x+y\equiv\lfloor t/2\rfloor\pmod 2$. The two possible diagonals of a square have opposite colors, so proposals from one round cannot cross one another. A blocked tip cannot become productive later because its old blockers remain. The Lean proof also checks the equivalence between considering all exposed tips and considering only fresh tips. See [Actual.lean](Proofs/Actual.lean) and [Single.lean](Proofs/Single.lean).

![Two arrivals stop a point. Duplicate proposals give one edge. An interior crossing is rejected.](figures/contacts.svg)

## 2. A comparison process

Write $S_t$ for the actual figure. Write $P_r$ for the same growth rule with four initial unit sticks from the origin along the axes at round 1. Put $d=2^k=2m$ with $k\ge3$, hence $m\ge4$.

The crucial earlier result concerns **the plus sign**. At time $d-1$, each fresh tip of $P$ lies on the boundary of the square $\max(|x|,|y|)=d-1$. This is the axial lemma in [DoyeonKim3604’s PR 266994](https://github.com/lefttosolve2/open-math-agents/pull/266994), building on the [A194433 work](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a194433.R1.H1.R1.lean) and [PR 263293](https://github.com/lefttosolve2/open-math-agents/pull/263293).

That result is substantial. Its proof breaks the growing regions into two kinds of smaller regions bounded by zigzags. A simultaneous induction proves when growth within each smaller region stops. The [shell reduction](Proofs/ShellR.lean) combines the resulting bounds and [Shell.lean](Proofs/Shell.lean) assembles the auxiliary proofs. The exact geometric conclusion used here is [H1](Proofs/ShellGoal.lean).

Here is how that result determines the tips one round later. At the odd round $d-1$, every tip on the right edge of that square must have arrived horizontally from the left. It had to move right on every step to get there. Both outgoing diagonals therefore land in column $d$. The same holds on the other three sides. This rules out any fresh tip inside the next square.

To count tips in the rightmost column, track their heights. Initially the only height is 0. An axial step to the next column copies the heights. A diagonal step sends a height $y$ to $y-1$ and $y+1$. Two arrivals give degree two, so only heights reached once survive. The next column was empty, and a crossing with an old diagonal there is impossible.

Two successive updates of the heights by $\pm1$ have the same effect as one update by $\pm2$. The two ways of returning to the starting height cancel modulo two. Repeating this doubling shows that $m=2^{k-1}$ diagonal updates from height 0 leave exactly $-m$ and $m$. There have been exactly that many diagonal rounds by time $d$. Including the other sides, this gives

$$
(\pm d,\pm m),\qquad (\pm m,\pm d)
$$

as fresh tips of $P_d$. All signs are independent. See `plusTips` and `ray` in [Plus.lean](Proofs/Plus.lean). This controls one comparison region. The other needs $P_{d+2}$.

## 3. Two exact comparisons

![At round 9, the two highlighted regions agree with translated parts of the plus sign at rounds 8 and 10.](figures/comparison.svg)

For a point $p=(x,y)$, set $A=x+2y$ and $B=2x+y$. In each row below, for **every** $t\ge2$, an edge with both endpoints in the indicated region belongs to $S_t$ exactly when its translated edge belongs to the indicated plus figure.

| Region of the single stick | Translate each endpoint to | Figure |
|---|---|---|
| $A\ge3,\ B\ge3$ | $(x-1,y-1)$ | $P_{t-1}$ |
| $A\le4,\ B\ge-1,\ x-y\ge2$ | $(x+1,y-2)$ | $P_{t+1}$ |

The regions overlap along a zigzag. Their reflected copies cover the other directions, except for a few central points that never become tips. The proof of this table in [Walls.lean](Proofs/Walls.lean) and [Transfer.lean](Proofs/Transfer.lean) uses the following observations.

1. **The shared boundary is forced.** In the eastern direction its vertices are $L(i)=(i,1-\lfloor(i-1)/2\rfloor)$. A point reached at time $t\ge1$ satisfies $x\le t$ and $x-y\le t-1+\lfloor(t-1)/2\rfloor$. The point $L(t)$ attains both bounds. For $t\ge2$ its only possible incoming edge is from $L(t-1)$, and that edge is available. The next edge makes the old vertex ineligible. In either translation the same path becomes $(j,-\lfloor j/2\rfloor)$ in the plus figure, with $j=t-1$ or $t+1$. The other boundaries follow by symmetry.
2. **No stick can jump across the boundary.** A jump from $A\ge5$ to $A\le2$ must go from level 5 to level 2. In the relevant region this diagonal would cross the forced edge $L(x)L(x-1)$, already present by the time the vertex with first coordinate $x$ appears. The reflected and translated tests give the same obstruction. Hence all neighbors of a point far enough inside lie in the compared region. For a proposed diagonal from that interior, its two opposite corners lie there too. This matters because those corners decide whether the edge crosses an existing stick.
3. **The exceptional central points stay empty.** In $S$, the four points with $1\le x\le2$ and $-1\le y\le0$, and their coordinate swaps, never occur. In the second comparison, only the three with $x-y\ge2$ need to stay empty after translation. At times 5 and 6 respectively, each possible source into these empty sets is itself in the set, is already old, or would have to cross a fixed diagonal. These facts persist by induction. [Holes.lean](Proofs/Holes.lean) checks the finite starting cases from the actual rule.
4. **Induct on the round.** The two comparisons start with $S_2$ against $P_1$ and $P_3$. In the interior, corresponding points have the same neighbors, directions and crossing tests. On the boundary we know the exact single-neighbor times and both outgoing arms are clear. At the exceptional points nothing grows. Thus each possible accepted edge inside the region agrees in the next round, regardless of which endpoint proposed it. This proves `matchesAll`. Applying it at two successive times proves `transfer` for fresh tips.

The precise interiors used for fresh tips are $A,B\ge5$ in the first region and $A\le2, B\ge1, x-y\ge4$ in the second.

## 4. Count one quarter of the tips

By swapping coordinates and reflecting in the midpoint of the seed, every candidate can be moved into $x\ge y,\ x+y\ge1$. At $t=d+1$, the following are exactly the pairs in that quarter.

| Fresh tip | Its unique neighbor | Reason |
|---|---|---|
| $(2m+1,m+1)$ | $(2m,m)$ | The outer tip of $P_d$ |
| $(2m+1,1-m)$ | $(2m,2-m)$ | The boundary point $L(d+1)$ |
| $(2m,-m)$ | $(2m-1,1-m)$ | First inside branch of $P_{d+2}$ |
| $(2m-2,-m)$ | $(2m-1,1-m)$ | Second inside branch of $P_{d+2}$ |

For the last two rows, in the southeast part of $P_d$ start at $(d,-m)$ and its reflection across $x=-y$. From the former the first step reaches $(d+1,-m)$ and $(d,-m-1)$. Only the latter sends its next two branches into the strict sector $x+2y\le-1,\ 2x+y\ge1$. They land at $(d\pm1,-m-2)$. The reflection supplies the other two in the sector.

There is no earlier visit to these targets. At time $r$ in the plus figure, $x-y\le r+\lfloor r/2\rfloor$. This excludes visits through time $d$. The list of first-step arrivals rules out a visit at $d+1$. The crossing and uniqueness checks, including the smallest case $m=4$, are in [PlusTwo.lean](Proofs/PlusTwo.lean). Translating back and imposing the quarter inequalities leaves exactly the two rows shown.

For example, at $k=3$ we have $m=4$. The four tips at round 9 in the chosen quarter are $(9,5),(9,-3),(8,-4),(6,-4)$. The last two have the same parent $(7,-3)$. No fifth tip occurs there.

The four symmetries are the identity, coordinate swap, $(x,y)\mapsto(1-x,1-y)$, and their composition. All 16 source pairs are distinct. Their incoming edges are diagonal, so both new arms are axial and cannot cross an old edge. An edge proposed twice in reverse would require two source points of opposite checkerboard color. All sources have the same color. Consequently [Count.lean](Proofs/Count.lean) gives

$$
\boxed{a(2^k+2)=4\cdot4\cdot2=32\quad(k\ge3).}
$$

The argument is independent of the [second proof](Formula.md) of the identity involving [A194441](https://oeis.org/A194441) and [A194443](https://oeis.org/A194443). The [round 56 audit](checks/round56.md) and [prior-work search](PRIOR.md) address separate questions.
