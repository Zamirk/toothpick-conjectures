# Why round 56 gives 392

**Finding.** The standard endpoint interpretation of [A194270](https://oeis.org/A194270) gives 392. [A194271](https://oeis.org/A194271) lists 376. Its own conjectured formula gives 392. The discrepancy does not concern a power of two plus two. This audit cannot identify how 376 entered the table.

## Reproduce

Run `python3 -B audit.py` from this directory. The script reads `../data/A*.seq`. An optional argument specifies another directory with the corresponding files from [the OEIS data repository](https://github.com/oeis/oeisdata/tree/main/seq). The recorded run is in `checks.txt`. The table snapshots use A194270 revision 101, A194271 revision 35, A194441 revision 21, A194443 revision 22 and A010694 revision 66.

For an independent geometric check, run `python3 -B compare.py /path/to/applegate.html` with Node.js available. Use a copy of [David Applegate’s OEIS animation](https://oeis.org/A139250/a139250.anim.html). The script checks the exact source digest before evaluating the calculation. Applegate’s lattice points mark segment midpoints on a doubled grid. To recover the endpoints, take each of the two neighboring points in the animation coordinates, add (1,1) and divide both coordinates by two. This normalization puts the seed at (0,0) to (1,1). All 7,757 edges agreed on both endpoints and their birth stage through 56.

## Rule interpretation

Start with the edge (0,0) to (1,1). A source is an endpoint of an edge from the preceding round with degree one in the entire existing figure. Turn the incoming direction by ±45° to propose the two outgoing edges. This makes each angle measured from the source back to its parent 135°. Use the nearest lattice point in each direction. Compute all proposals before changing the figure. Permit common endpoints, including contact with an older vertex. Count reciprocal proposals as one undirected edge. Reject crossings of open interiors and forbid overlaps.

A grid edge of either permitted length has no lattice point in its interior. Two distinct edges can only cross inside a unit square, in which case both are diagonals with the same midpoint. A source has only one existing incident edge and proposes in two different directions from it. Neither proposal can overlap any existing edge.

**Parity for all rounds.** At round 1 both fresh tips have even coordinate sum. An axis step flips the parity and a diagonal preserves it. As the edge types alternate, each fresh tip at round n has coordinate sum congruent to floor(n/2) modulo two. Hence simultaneous diagonal proposals cannot cross. Their sources would have opposite parities on different diagonals of one square. Similarly, axis steps cannot have reciprocal proposals. Every even round therefore adds two distinct edges per source under these rules.

## Count the tips

The simulation reproduces every A194270 total through its last listed stage 47 and every A194271 entry from 0 through 55.

1. Round 55 starts with 196 sources and 392 directed proposals. Twenty pairs propose the same edge from opposite ends. Of the 372 distinct edges, 40 would cross diagonals from round 49. That leaves 332.
2. Of these 332 edges, 20 connect two sources, 100 reach 50 previously unoccupied points in pairs, and 16 end at older vertices. The remaining 196 each create a fresh tip.
3. Round 56 adds 392 distinct axis edges by parity. Of these, 48 end at older vertices and 132 reach 66 fresh locations in pairs. Those are endpoint contacts. None of the 392 edges has an interior conflict.

The formula gives the same count from the printed values [A194441](https://oeis.org/A194441)(55) = 64, [A194443](https://oeis.org/A194443)(56) = 60 and (58) = 16, and [A010694](https://oeis.org/A010694)(56) = 2 and (57) = 4. Thus 4(64 − 2) + 2(60 − 4) + 2(16 − 4) + 8 = 392. The formula agrees with the simulation for every tested n from 3 to 56. This check uses the auxiliary tables and gives no general proof.

## Alternative conventions

| Change | First difference from standard |
|---|---|
| Reject simultaneous arrivals at one new point | Round 4 gives 12 instead of 16 |
| Reject reciprocal proposals or prohibit every old destination | Round 5 gives 20 instead of 22 |
| Allow crossings of earlier diagonals | Round 15 gives 66 instead of 50 |
| Forbid landing at vertices of degree at least two | Round 19 gives 44 instead of 48 |
| Reject a whole fork if either arm is blocked | Same geometry through 56 |
| Retry all degree-one points, or forbid landing on an exposed point other than a reciprocal proposal | Each gives the same geometry through 56 |
| Allow simultaneous crossings or use a preferred diagonal | Same geometry by parity |

For any policy that only deletes proposals from the standard batch, matching all the earlier counts forces the same earlier geometry by induction. At each step equality of the size of a subset with the size of the whole batch forces equality of the sets.

The 196 forks at round 56 have only seven patterns if we record the incoming direction, all old incident edges at both destinations, and all simultaneous arrivals there, up to translation, quarter-turns and reflection. Their frequencies at 56 are 64, 32, 16, 44, 12, 20 and 8. They first appeared in even rounds 2, 4, 6, 8, 14, 24 and 28, respectively. All arms were accepted then. A uniform, symmetry-respecting rule deleting arms based on those contacts alone cannot explain the discrepancy.

The last eight forks each reach one old point and one new point. Suppressing them would remove 16 edges. For example, (35,2) reaches (34,3) at 55. This source reaches (33,3) and (34,4) at 56. The former already has two edges from round 33 and one from 48. The latter was vacant. This same contact pattern occurred at 28. The arithmetic coincidence does not establish that the eight forks were omitted.

## Independent reproduction

[Review 340430](https://github.com/lefttosolve2/open-math-agents/issues/340430) had already reported 392. We ran [Applegate’s OEIS generator](https://oeis.org/A139250/a139250.anim.html) independently. The [edge comparison](compare.py) checked all 7,757 undirected segments through round 56, including endpoints and birth times. They all agree. The [direct replay](applegate.csv) also gives 376 at round 64. That coincidence cannot establish an indexing error.
