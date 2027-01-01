# Verification record

**The unrestricted theorem passed Lean 4.33.1.** The final module [A194271.lean](Proofs/A194271.lean) imports the proof of the auxiliary boundary result and applies the single-seed reduction to it. The [original build record](verification/power.txt) includes the statement printed by Lean, proof dependencies and source checks.

```lean
theorem Toothpicks.A194271 :
    ∀ (k : ℕ), 3 ≤ k → Toothpicks.a (2 ^ k + 2) = 32
```

The companion theorem `Toothpicks.exposed` states an equivalence for every grid point and every possible predecessor. It specifies all 16 fresh tips at time $2^k+1$. Neither theorem assumes a bound on the number of rounds, any sequence values, or any conjecture about a related process.

## Model audit

The statements refer to [Actual.lean](Proofs/Actual.lean). The model interprets [Pol’s A194270](https://oeis.org/A194270) using the endpoint conventions of [Applegate’s linked generator](https://oeis.org/A139250/a139250.anim.html). The source is not a formal specification, so the interpretation is a separate human judgment.

| Source feature | Implementation and checks |
|---|---|
| Start with an empty infinite square grid and one diagonal at round 1 | `graph 0` is empty. `graph 1` contains only the edge from (0,0) to (1,1). Points are pairs of unbounded integers. Translation and reflection fix this choice of seed without affecting the counts. |
| Old generation’s exposed endpoints | `propose past now` takes the vertices of the current graph absent from its predecessor and requires one current neighbor. Neither seed end is suppressed. A point hit twice at birth or an earlier vertex reached again cannot grow as a fresh tip. |
| Two elements at 135° | In [Base.lean](Proofs/Base.lean), an axial direction (1,0) gives (1,1) and (1,−1). A diagonal (1,1) gives (1,0) and (0,1). Signs and coordinate swaps give all other directions. The 45° forward turn is measured as 135° relative to the old stick pointing back. [Single.lean](Proofs/Single.lean) checks that the steps remain unit grid edges or unit-square diagonals. |
| Shared endpoints, duplicate proposals, crossings | Endpoints may coincide. `mkEdge` orders the ends and the finite set merges equal undirected edges. A new edge cannot reuse occupied space. `batch` rejects an old edge or a diagonal whose opposite is present, and tests for mutually crossing free proposals. Each legal edge is retained independently. The [round 56 audit](checks/round56.md) tests alternatives. |
| Simultaneous growth | Every proposal uses the same graph. The entire batch is added in one union. The parity and age lemmas imply that opposite diagonals never compete in the same round. |
| Number added, with offset zero | `Toothpicks.a` subtracts the previous total from the new total, exactly as in [A194271](https://oeis.org/A194271). `same_count` proves that this equals the number of accepted new edges. |

The auxiliary calculation `Single.S` revisits all degree-one points. A previously blocked candidate cannot become free as old obstacles accumulate. The formal lemmas `agree`, `same_graph` and `same_count` verify the agreement between implementations at every stage. No equivalence to the JavaScript source is assumed in Lean.

## Dependency and assumption audit

1. [ShellGoal](Proofs/ShellGoal.lean) states an auxiliary fact about a **four-arm axial cross** just before powers of two. [Shell](Proofs/Shell.lean) supplies the proof from six auxiliary proofs and two reductions adapted from [PR 266994](https://github.com/lefttosolve2/open-math-agents/pull/266994). The cross is used for comparison. [Dyadic](Proofs/Dyadic.lean) checks its seed, initial state and step operation by definitional equality.
2. [PlusTwo](Proofs/PlusTwo.lean) analyzes two additional steps from that cross. [Walls](Proofs/Walls.lean), [Holes](Proofs/Holes.lean) and [Transfer](Proofs/Transfer.lean) prove the comparison and classify the single-stick tips. [Count](Proofs/Count.lean) proves that all 32 proposals are distinct and accepted. The proof of `dyadic` takes the auxiliary theorem as an explicit premise.
3. [A194271](Proofs/A194271.lean) discharges that premise with `Shell.checked`. The two final theorems use only `propext`, `Classical.choice` and `Quot.sound`. These are propositional extensionality, classical choice and quotient soundness. A declaration using an unproved placeholder would introduce `sorryAx`, which is absent.
4. The first proof uses 23 Lean files. Three parts of the boundary proof now import the same [grid and frontier lemmas](Proofs/ShellFrontier.lean). The combined [source manifest](Proofs/SHA256SUMS) records SHA-256 digests. Source inspection also checked for custom axioms, placeholders, kernel bypasses and native decision shortcuts. Finite base cases use ordinary proof terms or Lean’s kernel decision procedure. The [auxiliary audit](provenance/shell-check.txt) records the long dependency separately.
5. All 23 modules passed individual replays with `leanchecker -v <module>`. This sends each module’s declarations back through Lean’s kernel using its imports. It is an additional check with the same kernel. The Mathlib and Lean distributions are trusted dependencies.

The source-only audit complements the compiler. Some modules emit nonfatal style and unused-tactic warnings, listed by count in the build record. They do not supply logical assumptions. Local verification called the Lean 4.33.1 binary directly with cached Mathlib v4.33.1 dependencies. A separate clean Lake installation was not tested. The [rebuild instructions](README.md#verify-the-proofs) describe the setup for the same sources. The [combined build](verification/cleanup.txt) also replayed these modules from a fresh build of both proofs.

## Finite evidence and priority

The formal model’s [first 20 increments](checks/Replay.txt) agree with the listed terms. This separate [evaluation](checks/Replay.lean) is outside the proof. An independent Python simulation and the original OEIS generator agree on all 7,757 individual sticks through round 56, including each birth round. They give 392 there. The OEIS entry lists 376. Neither the finite check nor the theorem explains why 376 was printed.

This record covers the power-of-two question. The [companion audit](Audit.md) covers the all-round proof and its wedge conventions. See [Both.lean](Proofs/Both.lean) for the conjunction. The [search record](PRIOR.md) found no earlier proof of the unrestricted single-stick theorem. The search cannot certify priority. See [Sources](ATTRIBUTION.md) for the substantial earlier mathematics and code used.
