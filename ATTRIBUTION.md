# Attribution and scope

Samir Kahvedzic directed this investigation and selected the two questions. OpenAI Codex carried out the source search, developed arguments, wrote and adapted Lean code, ran checks and prepared the exposition and explorer. The project includes substantial earlier work. No claim of priority, independent peer review or endorsement is made.

The first proof uses a previously formalized boundary theorem. The second uses the regional comparisons but does not import that boundary theorem. Lean checks the explicit mathematical models. [Comparing those models with the original descriptions](Audit.md) requires interpretation.

## Original problem and data

- [Omar E. Pol, A194270](https://oeis.org/A194270) defines the process. [A194271](https://oeis.org/A194271) defines its increments and poses both conjectures. Both date from 2011. See also the [OEIS source repository](https://github.com/oeis/oeisdata/tree/main/seq).
- [David Applegate’s OEIS animation](https://oeis.org/A139250/a139250.anim.html) includes a generator for this exact seed. The calculation harness reads the A194270 implementation in normal mode. It checks a digest before evaluating the relevant functions. The animation page itself is not included.
- The [data folder](data) contains the numeric, offset and revision fields from the two entries and from [A194441](https://oeis.org/A194441), [A194443](https://oeis.org/A194443) and [A010694](https://oeis.org/A010694). These excerpts of the OEIS Foundation’s database are provided under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). The values have not been corrected or extended in those files.
- [Issue 340430](https://github.com/lefttosolve2/open-math-agents/issues/340430) records the round 56 discrepancy before this investigation. For the other search results and their limitations, see [Prior work](PRIOR.md).

## Lean dependencies and changes

Both proofs use earlier work extensively. The sources below are from the public [open-math-agents repository](https://github.com/lefttosolve2/open-math-agents) under its [Apache 2.0 license](LICENSE). Comments within the files retain the contributing authors and more detailed upstream references.

| Local sources | Provenance and changes |
|---|---|
| [Base](Proofs/Base.lean) | The [A194435 definitions](https://github.com/lefttosolve2/open-math-agents/blob/a9be4ed30f90dbf56b33f1bf7da81c58718220ff/statements/oeis-a194435.lean) credited to @sturdy4days, drawing on @julianibarz. The imports use [Common](Proofs/Common.lean). The original unproved theorem is omitted. Its four-diagonal seed is unrelated to the definition of the target graph. |
| [Plus](Proofs/Plus.lean) | The [H2 comparison library](https://github.com/lefttosolve2/open-math-agents/blob/a9be4ed30f90dbf56b33f1bf7da81c58718220ff/proofs/oeis-a194435.R1.H2.R1.H2.lean) in @DoyeonKim3604’s [PR 266994](https://github.com/lefttosolve2/open-math-agents/pull/266994), through the axial tip classification. We use its plus seed, basic geometry, parity lemmas and boundary analysis. The adaptation localizes imports and shares identical Lean settings within each namespace. It omits the separate comparison with the X seed. |
| [Shell](Proofs/Shell.lean) and its ten supporting modules | The axial part of the same PR at commit `a9be4ed30f90dbf56b33f1bf7da81c58718220ff`. The nine upstream inputs retain original URLs and file hashes. The extraction keeps the H1 goal, two reductions and six proofs. It isolates namespaces, replaces repository-generated imports, shares definitions between Shell12 and Shell13, and supplies explicit proof terms at the root. This work builds on earlier [A194433](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a194433.R1.H1.R1.lean) and [A194443](https://github.com/lefttosolve2/open-math-agents/pull/263293) work. |
| [Single](Proofs/Single.lean), [Walls](Proofs/Walls.lean), [Transfer](Proofs/Transfer.lean) | Parts adapt the local invariants, parity proof, and region-comparison method in the H2 source above. Changes include removing the quarter-turn hypothesis, using the single diagonal, deriving its own extreme paths and symmetries, handling the center, comparing different regions, and proving an exact 16-tip classification. The single-diagonal proof reuses the common age and parity definitions and two diagonal lemmas from Plus. |
| [Actual](Proofs/Actual.lean), [Holes](Proofs/Holes.lean), [PlusTwo](Proofs/PlusTwo.lean), [Count](Proofs/Count.lean), [Dyadic](Proofs/Dyadic.lean), [A194271](Proofs/A194271.lean) | The fresh-vertex model, finite barriers, two further steps of the plus process, distinct edge count and assembly of the single-seed theorem in this investigation. All use the shared grid definitions. |

The distinction between an open PR and a mathematical assumption matters. The proof uses the Lean declarations themselves. A repository status, a reviewer’s judgment, and any claimed proof of another OEIS problem are not inputs to the theorem. No exclusivity or priority is asserted.

## The triangle identity

The wide and narrow growth conventions follow the coordinate models credited to @chikchikchak and @sturdy4days in [PR 262196](https://github.com/lefttosolve2/open-math-agents/pull/262196) and [PR 263293](https://github.com/lefttosolve2/open-math-agents/pull/263293). See [WedRules](Proofs/WedRules.lean) for the fixed origin and the coordinate change. The additional modules compare the independent processes, match edge sets, handle reciprocal proposals and prove the exact overlap. The [audit](Audit.md) describes the two further OEIS data excerpts, [A194440](https://oeis.org/A194440) and [A194442](https://oeis.org/A194442), under the same CC BY-SA 4.0 terms. The diagrams were generated from the growth models for this project.

## License

Samir Kahvedzic licenses this project's original contributions under the [Apache License 2.0](LICENSE). These include the Lean proofs, verification scripts, interactive explorer, written notes and diagrams. The [verification workflow](.github/workflows/verify.yml) follows the setup in [Zamirk/prime-colourings-lean](https://github.com/Zamirk/prime-colourings-lean).

The [upstream Lean code](#lean-dependencies-and-changes) retains its Apache 2.0 license and contributor credits. The [seven OEIS excerpts](data/README.md) remain under the OEIS Foundation's [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/) terms.

## Reconstruct the boundary proof

[ShellFrontier](Proofs/ShellFrontier.lean) holds one copy of the grid definitions and frontier lemmas used in Shell12, Shell2 and Shell3. Of 165 theorem blocks in the three inputs, 98 are distinct. The extractor verifies that the seed definitions match and rejects differing proofs with the same name.

Before combining those files, the extractor groups repeated Lean settings in five inputs. It checks that restoring the settings before each of the 310 lemmas reproduces the original blocks exactly.

In six files, the extractor also removes 705 redundant `section` wrappers. Each enclosed a single namespace, which already scopes its own commands. Of those namespaces, 48 contained no declarations and were omitted.

The [extraction script](provenance/extract.py) reconstructs the axial dependency from SHA-256-pinned sources. To compare it independently, run it from a new empty directory, supplying the path to a saved PR diff or using `--fetch`. The latter downloads public source files. The script writes Lean files into its working directory. Rebuilding the included proof requires no GitHub problem repository.
