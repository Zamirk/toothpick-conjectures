# Reproduce the results

Use a shell in the root of a local copy. No problem account or submission service is involved.

| Command | Scope | Requirements |
|---|---|---|
| `./verify` | Fresh build and kernel replay of every proof module, including the joint theorem | Bash, Git, Python 3.10+, [elan](https://github.com/leanprover/elan), network for public dependencies |
| `./verify --power` | Question 1 alone, including the plus-sign boundary proof | Same as `./verify` |
| `./verify --formula` | Question 2 alone, including the triangle definitions | Same as `./verify` |
| `./verify --offline` | Same build and replay with existing dependencies | Lean 4.33.1, leanchecker, Python, Mathlib v4.33.1 already on `LEAN_PATH` |
| `./verify --sources` | Source digests, import closure, scan for placeholders | Bash and Python |
| `./test` | Source checks, model comparisons, figures, local links and Pages package | Bash, Python 3.10+ and Node.js 20+ |

## Lean verification

The [current verification record](cleanup.txt) covers a fresh build of all 35 proof files. The [boundary audit](../provenance/shell-check.txt) lists the eleven files reconstructed from upstream sources, with their hashes, line counts and warnings. Both conjecture statements and the growth models are unchanged.

Choose at most one theorem flag. Combine it with `--offline` to reuse installed dependencies or `--sources` to inspect the selection without compiling. For example, `./verify --formula --sources` checks the full source manifest and reports 20 selected modules and 14 required axiom reports. The power proof selects 23 modules and 7 reports. The two proofs share nine modules.

The [wrapper](../verify) uses the [Lean pin](../lean-toolchain) and [Mathlib release](../lakefile.toml). It skips the full Mathlib cache download at update time and asks for the imports of these proofs and their dependencies. Allow several GB of space for a new Lean and Mathlib installation. Shell modules account for most of the build time. By default the script runs one job at a time. On a machine with ample memory, set `JOBS=2` to allow two independent modules to run together.

The [verifier](../scripts/verify.py) checks the source [manifest](../Proofs/SHA256SUMS), follows every local import from the chosen theorem (by default [Both](../Proofs/Both.lean)) and copies the source into an empty temporary directory. It compiles each module with Lean and requires a successful `leanchecker -v` replay before moving to dependent modules. It checks all required axiom reports for that selection. The joint build checks both final theorems and their conjunction. The temporary directory is discarded on exit. Keep old project objects off `LEAN_PATH` when using the offline mode.

The accepted assumptions are `propext`, `Classical.choice` and `Quot.sound`. Kernel replay uses Lean’s own kernel again. The build trusts Lean and its dependencies. The source scan supplements those checks. It is possible for correct proofs to trigger style or unused-tactic warnings.

| Earlier records | What they show |
|---|---|
| [Full local build](lean.txt) | All 34 modules compiled from source and replayed in one run, followed by 20 axiom reports |
| [Joint theorem](both.txt) | Exact statement of both conjectures, axiom report and replay |
| [First proof](power.txt) | Original 22 modules, including the plus-sign boundary results |
| [Second proof](formula.txt) | Original 20 modules, including nine shared by both proofs |
| [Source and model audit](../Audit.md) | Meaning of the triangle definitions, independent checks and interpretation limits |

The repository includes each shared module once, plus the joint theorem, giving 35 modules. The recorded joint build ran `./verify --offline` against preinstalled Lean and Mathlib, excluding prebuilt project modules. The default command uses Lake only to prepare that environment. Use the wrapper for proof verification. The Lake package alone only declares dependencies. If you deliberately edit a proof, review the source diff and regenerate the manifest before a fresh full build.

```sh
(cd Proofs && export LC_ALL=C && shasum -a 256 *.lean > SHA256SUMS)
./verify
```

## Numerical checks

The [simulator tests](../scripts/test-growth.js) run the JS geometry and a separate Python implementation over every displayed round. They compare endpoints, incoming directions, wedge placements, the special base case and totals from Applegate’s generator. The [finite comparison](../checks/check_charts.py) also checks translated sets in the plus-sign process. The [triangle audit](../checks/boundaries.py) compares five rule choices with the snapshots. The [data checks](../checks/values.py) preserve the discrepancy at round 56.

To reproduce the longer [recorded geometry test](../checks/Finite.txt), run

```sh
python3 -B checks/check_charts.py 514
```

The optional comparison to the original generator is described in [prior work](../PRIOR.md#reproduce-the-independent-finite-check). For the image comparison on macOS, supply the four drawings linked in [the source audit](../Audit.md) as 062.jpg, 063.jpg, 064.jpg and 066.jpg in one folder.

```sh
cd checks
/usr/bin/clang scan.c -framework CoreFoundation -framework CoreGraphics -framework ImageIO -o scan
python3 -B measure.py /path/to/drawings
```

To regenerate the standalone Lean evaluations after setting up the dependencies with `./verify`, run this from the repository root. The evaluator computes 392 at round 56. This is a separate finite check.

```sh
lake env bash -eu -c '
  cd Proofs
  build=$(mktemp -d)
  trap "rm -rf -- \"$build\"" EXIT
  export LEAN_PATH="$build:${LEAN_PATH:-}"
  for m in Common Base Plus WedRules Single Actual; do
    lean -j1 -DElab.async=false -o "$build/$m.olean" "$m.lean"
  done
  lean -j1 -DElab.async=false ../checks/WedEval.lean > "$build/WedEval.log"
  python3 -B ../checks/WedAudit.py "$build/WedEval.log" ../data
  lean -j1 -DElab.async=false ../checks/Increment.lean
'
```

## Regenerate the illustrations

Run `node scripts/figures.js` from the root to redraw the six SVGs. Open [the print source](../notes/illustrated.html) in Chrome and print to PDF with A4 paper, no margins, background graphics on and browser headers and footers off. The included PDF uses Georgia and Arial. Check all four pages after printing since fonts and print engines vary.

## Preview the interactive pages

Open the [growth explorer](../explorer/index.html) or [proof walkthrough](../explorer/proof.html) directly in a modern browser. To build a self-contained folder for a static host, run the following with a new destination path.

```sh
python3 -B scripts/site_build.py dist
```

Open `dist/index.html` or `dist/proof.html`. This offline command copies the two pages, their stylesheets, four scripts and the illustrated PDF. Both pages use relative paths and load no third-party content.

The [walkthrough test](../scripts/test-walkthrough.js) compares both translated regions, interior tip directions in the right quarter and the shared zigzag at each diagonal round from 2 through 33. At rounds 9, 17 and 33 it also checks the coordinates and sole neighbors of all 16 tips against [the classification](../Power.md#4-count-one-quarter-of-the-tips), then checks the 32 new edges. These are finite display checks.

An optional [browser test](../scripts/test-browser.cjs) exercises playback, each wedge layer, zoom, panning, the chart and the five proof steps at four screen widths. It compares the overlaid edges in screen coordinates after the SVG transforms. With Chrome and `playwright-core` 1.54.2 available to Node, run `node scripts/test-browser.cjs dist/index.html`. This check also rejects external page requests. The simulator itself has no package dependencies.

[Lean verification](../.github/workflows/verify.yml) runs on pushes, pull requests and manual dispatch in a GitHub repository with Actions enabled. [Pages deployment](../.github/workflows/pages.yml) is separate. It requires a manual run on main with the publish input selected and GitHub Pages configured for GitHub Actions. A push alone cannot deploy this workflow. See [GitHub’s Pages workflow documentation](https://docs.github.com/en/pages/getting-started-with-github-pages/using-custom-workflows-with-github-pages).
