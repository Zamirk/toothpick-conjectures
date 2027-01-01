# Reproduce the results

Use a shell in the root of a local copy. No problem account or submission service is involved.

| Command | Scope | Requirements |
|---|---|---|
| `./verify` | Fresh build and kernel replay of every proof module, including the joint theorem | Bash, Git, Python 3.10+, [elan](https://github.com/leanprover/elan), network for public dependencies |
| `./verify --offline` | Same build and replay with existing dependencies | Lean 4.33.1, leanchecker, Python, Mathlib v4.33.1 already on `LEAN_PATH` |
| `./verify --sources` | Source digests, import closure, scan for placeholders | Bash and Python |
| `./test` | Source checks, model comparisons, figures, local links and Pages package | Bash, Python 3.10+ and Node.js 20+ |

## Lean verification

The [wrapper](../verify) uses the [Lean pin](../lean-toolchain) and [Mathlib release](../lakefile.toml). It skips the full Mathlib cache download at update time and asks for the imports of these proofs and their dependencies. Allow several GB of space for a new Lean and Mathlib installation. Shell modules account for most of the build time. By default the script runs one job at a time. On a machine with ample memory, set `JOBS=2` to allow two independent modules to run together.

The [verifier](../scripts/verify.py) checks the source [manifest](../Proofs/SHA256SUMS), follows every local import from [Both](../Proofs/Both.lean) and copies the source into an empty temporary directory. It compiles each module with Lean and requires a successful `leanchecker -v` replay before moving to dependent modules. It checks all required axiom reports, including the two final theorems and their conjunction. The temporary directory is discarded on exit. Keep old project objects off `LEAN_PATH` when using the offline mode.

The accepted assumptions are `propext`, `Classical.choice` and `Quot.sound`. Kernel replay uses Lean’s own kernel again. The build trusts Lean and its dependencies. The source scan supplements those checks. It is possible for correct proofs to trigger style or unused-tactic warnings.

| Record | What it shows |
|---|---|
| [Full local build](lean.txt) | All 34 modules compiled from source and replayed in one run, followed by 20 axiom reports |
| [Joint theorem](both.txt) | Exact statement of both conjectures, axiom report and replay |
| [First proof](power.txt) | Original 22 modules, including the plus-sign boundary results |
| [Second proof](formula.txt) | Original 20 modules, including nine shared by both proofs |
| [Source and model audit](../Audit.md) | Meaning of the triangle definitions, independent checks and interpretation limits |

The repository includes each shared module once, plus the joint theorem, giving 34 modules. The recorded joint build ran `./verify --offline` against preinstalled Lean and Mathlib, excluding prebuilt project modules. The default command uses Lake only to prepare that environment. Use the wrapper for proof verification. The Lake package alone only declares dependencies. If you deliberately edit a proof, review the source diff and regenerate the manifest before a fresh full build.

```sh
(cd Proofs && export LC_ALL=C && shasum -a 256 *.lean > SHA256SUMS)
./verify
```

## Numerical checks

The [simulator tests](../scripts/test-growth.js) run the JS geometry and a separate Python implementation over every displayed round. They compare endpoints, incoming directions, wedge placements, the special base case and totals from Applegate’s generator. The [finite comparison](../checks/check_charts.py) also checks translated sets in the plus-sign process. The [data checks](../checks/values.py) preserve the discrepancy at round 56.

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

Run `node scripts/figures.js` from the root to redraw the five SVGs. Open [the print source](../notes/illustrated.html) in Chrome and print to PDF with A4 paper, no margins, background graphics on and browser headers and footers off. The included PDF uses Georgia and Arial. Check all four pages after printing since fonts and print engines vary.

## Preview the interactive page

Open [explorer/index.html](../explorer/index.html) directly in a modern browser. To build a self-contained folder for a static host, run the following with a new destination path.

```sh
python3 -B scripts/site_build.py dist
```

Open `dist/index.html`. This offline command copies only the page, its CSS, two scripts and the illustrated PDF. The page uses relative paths and loads no third-party content.

An optional [browser test](../scripts/test-browser.cjs) exercises playback, each wedge layer, zoom, panning, the chart and the guided examples at four screen widths. With Chrome and `playwright-core` 1.54.2 available to Node, run `node scripts/test-browser.cjs dist/index.html`. This check also rejects external page requests. The simulator itself has no package dependencies.

[Lean verification](../.github/workflows/verify.yml) runs on pushes, pull requests and manual dispatch in a GitHub repository with Actions enabled. [Pages deployment](../.github/workflows/pages.yml) is separate. It requires a manual run on main with the publish input selected and GitHub Pages configured for GitHub Actions. A push alone cannot deploy this workflow. See [GitHub’s Pages workflow documentation](https://docs.github.com/en/pages/getting-started-with-github-pages/using-custom-workflows-with-github-pages).
