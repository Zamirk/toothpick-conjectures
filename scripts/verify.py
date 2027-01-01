"""Compile the selected theorem and its imports, replay them and check the axioms."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / 'Proofs'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
# Require the reports printed by each module that enters the selected proof.
REPORTS = {
    'Actual': ['Toothpicks.same_count'],
    'Transfer': ['Single.classify'],
    'Shell': ['Shell.checked'],
    'Count': ['Single.count'],
    'Dyadic': ['Toothpicks.dyadic'],
    'A194271': ['Toothpicks.exposed', 'Toothpicks.A194271'],
    'WedFresh': ['Mosaic.wedgeFresh', 'Mosaic.wedgeNoCross'],
    'Wedges': ['Mosaic.wideCount', 'Mosaic.narrowCount'],
    'ChartCounts': ['Mosaic.eastCard', 'Mosaic.northCard', 'Mosaic.downCard'],
    'Reciprocal': ['Mosaic.reciprocal'],
    'Partition': ['Mosaic.partition'],
    'Seams': ['Mosaic.assembly'],
    'Identity': ['Mosaic.corrected', 'Mosaic.A194271_formula'],
    'Both': ['Toothpicks.both'],
}


def scan(target):
    # Check the repository manifest even for a partial build. Only the
    # transitive imports of the requested theorem are copied and compiled.
    sources = {p.stem: p.read_bytes() for p in sorted(SRC.glob('*.lean'))}
    hashes = ''.join(f'{sha256(data).hexdigest()}  {name}.lean\n'
                     for name, data in sources.items())
    if (SRC / 'SHA256SUMS').read_text() != hashes:
        raise SystemExit('Proof sources differ from the manifest.')
    deps = {}
    for name, data in sources.items():
        s = data.decode()
        if re.search(r'\b(sorry|axiom|admit|unsafe|native_decide|run_cmd|extern|implemented_by|sorryAx|ofReduceBool|ofReduceNat|skipKernelTC|opaque|elab|macro)\b', s):
            raise SystemExit(f'Inspect unchecked declaration in {name}')
        deps[name] = {m for m in re.findall(r'^import (\S+)', s, re.M)
                      if not m.startswith('Mathlib.')}
        if not deps[name] <= sources.keys():
            raise SystemExit(f'Unknown dependency in {name}')
    reached = set()

    def visit(name, path):
        if name in path:
            raise SystemExit(f'Circular imports at {name}')
        if name not in reached:
            for dep in deps[name]:
                visit(dep, path | {name})
            reached.add(name)

    visit(target, set())
    if target == 'Both' and reached != sources.keys():
        raise SystemExit(f'Unreferenced modules: {sources.keys() - reached}')
    print(f'Source checks passed for {len(sources)} Lean modules.')
    selected = {n: src for n, src in sources.items() if n in reached}
    required = {th for n in selected for th in REPORTS.get(n, [])}
    print(f'{target}: {len(selected)} modules, {len(required)} axiom reports.')
    return {n: deps[n] for n in selected}, selected, required


def inspect(output, required):
    found = {}
    for name, axioms in re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]", output):
        facts = {a.strip() for a in axioms.split(',') if a.strip()}
        if not facts <= ALLOWED:
            raise SystemExit(f'Unexpected axioms for {name}: {facts}')
        found[name] = facts
    if missing := required - found.keys():
        raise SystemExit(f'Missing axiom reports: {missing}')
    if 'sorryAx' in output or 'declaration uses `sorry`' in output:
        raise SystemExit('Incomplete proof')
    for name in sorted(found):
        print(name, ', '.join(sorted(found[name])))
    print('All required axiom reports passed.')


def build(deps, sources, directory, target, required):
    env = os.environ.copy()
    env['LEAN_NUM_THREADS'] = '1'
    env['LEAN_PATH'] = os.pathsep.join([str(directory), env['LEAN_PATH']])
    for name, src in sources.items():
        (directory / (name + '.lean')).write_bytes(src)

    def check(name):
        def run(*cmd):
            result = subprocess.run(cmd, text=True, cwd=directory, env=env,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                raise RuntimeError(f'{cmd} failed\n{result.stdout}')
            return result.stdout
        out = run('lean', '-j1', '-DElab.async=false', '-o', name + '.olean', name + '.lean')
        replay = run('leanchecker', '-v', name)
        if 'replaying ' + name not in replay:
            raise RuntimeError(f'Missing kernel replay for {name}: {replay}')
        return out

    done, jobs = {}, {}
    pending = set(deps)
    workers = max(1, int(os.environ.get('JOBS', '1')))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while pending or jobs:
            ready = [n for n in pending if deps[n] <= done.keys()]
            ready.sort(key=lambda n: (-len(sources[n]), n))
            for name in ready[:workers - len(jobs)]:
                pending.remove(name)
                print('Checking', name)
                jobs[pool.submit(check, name)] = name
            if not jobs:
                raise RuntimeError('No buildable module')
            for job in wait(jobs, return_when=FIRST_COMPLETED).done:
                name = jobs.pop(job)
                done[name] = job.result()
                print(f'[{len(done)}/{len(deps)}] Replayed {name} ({done[name].count("warning:")} warnings)')
    print(done[target])
    inspect('\n'.join(done.values()), required)


def prepare(sources, target):
    imports = sorted({m for src in sources.values()
                      for m in re.findall(r'^import (Mathlib\.\S+)', src.decode(), re.M)})
    if not imports:
        raise SystemExit('No Mathlib imports found.')
    args = {'Both': [], 'Identity': ['--formula'], 'A194271': ['--power']}[target]
    try:
        subprocess.run(['lake', 'update'], check=True, cwd=ROOT,
                       env={**os.environ, 'MATHLIB_NO_CACHE_ON_UPDATE': '1'})
        subprocess.run(['lake', 'exe', 'cache', 'get', *imports], check=True, cwd=ROOT)
        subprocess.run(['lake', 'env', 'python3', '-B', '-u', 'scripts/verify.py',
                        '--offline', *args], check=True, cwd=ROOT)
    except FileNotFoundError:
        raise SystemExit('Install Lean via elan, or use --offline with Lean and Mathlib.')
    except subprocess.CalledProcessError as error:
        raise SystemExit(error.returncode)


def main():
    parser = argparse.ArgumentParser(prog='./verify', description=__doc__)
    parser.set_defaults(target='Both')
    theorem = parser.add_mutually_exclusive_group()
    theorem.add_argument('--power', dest='target', action='store_const', const='A194271',
                         help='prove the 32-edge result alone')
    theorem.add_argument('--formula', dest='target', action='store_const', const='Identity',
                         help='prove the all-round formula alone')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--sources', action='store_true', help='check the manifest and imports only')
    mode.add_argument('--offline', action='store_true', help='use Lean and Mathlib from the environment')
    args = parser.parse_args()
    deps, sources, required = scan(args.target)
    if args.sources:
        return
    if not args.offline:
        return prepare(sources, args.target)
    try:
        version = subprocess.check_output(['lean', '--version'], text=True).strip()
    except FileNotFoundError:
        raise SystemExit('Offline verification needs Lean 4.33.1 on PATH.')
    print(version)
    if 'version 4.33.1,' not in version or not os.getenv('LEAN_PATH'):
        raise SystemExit('Expected Lean 4.33.1 and LEAN_PATH with compiled Mathlib.')
    with TemporaryDirectory(prefix='.check-', dir=ROOT) as temp:
        build(deps, sources, Path(temp), args.target, required)


if __name__ == '__main__':
    main()
