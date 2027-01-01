"""Rebuild and replay every local proof, then inspect Lean's axiom reports."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / 'Proofs'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
REPORTS = set("""
Shell.checked Toothpicks.same_count Single.classify Single.count
Toothpicks.dyadic Toothpicks.exposed Toothpicks.A194271 Mosaic.wedgeFresh
Mosaic.wedgeNoCross Mosaic.wideCount Mosaic.narrowCount Mosaic.eastCard
Mosaic.northCard Mosaic.downCard Mosaic.reciprocal Mosaic.partition
Mosaic.assembly Mosaic.corrected Mosaic.A194271_formula Toothpicks.both
""".split())


def scan():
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

    visit('Both', set())
    if reached != sources.keys():
        raise SystemExit(f'Unreferenced modules: {sources.keys() - reached}')
    print(f'Source checks passed for {len(sources)} Lean modules.')
    return deps, sources


def inspect(output):
    found = {}
    for name, axioms in re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]", output):
        facts = {a.strip() for a in axioms.split(',') if a.strip()}
        if not facts <= ALLOWED:
            raise SystemExit(f'Unexpected axioms for {name}: {facts}')
        found[name] = facts
    if missing := REPORTS - found.keys():
        raise SystemExit(f'Missing axiom reports: {missing}')
    if 'sorryAx' in output or 'declaration uses `sorry`' in output:
        raise SystemExit('Incomplete proof')
    for name in sorted(found):
        print(name, ', '.join(sorted(found[name])))
    print('All required axiom reports passed.')


def build(deps, sources, directory):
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
    print(done['Both'])
    inspect('\n'.join(done.values()))


def main():
    if sys.argv[1:] not in (['--sources'], ['--offline']):
        raise SystemExit('Use ./verify [--sources | --offline]')
    deps, sources = scan()
    if sys.argv[1] == '--sources':
        return
    version = subprocess.check_output(['lean', '--version'], text=True).strip()
    print(version)
    if 'version 4.33.1,' not in version or not os.getenv('LEAN_PATH'):
        raise SystemExit('Expected Lean 4.33.1 and LEAN_PATH with compiled Mathlib.')
    with TemporaryDirectory(prefix='.check-', dir=ROOT) as temp:
        build(deps, sources, Path(temp))


if __name__ == '__main__':
    main()
