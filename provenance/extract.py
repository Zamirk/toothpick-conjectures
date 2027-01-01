"""Reproduce the A194435 shell dependency, preserving the original geometry proofs.

Run in this directory using Python 3. Either pass a saved PR diff or use --fetch
to retrieve only the nine pinned input files from the PR's original commit.
All inputs are verified before extraction. No A194435 statement theorem, no
repository proof harness and no unproved hypotheses are imported.
"""
from pathlib import Path
from hashlib import sha256
import re,sys,subprocess
rev='a9be4ed30f90dbf56b33f1bf7da81c58718220ff'
prefix='oeis-a194435.R1.H2.R1'
ns='OMA.R_oeis_a194435_R1_H2_R1'
inputs={
 'ShellGoal':('','3a7fd6da6cd491bf67aba11f448868abde45aa9b69e467aa1410873d795fa68b'),
 'ShellR':('.H1.R1','5ee8d61128c02290c9d32725ddad948f999298800997b19b990fbed533384767'),
 'ShellRR':('.H1.R1.H1.R1','bc7489e5601d048d015be4308e6db80304829bedad30c06f6c8a5b51404a5965'),
 'Shell11':('.H1.R1.H1.R1.H1','0f7c200d936f927df29918827ae93f30093db33945d96382ddc9b2cbae3e36aa'),
 'Shell12':('.H1.R1.H1.R1.H2','d43db484dd21794a22adbf9417ab4b68b14e5bc785f149ace8b29e90339f4faf'),
 'Shell13':('.H1.R1.H1.R1.H3','6ec1fd5d2b4ccc3ce1f5c861a7d09f42ecca94d8427ca97cb6badac7d912038b'),
 'Shell2':('.H1.R1.H2','56d6773d9783f5fed35d1841f78503e669c41b48301d7b1785c10b940e597ec0'),
 'Shell3':('.H1.R1.H3','52590fc7f6c1f4ddd8ef78e1910e45f0ba625e691599f91d03fda78b49a39da0'),
 'Shell4':('.H1.R1.H4','b8d58f0b2c481b339fc3ba1720526d31316888483a22e57088a37b972e76efdf')}
diffs={}
fetch='--fetch' in sys.argv
if not fetch:
    raw=Path(next((a for a in sys.argv[1:] if not a.startswith('--')), '../prior/266994.diff')).read_text()
    for part in raw.split('diff --git ')[1:]:
        f=part.split()[0][2:]
        diffs[f]=''.join(l[1:]+'\n' for l in part.splitlines() if l.startswith('+') and not l.startswith('+++'))


def share_limits(body):
    """Keep the original limits on exactly the same run of frontier lemmas."""
    pair = 'set_option maxRecDepth 12000 in\nset_option maxHeartbeats 5000000 in\n'
    start = body.index(pair)
    # Each input is hash-pinned. Shell11 has further lemmas after this block.
    boundary = re.compile(r'^(?:lemma transpose_new :|end Src\.Rim|end RoomSource\.Frontier)$', re.M)
    match = boundary.search(body, start)
    if not match:
        raise ValueError('Missing end of the frontier lemmas.')
    stop = match.start()
    lemmas = body[start:stop].replace(pair, '')
    restored = re.sub(r'^(?=(?:lemma|theorem) )', pair, lemmas, flags=re.M)
    if restored != body[start:stop] or pair in body[stop:]:
        raise ValueError('The frontier lemmas no longer have uniform resource limits.')
    return (body[:start] + '\nsection FrontierLemmas\n' + pair.replace(' in\n', '\n') +
            '\n' + lemmas + 'end FrontierLemmas\n\n' + body[stop:])


def unwrap_sections(body):
    """A namespace already scopes its own opens. Keep nested sections intact."""
    single = re.compile(
        r'^section\n(namespace (\S+)\n'
        r'(?:(?!^(?:end \2|section|end|noncomputable section)$).*\n)*'
        r'end \2\n)end\n', re.M)

    def unwrap(match):
        block = match[1]
        if all(line.startswith('open ') for line in block.splitlines()[1:-1]):
            return ''
        return block + '\n'

    return single.sub(unwrap, body)


def shared_frontier(parts):
    """Keep one exact copy of the seed and of each frontier theorem."""
    seeds, proofs = set(), {}
    for part in parts:
        start = part.index('theorem mk_swap :')
        seeds.add(part[:start])
        for theorem in re.findall(r'^theorem .*?(?=^theorem |\Z)', part[start:], re.M | re.S):
            name = theorem.split(maxsplit=2)[1]
            if proofs.setdefault(name, theorem) != theorem:
                raise ValueError(f'Conflicting frontier proofs for {name}')
    if len(parts) != 3 or len(seeds) != 1 or len(proofs) != 98:
        raise ValueError('Unexpected seed or frontier theorem set')
    return ('''import Common

-- Shared grid and frontier proofs from @DoyeonKim3604, PR #266994.
-- Shell12, Shell2 and Shell3 retain the upstream URLs, hashes and credits.
-- The extractor checks the seed and each repeated proof byte for byte.
''' + seeds.pop() + ''.join(proofs.values()) +
            'end FrontierLemmas\n\nend RoomSource.Frontier\n')


def emit(name,data):
    if re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|run_cmd)\b',data):
        raise ValueError(f'Unexpected unchecked code in {name}')
    path=Path(name+'.lean')
    if not path.exists() or path.read_text()!=data:
        path.write_text(data)


frontiers = []
for name,(suf,digest) in inputs.items():
    leaf=name[-1].isdigit()
    f=('proofs' if leaf else 'reductions')+'/'+prefix+suf+'.lean'
    url='https://raw.githubusercontent.com/lefttosolve2/open-math-agents/'+rev+'/'+f
    original=(subprocess.check_output(['curl','-fsSL','--retry','3',url]).decode() if fetch else diffs[f])
    if sha256(original.encode()).hexdigest()!=digest:raise ValueError(f'Unexpected SHA256 for {f}')
    body=re.sub('^import [^\n]*\n','',original,flags=re.M)
    dep={'ShellGoal':'Base','ShellR':'ShellGoal','ShellRR':'ShellR'}.get(name,'ShellRR' if len(name)>6 else 'ShellR')
    if name=='ShellGoal':
        body=body.split('def H2 : Prop :=')[0].rstrip()+'\n\nend '+ns+'\n'
    if leaf:
        # Keep chapter-specific helper constants and instances distinct.
        body=body.replace('_root_.Src.',f'_root_.{name}.Src.')
        body=body.replace('theorem OMA.solution','theorem solved')
        body='namespace '+name+'\n'+body+'\nend '+name+'\n'
    if name in {'Shell11', 'Shell12', 'Shell2', 'Shell3', 'Shell4'}:
        body = share_limits(body)
    if name in {'Shell12', 'Shell2', 'Shell3'}:
        start = body.index('namespace RoomSource.Seed\n')
        closing = 'end FrontierLemmas\n\nend RoomSource.Frontier\n'
        stop = body.index(closing, start)
        frontiers.append(body[start:stop])
        body = body[:start] + body[stop + len(closing):]
        dep += '\nimport ShellFrontier'
    if name=='Shell13' and '--full' not in sys.argv:
        # H1.R1.H1.R1.H2 already defines all but these four blocks of H3.
        # Avoid checking ~7800 identical lines twice on memory-limited systems.
        # Retain all original proofs and use Shell12's definitions by import.
        dep='Shell12'
        l=body.splitlines()
        start=next(i for i,v in enumerate(l) if v=='namespace Shell13')
        def keep(a,b):return '\n'.join(l[start+a-7:start+b-6])+'\n'
        assert 'theorem runFits ' in keep(5696,5696)
        assert 'def upperRoof' in keep(7590,7590)
        assert 'theorem cellBitAddress' in keep(8292,8292)
        assert 'theorem solved' in keep(8419,8419)
        body=('''-- Reuse the identical chamber definitions and results already in Shell12.
namespace Shell12
'''+keep(8,15)+keep(1773,1774)+'''section
namespace ToothpickGrowth.Room.Frozen.AcceptedReplay
open RoomSource.Seed RoomSource.Frontier
'''+keep(5696,5705)+keep(7584,8111)+keep(8290,8313)
              +keep(8407,8480).replace('theorem solved','theorem solvedH3')+'''end Shell12

theorem Shell13.solved : OMA.R_oeis_a194435_R1_H2_R1_H1_R1_H1_R1.H3 :=
  Shell12.solvedH3
''')
    if leaf:
        body = unwrap_sections(body)
    emit(name,f'''import {dep}

-- Adapted from @DoyeonKim3604, PR #266994, A194435 (axial shell input).
-- {url}
-- Verified source SHA-256 {digest}.
-- Use local imports, isolate proof namespaces and retain only H1 in ShellGoal.
'''+body)
emit('ShellFrontier', shared_frontier(frontiers))
emit('Shell','''import Shell11
import Shell12
import Shell13
import Shell2
import Shell3
import Shell4

-- Compose the two reductions and six chamber proofs from PR #266994.
theorem Shell.checked : OMA.R_oeis_a194435_R1_H2_R1.H1 :=
  OMA.R_oeis_a194435_R1_H2_R1_H1_R1.main
    (OMA.R_oeis_a194435_R1_H2_R1_H1_R1_H1_R1.main
       Shell11.solved Shell12.solved Shell13.solved)
    Shell2.solved Shell3.solved Shell4.solved

#print axioms Shell.checked
''')
