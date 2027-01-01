"""Test theorem selection and the audit gates without requiring a Lean install."""
from contextlib import redirect_stdout
from io import StringIO
from unittest.mock import patch

import verify


with redirect_stdout(StringIO()):
    power, formula, both = [verify.scan(t) for t in ('A194271', 'Identity', 'Both')]
assert [len(x[0]) for x in (power, formula, both)] == [23, 20, 35]
assert all('ShellFrontier' in power[0][name] for name in ('Shell12', 'Shell2', 'Shell3'))
assert 'ShellFrontier' not in formula[0]
assert [len(x[2]) for x in (power, formula, both)] == [7, 14, 20]
assert power[0].keys() | formula[0].keys() | {'Both'} == both[0].keys()
assert 'Identity' not in power[0] and 'Shell' not in formula[0]
assert 'Toothpicks.A194271' in power[2] and 'Mosaic.A194271_formula' in formula[2]
assert power[2] | formula[2] | {'Toothpicks.both'} == both[2]
for target, (deps, sources, reports), options in [
    ('A194271', power, ['--power']), ('Identity', formula, ['--formula']), ('Both', both, [])
]:
    assert all(imports <= sources.keys() for imports in deps.values())
    with patch('verify.subprocess.run') as run:
        verify.prepare(sources, target)
        assert run.call_args.args[0][-1:] == (options or ['--offline'])
        assert all(m.startswith('Mathlib.') for m in run.call_args_list[1].args[0][4:])
    for output, reason in [
        ('', 'Missing axiom reports'),
        ("'test' depends on axioms: [extra]", 'Unexpected axioms'),
    ]:
        try:
            verify.inspect(output, reports)
        except SystemExit as error:
            assert reason in str(error)
        else:
            raise AssertionError(reason)
print('Verified module selection and axiom checks for both standalone proofs and the joint build.')
