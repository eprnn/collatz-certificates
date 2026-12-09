"""Check frozen exact certificates with explicit row-domain and fallback guards."""

from contextlib import redirect_stdout
from fractions import Fraction
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import numpy as np


ROOT = Path(sys.argv[1])
CHECKER = ROOT / 'check_cert.py'
CHECKER_PIN = 'f8d38b8c556fff6a10a16e850bf8e1b6b19c0cfc45f5c3d33884807b6ac4e3d8'
source = CHECKER.read_bytes()
assert sha256(source).hexdigest() == CHECKER_PIN
script = compile(source, str(CHECKER), 'exec')


def run_checker(certificate, family):
    variables = {'__name__': '__main__', '__file__': str(CHECKER)}
    saved = sys.argv
    transcript = StringIO()
    try:
        sys.argv = [str(CHECKER), str(certificate), family]
        with redirect_stdout(transcript):
            exec(script, variables)
    except SystemExit as result:
        return result.code, variables, transcript.getvalue()
    finally:
        sys.argv = saved
    raise AssertionError('missing frozen check exit status')


def positive_domain(certificate, cap):
    with np.load(certificate, allow_pickle=False) as data:
        kinds, ids, hints = (data[key] for key in ('kinds', 'ids', 'y'))
    assert kinds.ndim == 1 and kinds.shape == ids.shape == hints.shape and kinds.size, certificate
    assert ids.dtype.kind in 'iu' and hints.dtype.kind in 'iu', certificate
    assert set(kinds) <= {'A', 'B', 'P'} and 'A' in kinds, certificate
    assert all(int(i) >= 1 for i in ids), certificate
    assert all(int(i) <= cap for k, i in zip(kinds, ids, strict=True) if k != 'P'), certificate
    assert len(set(zip(kinds, ids, strict=True))) == len(ids), certificate
    return kinds, ids, hints


certificates = sorted((ROOT / 'results').glob('*_cert_U*.npz'))
assert len(certificates) == 27 and not list((ROOT / 'results').glob('*dropB*_cert_U*.npz'))
export = sys.argv[2:] == ['--export-weights']
if sys.argv[2:] and not export:
    raise ValueError('Only --export-weights is supported after the data directory')
weight_path = ROOT / 'rational-weights.json'
published = {} if export else json.loads(weight_path.read_text())
certified_weights = {}
no_positivity_rows = 0
for certificate in certificates:
    family, log_cap = certificate.stem.split('_cert_U')
    kinds, ids, _ = positive_domain(certificate, 1 << int(log_cap))
    code, case, transcript = run_checker(certificate, family)
    exact = case['exact']
    assert code == 0 and exact is not None, (certificate.name, transcript)
    assert len(exact) == len(kinds) and all(v >= 0 for v in exact)
    assert sum(v for k, v in zip(kinds, exact, strict=True) if k == 'A') == 1
    coordinates = dict.fromkeys(case['keys'], Fraction(0))
    for weight, row in zip(exact, case['rows'], strict=True):
        for feature, value in row.items():
            coordinates[feature] += weight * Fraction(value)
    assert all(v == 0 for v in coordinates.values()), certificate
    counts = {kind: sum(v > 0 for k, v in zip(kinds, exact, strict=True) if k == kind)
              for kind in ('A', 'B', 'P')}
    assert counts['A'] > 0 and counts['B'] > 0, (family, counts)
    certified_weights[family] = [
        [str(k), int(i), str(weight)] for k, i, weight in zip(kinds, ids, exact, strict=True) if weight
    ]
    if not export:
        by_row = {(str(k), int(i)): row for k, i, row in zip(kinds, ids, case['rows'], strict=True)}
        combined = {}
        total = {k: Fraction(0) for k in ('A', 'B', 'P')}
        seen = set()
        for kind, idx, value in published[family]:
            key = (kind, idx)
            weight = Fraction(value)
            assert weight > 0 and key not in seen, key
            seen.add(key)
            total[kind] += weight
            for feature, coefficient in by_row[key].items():
                combined[feature] = combined.get(feature, Fraction(0)) + weight * Fraction(coefficient)
        assert total['A'] == 1 and total['B'] > 0 and total['P'] == 0, family
        assert all(v == 0 for v in combined.values()), family
    no_positivity_rows += counts['P'] == 0
    print(f'{certificate.name} {sha256(certificate.read_bytes()).hexdigest()} '
          f'exact support {counts}, max denominator {max(v.denominator for v in exact)}', flush=True)
assert no_positivity_rows == 27, no_positivity_rows

# For every positive u the exact witness gives margin 2 since 3 is odd.
def v2(n):
    return (n & -n).bit_length() - 1


assert all(v2(4 * u) - v2(3 * u) == 2 and v2(u) >= 0 for u in range(1, 257))
assert v2(8 * 2 + 7) - v2(9 * 2 + 8) == -1
original, = (ROOT / 'results').glob('druns_cert_U*.npz')
kinds, ids, hints = positive_domain(original, 1 << int(original.stem.split('_cert_U')[1]))
with TemporaryDirectory() as work:
    control = Path(work) / 'removed_B.npz'
    keep = kinds != 'B'
    np.savez(control, kinds=kinds[keep], ids=ids[keep], y=hints[keep])
    code, case, transcript = run_checker(control, 'druns')
    assert code == 1 and case['exact'] is None, transcript
    print('Drop-B negative control: no saved certificate; frozen check rejects filtered support.')
print('PASS: 27 exact rational certificates, all 27 use only A/B, and drop-B control rejected.')

if export:
    weight_path.write_text(json.dumps(certified_weights, indent=2, sort_keys=True) + '\n')
else:
    assert set(published) == set(certified_weights)
    print('Archived rational multipliers verified for every family.')
