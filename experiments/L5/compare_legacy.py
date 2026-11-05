"""Run from repository root after producing S3.cert and S4.cert."""
from pathlib import Path
import importlib.util
import tempfile
s = importlib.util.spec_from_file_location('legacy', 'scripts/export_snf.py')
m = importlib.util.module_from_spec(s)
s.loader.exec_module(m)
ref = m.parse('certs/snf_certificates.txt')
for name, (_, expected) in zip(('S3', 'S4'), ref):
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp) / 'legacy.txt'
        p.write_text(Path(f'experiments/L5/{name}.cert').read_text().removeprefix('CERT 1\n'))
        [(title, actual)] = m.parse(p)
    print(name, {k: actual[k] == expected[k] for k in expected})
    print(name, 'A shape', (len(actual['A']), len(actual['A'][0])))
    print(name, 'D diagonal', [actual['D'][i][i] for i in range(min(len(actual['D']),len(actual['D'][0])))])

# Text comparison includes headers, spacing and line endings of the four blocks.
reference = Path('certs/snf_certificates.txt').read_bytes()
for name, title, next_title in [('S3', 'S_3 n=2;', 'S_4 n=2;'), ('S4', 'S_4 n=2;', None)]:
    chunk = reference[reference.index(title.encode()):]
    if next_title:
        chunk = chunk[:chunk.index(next_title.encode())]
    expected = chunk[chunk.index(b'A ('):]
    actual = Path(f'experiments/L5/{name}.cert').read_bytes()
    actual = actual[actual.index(b'A ('):actual.index(b'Uinv (')]
    print(f'{name} legacy A/U/V/D bytes equal: {actual == expected}')
    assert actual == expected
