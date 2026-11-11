#!/usr/bin/env python3
"""Independent exact verification; stdlib only, imports no project code.

Run from repository root. Reads published real certificates, not deliberately
invalid fixtures. Products use arbitrary precision Python integers. Missing
inverses in the original S3/S4 text are replaced by exact Bareiss determinants.
"""
from pathlib import Path
import json
import re
import time

ROOT = Path(__file__).resolve().parents[4]
HEADER = re.compile(r"(A|U|V|D|Uinv|Vinv) \((\d+) x (\d+)\)")


def parse(path):
    lines = path.read_text().splitlines()
    result, block, label, i = [], {}, '', 0
    while i < len(lines):
        line = lines[i].strip()
        h = HEADER.fullmatch(line)
        if not h:
            if line:
                if block:
                    result.append((label, block))
                    block = {}
                label = line
            i += 1
            continue
        key, m, n = h[1], int(h[2]), int(h[3])
        assert key not in block, (path, label, key)
        rows = [list(map(int, row.split())) for row in lines[i+1:i+1+m]]
        assert len(rows) == m and all(len(row) == n for row in rows)
        block[key] = (m, n, rows)
        i += m + 1
    if block:
        result.append((label, block))
    return result


def product(a, b):
    ma, na, aa = a
    mb, nb, bb = b
    assert na == mb
    br = [[(j, x) for j, x in enumerate(row) if x] for row in bb]
    cc = []
    for row in aa:
        out = [0] * nb
        for k, x in enumerate(row):
            if x:
                for j, y in br[k]:
                    out[j] += x * y
        cc.append(out)
    return ma, nb, cc


def identity(n):
    return n, n, [[int(i == j) for j in range(n)] for i in range(n)]


def det_bareiss(a):
    m, n, aa = a
    assert m == n
    b, den, sign = [row[:] for row in aa], 1, 1
    if n == 0:
        return 1
    for k in range(n-1):
        pivot = next((i for i in range(k, n) if b[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            b[k], b[pivot] = b[pivot], b[k]
            sign *= -1
        p = b[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                numerator = b[i][j]*p - b[i][k]*b[k][j]
                assert numerator % den == 0
                b[i][j] = numerator // den
            b[i][k] = 0
        den = p
    return sign * b[-1][-1]


def verify(block):
    a, u, v, d = [block[k] for k in ('A', 'U', 'V', 'D')]
    m, n, _ = a
    assert u[:2] == (m, m) and v[:2] == (n, n) and d[:2] == (m, n)
    assert product(product(u, a), v) == d, 'UAV != D'
    for name in ('U', 'V'):
        x = block[name]
        if name+'inv' in block:
            inv = block[name+'inv']
            assert inv[:2] == x[:2]
            assert product(x, inv) == identity(x[0])
            assert product(inv, x) == identity(x[0])
        else:
            assert abs(det_bareiss(x)) == 1
    dd = [d[2][j][j] if j < m else 0 for j in range(n)]
    assert all(x == 0 for i, row in enumerate(d[2]) for j, x in enumerate(row) if i != j)
    assert all(x >= 0 for x in dd)
    assert all((y % x == 0 if x else y == 0) for x, y in zip(dd, dd[1:]))
    return m, n, sum(x == 0 for x in dd), [x for x in dd if x > 1]


def selftest():
    # Non-unimodular change would falsely turn Z/2 into Z/4 if not checked.
    b = {k:(1,1,[[v]]) for k,v in dict(A=2,U=2,V=1,D=4).items()}
    try:
        verify(b)
    except AssertionError:
        pass
    else:
        raise AssertionError('accepted a non-unimodular certificate')
    assert product((1,2,[[2,3]]),(2,1,[[5],[7]])) == (1,1,[[31]])
    assert det_bareiss((2,2,[[0,1],[1,0]])) == -1
    assert det_bareiss((2,2,[[2,1],[1,2]])) == 3


def main():
    selftest()
    files = sorted((ROOT/'certs').glob('*.txt')) + sorted((ROOT/'certs/dp').glob('*.txt'))
    result = []
    for path in files:
        for label, block in parse(path):
            t = time.monotonic()
            m, n, free, torsion = verify(block)
            # Deliberately perturb A; an invertible U,V must expose this.
            if m and n:
                altered = dict(block)
                rows = [row[:] for row in block['A'][2]]
                rows[0][0] += 1
                altered['A'] = (m,n,rows)
                try:
                    verify(altered)
                except AssertionError:
                    pass
                else:
                    raise AssertionError('mutation not rejected')
            row = dict(file=str(path.relative_to(ROOT)), label=label, m=m, n=n,
                       free_rank=free, torsion=torsion,
                       elapsed_seconds=round(time.monotonic()-t,4),
                       checks='UAV, both inverses or exact determinants, shape, diagonal, positivity, chain, A mutation')
            result.append(row)
            print(json.dumps(row), flush=True)
    print(f'PASS: {len(result)} certificates; {len(result)} rejected A mutations')
    (ROOT/'docs/reports/codex_audit_2026_11_10/evidence/independent_certificates.json').write_text(json.dumps(result,indent=2)+'\n')


if __name__ == '__main__':
    main()
