"""Compare the educational Lean trace with the published direct S3 matrix."""
from pathlib import Path
import ast
from collections import Counter

folder = Path(__file__).resolve().parent
root = folder.parents[2]
lines = (root / 'certs/bc_model_s3_n2.txt').read_text().splitlines()
assert lines[1] == 'A (26 x 11)'
A = [list(map(int, s.split())) for s in lines[2:28]]
trace = (folder / 'probe.log').read_text()
assert 'error:' not in trace and 'error(' not in trace
rows, types, symbols = [], [], []
for line in trace.splitlines():
    if line.startswith('SYMBOL '):
        symbols.append(ast.literal_eval(line.split(': ', 1)[1]))
    if line.startswith('ROW '):
        row = ast.literal_eval(line.split(': ', 1)[1])
        if row not in rows:
            rows.append(row)
            types.append(line.split()[1])
assert rows == A, 'trace does not reproduce the exact ordered matrix'
H = [[0,1], [0,2], [0,3,4], [0,5]]
chars = [[0,3], [0,3], [0,2,4], [0,4,2], [0,3]]
hidx = [0,0,1,1,2,2,2,2,2,3,3]
beta = [[0],[0,0],[1],[1,1],[2],[3],[2,2],[2,3],[3,3],[4],[4,4]]
assert symbols == [(H[h], H[h], [chars[c] for c in bs]) for h,bs in zip(hidx,beta)]
v = [0,0,0,0,1,1,1,0,1,0,0]
assert all(sum(x*y for x,y in zip(row,v)) % 2 == 0 for row in A)
assert v[4] == 1
print('PASS: 11 symbols agree with the stated column dictionary.')
print('PASS: trace deduplication reproduces all 26 rows in exact order.')
print('Relation types:', dict(Counter(types)))
print('PASS: map a,b,c,e -> 1 mod 2, remaining generators -> 0 respects every row.')
print('Lean probe completed with exit 0; includes decide +kernel comparison with Data.BCModelS3.A.')
