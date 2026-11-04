import sys, random
import numpy as np
sys.argv = ['x']
src = open('glmult.py').read().split('if __name__')[0]
exec(src)
# replicate internals for p=11 to test homomorphism & singular values
p = 11
g0 = prim_root(p); dlog = {pow(g0, e, p): e for e in range(p - 1)}; z = np.exp(2j * np.pi / (p - 1))
chi = lambda k, t: z ** (k * dlog[t % p])
reps = [(1, t) for t in range(p)] + [(0, 1)]
idx = {r: i for i, r in enumerate(reps)}
def normalize(x):
    x0, x1 = x
    if x0 % p: s = x0 % p; return reps[(x1 * pow(s, -1, p)) % p], s
    s = x1 % p; return (0, 1), s
def mat_inv(g):
    a, b, c, d = g[0][0], g[0][1], g[1][0], g[1][1]
    det = (a * d - b * c) % p; di = pow(det, -1, p)
    return [[d * di % p, (-b) * di % p], [(-c) * di % p, a * di % p]], det
def pi_matrix(k1, k2, g):
    gi, det = mat_inv(g)
    P = np.zeros((p + 1, p + 1), dtype=complex)
    for r in reps:
        x = (sum(r[k] * gi[k][0] for k in range(2)) % p, sum(r[k] * gi[k][1] for k in range(2)) % p)
        rp, s = normalize(x)
        P[idx[rp], idx[r]] = chi(k2, det) ** -1 * chi(k1, s) ** -1
    return P
def mul(g, h): return [[sum(g[i][k] * h[k][j] for k in range(2)) % p for j in range(2)] for i in range(2)]
def rnd():
    while True:
        g = [[random.randrange(p) for _ in range(2)] for _ in range(2)]
        if (g[0][0] * g[1][1] - g[0][1] * g[1][0]) % p: return g
bad = 0
for _ in range(20):
    g, h = rnd(), rnd()
    k1, k2 = random.randrange(p - 1), random.randrange(p - 1)
    if not np.allclose(pi_matrix(k1, k2, g) @ pi_matrix(k1, k2, h), pi_matrix(k1, k2, mul(g, h))): bad += 1
print("homomorphism failures out of 20:", bad)
W = [[0, 1], [1, 0]]; A = [[1, p - 1], [0, 1]]; Bm = [[1, 0], [p - 1, 1]]
for (k1, k2) in [(2, 2), (0, 0), (1, 1), (0, 2)]:
    M = np.hstack([pi_matrix(k1, k2, W) - np.eye(p + 1), pi_matrix(k1, k2, A) + pi_matrix(k1, k2, Bm) - np.eye(p + 1)])
    sv = np.linalg.svd(M, compute_uv=False)
    print((k1, k2), "smallest singular values:", np.round(sv[-4:], 6))
