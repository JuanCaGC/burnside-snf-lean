"""The module M (x) F_l  (or M (x) Q) computed from the relation matrix R of bn.py.  TRUSTED (part of the checkers).

V = F^N (row vectors), W = rowspan(R mod l).  The quotient V/W has the basis {e_f : f non-pivot column of RREF(R)}.
phi_g(v) = v P_g.  A_g (row convention) has row f = coordinates of e_{sigma_g(f)} in that basis.
The column-convention matrix  rho_g := A_g^T  satisfies  rho_{gh} = rho_g rho_h  (see bn.py docstring).
"""
from fractions import Fraction
from . import fplin


def rref_sparse(rows, l):
    """fully reduced echelon form of sparse rows (dicts col -> int) over F_l (or Q if l is None).
    returns dict pivot_col -> row (dict) with row[pivot] == 1 and no other pivot column present."""
    def rd(x):
        return Fraction(x) if l is None else x % l

    piv = {}      # pivot col -> row
    occ = {}      # col -> set of pivot cols whose row contains col
    for r0 in sorted(rows, key=len):
        row = {c: rd(v) for c, v in r0}.copy() if not isinstance(r0, dict) else {c: rd(v) for c, v in r0.items()}
        row = {c: v for c, v in row.items() if v != 0}
        # reduce by existing pivots (rows are fully reduced, so one pass over the original support suffices)
        for c in [c for c in row if c in piv]:
            f = row.get(c, 0)
            if f == 0:
                continue
            for c2, v2 in piv[c].items():
                nv = row.get(c2, 0) - f * v2
                nv = nv if l is None else nv % l
                if nv == 0:
                    row.pop(c2, None)
                else:
                    row[c2] = nv
        if not row:
            continue
        pc = min(row)  # pivot choice
        iv = fplin.inv(row[pc], l)
        row = {c: (v * iv if l is None else (v * iv) % l) for c, v in row.items()}
        # eliminate pc from existing pivot rows
        for q in list(occ.get(pc, ())):
            rq = piv[q]
            f = rq[pc]
            for c2, v2 in row.items():
                nv = rq.get(c2, 0) - f * v2
                nv = nv if l is None else nv % l
                if nv == 0:
                    if c2 in rq:
                        del rq[c2]
                        occ.setdefault(c2, set()).discard(q)
                else:
                    if c2 not in rq:
                        occ.setdefault(c2, set()).add(q)
                    rq[c2] = nv
        piv[pc] = row
        for c2 in row:
            if c2 != pc:
                occ.setdefault(c2, set()).add(pc)
        occ[pc] = set()
    return piv


class QuotientModule:
    """M (x) F_l for M = Z^N / rowspan(R)."""

    def __init__(self, bn, l):
        self.bn, self.l = bn, l
        self.piv = rref_sparse(bn.relation_rows(), l)
        self.free = [c for c in range(bn.N) if c not in self.piv]
        self.fidx = {c: i for i, c in enumerate(self.free)}
        self.d = len(self.free)

    def coords(self, c):
        """coordinates (list over free columns) of the class of e_c."""
        l = self.l
        out = [0] * self.d
        if c in self.piv:
            for c2, v in self.piv[c].items():
                if c2 != c:
                    out[self.fidx[c2]] = (-v) % l if l is not None else -v
        else:
            out[self.fidx[c]] = 1
        return out

    def rho_from_perm(self, sigma):
        A = [self.coords(sigma[f]) for f in self.free]    # row convention: row f = e_f P_g reduced
        return fplin.transpose(A)

    def rho(self, g):
        return self.rho_from_perm(self.bn.symbol_perm(g))
