"""Norton's irreducibility criterion over F_l and its certificate (checker side = TRUSTED, small).

Theorem (Norton).  Let V = F^k carry matrices rho_0..rho_{s-1} (column convention), A the algebra they generate, and
a in A with  dim ker a = 1,  ker a = <v>,  ker a^T = <w>.   If the rho_i-spin of v is all of F^k and the rho_i^T-spin of
w is all of F^k, then V is an irreducible A-module.
Proof.  Suppose 0 != W < V is a proper submodule.  If v in W, spin(v) <= W: contradiction.  So v notin W; then a is
injective on W (ker a = <v> meets W trivially), hence a|_W is invertible (W finite dimensional) and, a being singular on V,
a is singular on V/W.  Then a^T is singular on (V/W)^* = Ann(W) <= V^*, which is a^T-stable, so ker a^T = <w> meets Ann(W):
w in Ann(W).  Ann(W) is stable under all rho_i^T, so spin^T(w) <= Ann(W) != V^*: contradiction.   QED
(The same proof works for any a with dim ker a = 1; it needs nothing about the field.)
"""
from . import fplin, slp


def check_norton(mats, d, l, prog, v, w):
    """raises AssertionError unless (prog, v, w) is a valid Norton certificate for the module (mats) of dimension d."""
    if d == 1:
        return True
    a = slp.evaluate(prog, mats, d, l)
    assert fplin.rank(a, l) == d - 1, "a does not have a 1-dimensional kernel"
    assert any(x % l for x in v) and any(x % l for x in w), "zero vector"
    assert all(x % l == 0 for x in fplin.mat_vec(a, v, l)), "a v != 0"
    at = fplin.transpose(a)
    assert all(x % l == 0 for x in fplin.mat_vec(at, w, l)), "a^T w != 0"
    S, _ = fplin.spin([v], mats, d, l)
    assert S.dim == d, "v does not spin to the whole module"
    S2, _ = fplin.spin([w], [fplin.transpose(m) for m in mats], d, l)
    assert S2.dim == d, "w does not spin to the whole dual"
    return True
