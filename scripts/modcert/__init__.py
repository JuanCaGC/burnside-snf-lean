"""R6 prototype: certificates for the GL_r(F_p)-module structure of B_n(F_p^r).  Standard library only.

Trust layout (see docs/reports/R6_modular_certificates.md):
  bn.py       -- the STATEMENT: symbols, relation matrix R of B_n(F_p^r), the action of GL_r(F_p).  (trusted, reviewed by hand)
  intlin.py   -- exact integer cokernel (Smith form) used to validate bn.py against the Julia numbers.   (untrusted helper)
  fplin.py    -- exact linear algebra over F_l (rank, nullspace, spin, inverse).                            (trusted by the checker)
  checkers.py -- small checkers for Certificates A, B, Norton, Steinberg.                                   (trusted)
  produce.py  -- untrusted producers (MeatAxe-style search, random elements, ...); only their OUTPUT is checked.
"""
