#!/usr/bin/env python3
"""Independent audit of the SNF certificates of the repository, in exact integer arithmetic.

History.  C5 (4 Nov 2026) wrote the first version: a regex re-parse of the dense `SNFCert/Data/*.lean`.  Two defects were
found on 2 Dec 2026 (see `docs/reports/repair_certificate_audit.md`): it died with `ValueError ... 'Int.negSucc'` on the
constructor-form integers that the exporters write, and it never looked at `SNFCert/Data/Sparse/` (nor at
`SNFCert/Lib/Data/BCModelC3.lean`).  This file is the repaired and extended version.

WHAT IT IS NOT.  Independent of Lean's elaborator and of the producers (Julia, `export_snf*.py`, `snf_py.py`): it imports
nothing from them, it reads the generated text with its own tokenizer and parser, and it recomputes every product itself with
Python integers.  It is NOT a proof: it is a second implementation of the same checks (evidence, not a theorem).  It checks
the certificate identities only; that the matrix `A` presents the intended group `BC_n(G)` is a different statement that no
certificate establishes (see `docs/STATUS.md` section 4).

FORMATS READ (anything else is an error, never silently skipped)
  lean-dense   `namespace SNFCert.Data.X` with `def A U V D Uinv Vinv : List (List Int)` (and optionally `mA nA : Nat`).
  lean-sparse  `namespace SNFCert.Data.Sparse.X` with `def mA nA : Nat`, `def A U V Uinv Vinv T : List (List (Nat x Int))`,
               `def d : List Int`.  A sparse row is a list of `(column, value)`; as in `SparseMat.toMat` (Sparse/Defs.lean)
               the entry `(i,j)` is the SUM of the values stored at column `j` of row `i`.  The audit uses that meaning and,
               separately, checks the canonical form that `SparseCertificate.checkShape` requires (columns strictly
               increasing, values nonzero, columns < n, exactly m rows).
  text-v0      `<token> n=<digits>; <text>` title, then blocks `NAME (r x c)` followed by r rows of c integers
               (A U V D required; Uinv Vinv optional: if absent the audit computes the exact inverse itself).
  text-v1      the same after a first line `CERT 1`, exactly one certificate, six blocks in the order A U V D Uinv Vinv.
  Integers: text `-?(0|[1-9][0-9]*)`; Lean `n`, `-n`, `Int.ofNat n`, `Int.negSucc n` (= -(n+1)), each optionally in
  parentheses.  Leading zeros, `+`, `-0`, tabs, CRLF, non-ASCII digits or minus signs are rejected with a message (the Lean
  parser may be more lenient; this reader is stricter on purpose).

CHECKS (R = required, S = Smith extras: reported separately, they decide the verdict only where Lean uses `strict`)
  R  shapes, indices in range, (sparse) canonical form;
  R  dense:  U*A*V = D, D diagonal;       sparse:  U*A = T, T*V = diag(d), and U*A*V = diag(d) from U, A, V alone;
  R  witnesses  U*Uinv = I,  V*Vinv = I (the obligations of `Certificate.check`) and also Uinv*U = I, Vinv*V = I;
  S  diagonal entries >= 0 (signs);  divisibility chain d0 | d1 | ... (zeros last).
  A certificate that satisfies R but not S is a valid DIAGONALIZATION (Theorem 1 of the project applies) and is reported as
  such; it is a failure only for the files that `#snf_cert ... strict` reads.

usage
  audit_reparse.py                       audit the whole repository (discovery), print the coverage and results
  audit_reparse.py --json OUT.json       also write all results as JSON
  audit_reparse.py --mutate              also apply single-entry mutations to every audited certificate; all must be rejected
  audit_reparse.py --fixtures            also run the reader over the fixtures and experiment inputs (informational)
  audit_reparse.py --files F [F ...]     audit only these files (strict: any problem is an error)
  audit_reparse.py --cert NAME=FILE      (legacy) compare Lean namespace NAME with the matching block of a text certificate
exit status: 0 all audited certificates pass (and all mutations are rejected), 1 a failure or an error, 2 usage.
"""
from __future__ import annotations

import argparse
import fnmatch
import hashlib
import json
import os
import platform
import re
import sys
import time
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DENSE_NAMES = ("A", "U", "V", "D", "Uinv", "Vinv")
SPARSE_NAMES = ("A", "U", "V", "Uinv", "Vinv", "T")
SKIP_DIRS = {".git", ".lake", ".claude", "__pycache__", "node_modules", ".venv"}
# the audit's own saved outputs (they quote certificate headers and must not feed back into the next discovery)
SKIP_PREFIXES = ("docs/reports/repair_certificate_audit_data/",)


class AuditError(Exception):
    """Unsupported or malformed input.  Always reported; never swallowed."""

    def __init__(self, msg, where=None):
        super().__init__(f"{where}: {msg}" if where else msg)
        self.msg, self.where = msg, where


# ======================================================================================= integer matrices
class Mat:
    """Exact integer matrix, stored by rows as `{column: nonzero value}`."""

    __slots__ = ("r", "c", "rows")

    def __init__(self, r, c, rows):
        self.r, self.c, self.rows = r, c, rows

    @staticmethod
    def from_dense(rows, r, c, name="?"):
        if len(rows) != r:
            raise AuditError(f"{name}: {len(rows)} rows, expected {r}")
        out = []
        for i, row in enumerate(rows):
            if len(row) != c:
                raise AuditError(f"{name}: row {i} has {len(row)} entries, expected {c}")
            out.append({j: v for j, v in enumerate(row) if v != 0})
        return Mat(r, c, out)

    @staticmethod
    def from_sparse(raw, r, c, name, issues):
        """Lean meaning: sum the values stored at the same column.  Canonical-form violations go to `issues`."""
        if len(raw) != r:
            raise AuditError(f"{name}: {len(raw)} sparse rows, expected {r}")
        out = []
        for i, row in enumerate(raw):
            acc, last = {}, -1
            for j, v in row:
                if j >= c:
                    raise AuditError(f"{name}: row {i}: column index {j} is out of range (the matrix has {c} columns)")
                if j <= last:
                    issues.append(f"{name} row {i}: column {j} after {last} (not strictly increasing: "
                                  f"{'repeated' if j in acc else 'unsorted'}; coefficients are summed)")
                last = max(last, j)
                if v == 0:
                    issues.append(f"{name} row {i}: stored value 0 at column {j}")
                acc[j] = acc.get(j, 0) + v
            out.append({j: v for j, v in acc.items() if v != 0})
        return Mat(r, c, out)

    @staticmethod
    def identity(k):
        return Mat(k, k, [{i: 1} for i in range(k)])

    @staticmethod
    def diagonal(d, r, c):
        return Mat(r, c, [({i: d[i]} if i < len(d) and i < c and d[i] != 0 else {}) for i in range(r)])

    def mul(self, other):
        if self.c != other.r:
            raise AuditError(f"cannot multiply {self.r}x{self.c} by {other.r}x{other.c}")
        out = []
        for row in self.rows:
            acc = {}
            for k, x in row.items():
                for j, y in other.rows[k].items():
                    acc[j] = acc.get(j, 0) + x * y
            out.append({j: v for j, v in acc.items() if v != 0})
        return Mat(self.r, other.c, out)

    def same(self, other):
        return (self.r, self.c) == (other.r, other.c) and self.rows == other.rows

    def first_diff(self, other):
        if (self.r, self.c) != (other.r, other.c):
            return f"shapes {self.r}x{self.c} vs {other.r}x{other.c}"
        for i in range(self.r):
            if self.rows[i] != other.rows[i]:
                for j in sorted(set(self.rows[i]) | set(other.rows[i])):
                    a, b = self.rows[i].get(j, 0), other.rows[i].get(j, 0)
                    if a != b:
                        return f"entry ({i},{j}): {a} vs {b}"
        return "equal"

    def nnz(self):
        return sum(len(r) for r in self.rows)

    def to_lists(self):
        return [[row.get(j, 0) for j in range(self.c)] for row in self.rows]

    def copy(self):
        return Mat(self.r, self.c, [dict(r) for r in self.rows])


def exact_inverse(M, name):
    """Exact integer inverse by Gauss-Jordan over the rationals (no floating point).  Raises AuditError if `M` is singular
    or its inverse has a non-integer entry (i.e. `M` is not unimodular)."""
    n = M.r
    if M.r != M.c:
        raise AuditError(f"{name}: not square")
    a = [[Fraction(M.rows[i].get(j, 0)) for j in range(n)] + [Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if a[r][col] != 0), None)
        if piv is None:
            raise AuditError(f"{name}: singular, so it has no integer inverse")
        a[col], a[piv] = a[piv], a[col]
        p = a[col][col]
        a[col] = [x / p for x in a[col]]
        for r in range(n):
            if r != col and a[r][col] != 0:
                f = a[r][col]
                a[r] = [x - f * y for x, y in zip(a[r], a[col])]
    inv = []
    for i in range(n):
        row = {}
        for j in range(n):
            x = a[i][n + j]
            if x.denominator != 1:
                raise AuditError(f"{name}: inverse has a non-integer entry, so it is not unimodular")
            if x != 0:
                row[j] = int(x)
        inv.append(row)
    return Mat(n, n, inv)


# ======================================================================================= Lean data reader
_TOK = re.compile(r"""
    (?P<ws>[ \t\r\n]+)
  | (?P<lc>--[^\n]*)
  | (?P<bc>/-)
  | (?P<assign>:=)
  | (?P<nat>[0-9]+)
  | (?P<ident>[A-Za-z_][A-Za-z0-9_'.!?]*)
  | (?P<sym>[\[\](),:×-])
""", re.X)


def tokenize(text, path):
    toks, pos, line, n = [], 0, 1, len(text)
    while pos < n:
        m = _TOK.match(text, pos)
        if not m:
            raise AuditError(f"unexpected character {text[pos]!r}", f"{path}:{line}")
        kind, s = m.lastgroup, m.group()
        if kind == "bc":                               # block comment, nesting as in Lean; replaced by nothing
            depth, j = 1, m.end()
            while depth and j < n:
                if text.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif text.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            if depth:
                raise AuditError("unterminated block comment", f"{path}:{line}")
            line += text.count("\n", pos, j)
            pos = j
            continue
        if kind in ("ws", "lc"):
            line += s.count("\n")
        else:
            toks.append((kind, s, line))
        pos = m.end()
    return toks


_TYPES = {"Nat": "nat", "List Int": "ints", "List ( List Int )": "dense", "List ( List ( Nat × Int ) )": "sparse"}


class _Parser:
    def __init__(self, toks, path):
        self.t, self.i, self.path = toks, 0, path

    def where(self):
        line = self.t[min(self.i, len(self.t) - 1)][2] if self.t else 0
        return f"{self.path}:{line}"

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else (None, None, None)

    def take(self, kind=None, text=None):
        k, s, ln = self.peek()
        if k is None:
            raise AuditError("unexpected end of file", self.path)
        if (kind and k != kind) or (text and s != text):
            raise AuditError(f"expected {text or kind}, found `{s}`", f"{self.path}:{ln}")
        self.i += 1
        return s

    def nat(self):
        return int(self.take("nat"))

    def integer(self):
        """n | -n | Int.ofNat n | Int.negSucc n | ( integer )   (Int.negSucc n = -(n+1))."""
        k, s, ln = self.peek()
        if k == "nat":
            return self.nat()
        if k == "sym" and s == "-":
            self.i += 1
            return -self.nat()
        if k == "sym" and s == "(":
            self.i += 1
            v = self.integer()
            self.take("sym", ")")
            return v
        if k == "ident" and s in ("Int.ofNat", "Int.negSucc"):
            self.i += 1
            if self.peek()[:2] == ("sym", "("):
                self.i += 1
                n = self.nat()
                self.take("sym", ")")
            else:
                n = self.nat()
            return n if s == "Int.ofNat" else -(n + 1)
        raise AuditError(f"unsupported integer expression starting at `{s}` (admitted: n, -n, Int.ofNat n, Int.negSucc n)",
                         f"{self.path}:{ln}")

    def list_of(self, elem):
        self.take("sym", "[")
        out = []
        if self.peek()[:2] == ("sym", "]"):
            self.i += 1
            return out
        while True:
            out.append(elem())
            k, s, ln = self.peek()
            if (k, s) == ("sym", ","):
                self.i += 1
            elif (k, s) == ("sym", "]"):
                self.i += 1
                return out
            else:
                raise AuditError(f"expected `,` or `]`, found `{s}`", f"{self.path}:{ln}")

    def pair(self):
        self.take("sym", "(")
        j = self.nat()
        self.take("sym", ",")
        v = self.integer()
        self.take("sym", ")")
        return (j, v)


def parse_lean_data(text, path="<string>"):
    """-> list of {'ns': dotted name, 'line': int, 'defs': {name: (kind, value, line)}}.  Fails on anything unexpected:
    the data modules may contain only `import`, `set_option`, and `namespace ... def ... end` (no lemmas)."""
    p = _Parser(tokenize(text, path), path)
    out, cur = [], None
    while p.i < len(p.t):
        k, s, ln = p.peek()
        where = f"{path}:{ln}"
        if s == "import":
            p.i += 1
            p.take("ident")
        elif s == "set_option":
            p.i += 1
            p.take("ident")
            if p.peek()[0] not in ("ident", "nat"):
                raise AuditError("set_option without a value", where)
            p.i += 1
        elif s == "namespace":
            if cur is not None:
                raise AuditError("nested namespace is not supported", where)
            p.i += 1
            cur = {"ns": p.take("ident"), "line": ln, "defs": {}}
        elif s == "end":
            p.i += 1
            name = p.take("ident")
            if cur is None or cur["ns"] != name:
                raise AuditError(f"`end {name}` does not close the open namespace", where)
            out.append(cur)
            cur = None
        elif s == "def":
            if cur is None:
                raise AuditError("`def` outside a namespace", where)
            p.i += 1
            name = p.take("ident")
            p.take("sym", ":")
            ty = []
            while p.peek()[0] not in ("assign", None):
                ty.append(p.peek()[1])
                p.i += 1
            p.take("assign")
            kind = _TYPES.get(" ".join(ty))
            if kind is None:
                raise AuditError(f"unsupported type `{' '.join(ty)}` for `{name}`", where)
            if name in cur["defs"]:
                raise AuditError(f"`{name}` defined twice in namespace {cur['ns']}", where)
            if kind == "nat":
                val = p.nat()
            elif kind == "ints":
                val = p.list_of(p.integer)
            elif kind == "dense":
                val = p.list_of(lambda: p.list_of(p.integer))
            else:
                val = p.list_of(lambda: p.list_of(p.pair))
            cur["defs"][name] = (kind, val, ln)
        else:
            raise AuditError(f"unsupported command `{s}` (data modules may contain only import, set_option, namespace, def, end)", where)
    if cur is not None:
        raise AuditError(f"namespace {cur['ns']} is never closed", path)
    return out


# ======================================================================================= certificates
class Cert:
    """One certificate instance read from one source."""

    def __init__(self, label, source, fmt, line, m, n):
        self.label, self.source, self.fmt, self.line, self.m, self.n = label, source, fmt, line, m, n
        self.A = self.U = self.V = self.D = self.Uinv = self.Vinv = self.T = None
        self.d = None                       # sparse: the diagonal list
        self.wf_issues = []                 # sparse: canonical-form violations
        self.inverse_from = {"U": "file", "V": "file"}
        self.meta = {}

    def diag(self):
        """The diagonal of D as a list of length min(m, n)."""
        if self.d is not None:
            return list(self.d)
        return [self.D.rows[i].get(i, 0) for i in range(min(self.m, self.n))]

    def digest(self):
        h = hashlib.sha256()
        h.update(json.dumps([self.m, self.n, self.A.to_lists(), self.U.to_lists(), self.V.to_lists(), self.diag()]).encode())
        return h.hexdigest()


def cert_from_lean(ns, path):
    where = f"{path}:{ns['line']}"
    defs, name = ns["defs"], ns["ns"]
    if name.startswith("SNFCert.Data.Sparse."):
        want = {"mA": "nat", "nA": "nat", "d": "ints", **{k: "sparse" for k in SPARSE_NAMES}}
        fmt, short = "lean-sparse", name[len("SNFCert.Data.Sparse."):]
    elif name.startswith("SNFCert.Data."):
        want = {**{k: "dense" for k in DENSE_NAMES}, "mA": "nat", "nA": "nat"}
        fmt, short = "lean-dense", name[len("SNFCert.Data."):]
    else:
        raise AuditError(f"namespace `{name}` is not under SNFCert.Data", where)
    missing = [k for k in want if k not in defs and not (fmt == "lean-dense" and k in ("mA", "nA"))]
    extra = [k for k in defs if k not in want]
    if missing or extra:
        raise AuditError(f"namespace {name}: missing {missing or '-'}, unexpected {extra or '-'}", where)
    for k, (kind, _, ln) in defs.items():
        if kind != want[k]:
            raise AuditError(f"`{k}` has type kind `{kind}`, expected `{want[k]}`", f"{path}:{ln}")
    val = lambda k: defs[k][1]
    if fmt == "lean-sparse":
        m, n = val("mA"), val("nA")
    else:
        A = val("A")
        m = len(A)
        n = len(A[0]) if A else (val("nA") if "nA" in defs else None)
        if n is None:
            raise AuditError("cannot determine the number of columns of an empty A (no nA)", where)
        for k, want_v in (("mA", m), ("nA", n)):
            if k in defs and defs[k][1] != want_v:
                raise AuditError(f"{k} = {defs[k][1]} disagrees with the shape {m}x{n} of A", where)
    c = Cert(short, str(path), fmt, ns["line"], m, n)
    if fmt == "lean-dense":
        c.A = Mat.from_dense(val("A"), m, n, "A")
        c.U = Mat.from_dense(val("U"), m, m, "U")
        c.V = Mat.from_dense(val("V"), n, n, "V")
        c.D = Mat.from_dense(val("D"), m, n, "D")
        c.Uinv = Mat.from_dense(val("Uinv"), m, m, "Uinv")
        c.Vinv = Mat.from_dense(val("Vinv"), n, n, "Vinv")
    else:
        for k, (r, cc) in {"A": (m, n), "U": (m, m), "V": (n, n), "Uinv": (m, m), "Vinv": (n, n), "T": (m, n)}.items():
            setattr(c, k, Mat.from_sparse(val(k), r, cc, k, c.wf_issues))
        c.d = list(val("d"))
        if len(c.d) != min(m, n):
            raise AuditError(f"d has length {len(c.d)}, expected min(m, n) = {min(m, n)}", where)
    return c


# ---------------------------------------------------------------------------------- text certificates
_TITLE = re.compile(r"^\S+ n=\d+;.*$")
_HDR = re.compile(r"^(A|U|V|D|Uinv|Vinv) \((\d+) x (\d+)\)$")
_INT = re.compile(r"^(0|-?[1-9][0-9]*)$")


def parse_text_certs(text, path="<string>"):
    """-> list of Cert (formats text-v0 and text-v1).  Strict: blank lines, CRLF, odd integers, duplicate or missing
    matrices, header/row mismatches are all errors with the line number."""
    if "\r" in text:
        raise AuditError("CRLF line endings are not admitted (the format is LF only)", path)
    lines = text.split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    v1 = bool(lines) and lines[0] == "CERT 1"
    blocks, cur, i = [], None, 1 if v1 else 0
    while i < len(lines):
        ln = lines[i]
        where = f"{path}:{i + 1}"
        h = _HDR.match(ln)
        if h:
            if cur is None:
                raise AuditError("matrix block before any title line", where)
            name, r, c = h.group(1), int(h.group(2)), int(h.group(3))
            if name in cur["mats"]:
                raise AuditError(f"duplicate matrix {name} in `{cur['title']}`", where)
            rows = []
            for k in range(r):
                if i + 1 + k >= len(lines):
                    raise AuditError(f"{name}: expected {r} rows, the file ends after {k}", where)
                row_s = lines[i + 1 + k]
                rw = f"{path}:{i + 2 + k}"
                if row_s == "" and c != 0:
                    raise AuditError(f"{name}: blank line where a row of {c} integers is expected", rw)
                toks = row_s.split(" ") if row_s != "" else []
                for t in toks:
                    if not _INT.match(t):
                        raise AuditError(f"unsupported integer token {t!r} (admitted: 0 or -?[1-9][0-9]*, separated by single spaces)", rw)
                if len(toks) != c:
                    raise AuditError(f"{name}: row has {len(toks)} integers, the header says {c}", rw)
                rows.append([int(t) for t in toks])
            cur["mats"][name] = (rows, r, c, i + 1)
            i += 1 + r
        elif _TITLE.match(ln):
            if v1 and cur is not None:
                raise AuditError("a CERT 1 file contains exactly one certificate", where)
            cur = {"title": ln, "line": i + 1, "mats": {}}
            blocks.append(cur)
            i += 1
        else:
            raise AuditError(f"unexpected line {ln[:60]!r} (neither a title `<token> n=<digits>; ...` nor a header `X (r x c)`)", where)
    if not blocks:
        raise AuditError("no certificate found", path)
    certs = []
    for b in blocks:
        mats, where = b["mats"], f"{path}:{b['line']}"
        names = list(mats)
        if v1 and names != list(DENSE_NAMES):
            raise AuditError(f"a CERT 1 certificate has exactly the blocks {list(DENSE_NAMES)} in that order, found {names}", where)
        for req in ("A", "U", "V", "D"):
            if req not in mats:
                raise AuditError(f"`{b['title']}`: required matrix {req} is missing", where)
        m, n = mats["A"][1], mats["A"][2]
        want = {"A": (m, n), "U": (m, m), "V": (n, n), "D": (m, n), "Uinv": (m, m), "Vinv": (n, n)}
        for k, (rows, r, c, ln0) in mats.items():
            if (r, c) != want[k]:
                raise AuditError(f"`{b['title']}`: {k} is {r}x{c}, expected {want[k][0]}x{want[k][1]} (A is {m}x{n})", f"{path}:{ln0}")
        cert = Cert(b["title"].split()[0], str(path), "text-v1" if v1 else "text-v0", b["line"], m, n)
        cert.meta["title"] = b["title"]
        for k in DENSE_NAMES:
            if k in mats:
                setattr(cert, k, Mat.from_dense(mats[k][0], mats[k][1], mats[k][2], k))
        for k, X in (("Uinv", "U"), ("Vinv", "V")):
            if getattr(cert, k) is None:
                cert.inverse_from[X] = "computed by the audit (absent in the file)"
        certs.append(cert)
    return certs


# ======================================================================================= the checks
def smith_extras(d, m, n):
    """Signs and divisibility chain of the diagonal `d` (length min(m,n)), padded with zeros to n entries as in `diagEntry`."""
    full = list(d) + [0] * (n - len(d))
    neg = [j for j, x in enumerate(full) if x < 0]
    bad = [j for j in range(n - 1) if (full[j + 1] != 0 if full[j] == 0 else full[j + 1] % full[j] != 0)]
    return {"nonnegative": not neg, "negative_positions": neg[:5], "chain": not bad, "chain_breaks_at": bad[:5],
            "free_rank": sum(1 for x in full if x == 0), "torsion": [abs(x) for x in full if abs(x) > 1]}


def audit_cert(c, smith_required=False, fail_fast=False):
    """-> {'status': PASS|FAIL, 'checks': [...], 'smith': {...}}.  Math failures are FAIL; malformed data was already an AuditError."""
    checks, m, n = [], c.m, c.n

    def add(name, ok, detail="", required=True):
        checks.append({"name": name, "ok": bool(ok), "required": required, "detail": detail})
        return ok

    def stop():
        return fail_fast and any(x["required"] and not x["ok"] for x in checks)

    if c.fmt == "lean-sparse":
        add("sparse canonical form (checkShape)", not c.wf_issues,
            "; ".join(c.wf_issues[:3]) + (f" (+{len(c.wf_issues) - 3} more)" if len(c.wf_issues) > 3 else ""))
        UA = c.U.mul(c.A)
        add("U*A = T", UA.same(c.T), "" if UA.same(c.T) else UA.first_diff(c.T))
        if stop():
            return _finish(c, checks, smith_required)
        Dm = Mat.diagonal(c.d, m, n)
        add("T*V = diag(d)", c.T.mul(c.V).same(Dm), c.T.mul(c.V).first_diff(Dm))
        UAV = UA.mul(c.V)
        add("U*A*V = diag(d) (from U, A, V alone)", UAV.same(Dm), UAV.first_diff(Dm))
    else:
        UAV = c.U.mul(c.A).mul(c.V)
        add("U*A*V = D", UAV.same(c.D), UAV.first_diff(c.D))
        off = [(i, j) for i, row in enumerate(c.D.rows) for j in row if i != j]
        add("D is diagonal", not off, f"off-diagonal entry at {off[0]}" if off else "")
    if stop():
        return _finish(c, checks, smith_required)
    for X, Xinv, k in ((c.U, c.Uinv, "U"), (c.V, c.Vinv, "V")):
        src = c.inverse_from[k]
        if Xinv is None:
            try:
                Xinv = exact_inverse(X, k)
            except AuditError as e:                  # no integer inverse: the certificate is wrong, not unreadable
                add(f"{k} is unimodular (exact inverse over Z)", False, e.msg)
                continue
        I = Mat.identity(X.r)
        add(f"{k}*{k}inv = I", X.mul(Xinv).same(I), X.mul(Xinv).first_diff(I) if not X.mul(Xinv).same(I) else (
            "" if src == "file" else f"{k}inv {src}"))
        add(f"{k}inv*{k} = I", Xinv.mul(X).same(I), Xinv.mul(X).first_diff(I) if not Xinv.mul(X).same(I) else "")
    return _finish(c, checks, smith_required)


def _finish(c, checks, smith_required):
    d = c.diag()
    sm = smith_extras(d, c.m, c.n)
    req_ok = all(x["ok"] for x in checks if x["required"])
    smith_ok = sm["nonnegative"] and sm["chain"]
    status = "PASS" if req_ok and (smith_ok or not smith_required) else "FAIL"
    return {"status": status, "diagonalization_ok": req_ok, "smith": sm, "smith_ok": smith_ok,
            "smith_required": smith_required, "checks": checks}


# ======================================================================================= discovery
LEAN_MATRIX_RE = re.compile(r"def\s+\w+\s*:\s*List \(List (Int|\(Nat × Int\))\)")
HEADER_RE = re.compile(r"(?m)^(A|U|V|D|Uinv|Vinv) \(\d+ x \d+\)$")

PRODUCTION_TEXT = ("certs/*.txt", "certs/dp/*.txt", "data/crossmore/*.cert")
FIXTURE_PREFIXES = (("SNFCert/Cert/testdata/", "command and parser fixtures: most are deliberately invalid or edge-format"),
                    ("tests/golden/", "golden inputs of the Python suites; some deliberately malformed or tampered"),
                    ("experiments/", "experiment inputs and outputs (command experiments, external-consumer project)"),
                    ("docs/reports/", "evidence and probe artifacts of earlier audits (some demonstrate defects on purpose)"))
LEAN_EXCLUDED = (
    ("SNFCert/Roadmap/PsiS3Data.lean", "matrices Q, R, P1, P2, M, N of the Psi_S3 isomorphism, not an SNF certificate (their four equations are checked by the kernel in PsiS3.lean)"),
    ("experiments/hexprobe/*", "probe of the hex Smith library: one matrix `rows` per group, no certificate"),
)


def _is_text(path):
    try:
        with open(path, "rb") as f:
            return b"\0" not in f.read(8192)
    except OSError:
        return False


def discover(root):
    """Walk the repository and classify every candidate file.  Returns {'lean': [...], 'text': [...], 'excluded': [...],
    'unrecognised': [...], 'uncategorised': [...]}; each entry is (relative path, category, reason)."""
    res = {"lean_production": [], "text_production": [], "text_fixture": [], "excluded": [], "unrecognised": [], "uncategorised": []}
    for dirpath, dirnames, files in os.walk(root):
        dirnames[:] = sorted(d for d in dirnames if d not in SKIP_DIRS)
        for fn in sorted(files):
            p = Path(dirpath) / fn
            rel = p.relative_to(root).as_posix()
            if rel.startswith(SKIP_PREFIXES):
                continue
            if fn.endswith(".lean"):
                txt = p.read_text(encoding="utf-8", errors="replace")
                if "namespace SNFCert.Data." in txt:
                    (res["lean_production"] if rel.startswith("SNFCert/") else res["uncategorised"]).append((rel, "lean data", ""))
                elif LEAN_MATRIX_RE.search(txt):
                    reason = next((r for g, r in LEAN_EXCLUDED if fnmatch.fnmatch(rel, g)), None)
                    (res["excluded"] if reason else res["uncategorised"]).append((rel, "lean matrix literals", reason or ""))
            elif fn.endswith((".txt", ".cert")) and _is_text(p):
                txt = p.read_text(encoding="utf-8", errors="replace")
                if HEADER_RE.search(txt):
                    if any(fnmatch.fnmatch(rel, g) for g in PRODUCTION_TEXT):
                        res["text_production"].append((rel, "text certificate", ""))
                    else:
                        why = next((r for pre, r in FIXTURE_PREFIXES if rel.startswith(pre)), None)
                        (res["text_fixture"] if why else res["uncategorised"]).append((rel, "text certificate", why or ""))
                elif fn.endswith(".cert"):
                    why = next((r for pre, r in FIXTURE_PREFIXES if rel.startswith(pre)), None)
                    (res["unrecognised"] if why else res["uncategorised"]).append((rel, ".cert file without matrix headers", why or ""))
                else:
                    res["unrecognised"].append((rel, "text file without matrix headers", ""))
    return res


def strict_files(root):
    """Existing text files read by `#snf_cert "path" ... strict` in the Lean sources (their Smith extras are required).
    Occurrences in comments that name no existing file (`file.txt`, `dp<p>_interior.txt`) are ignored."""
    out = set()
    for p in Path(root, "SNFCert").rglob("*.lean"):
        for m in re.finditer(r'#snf_cert\s+"([^"]+)"([^\n]*)', p.read_text(encoding="utf-8", errors="replace")):
            if re.search(r"\bstrict\b", m.group(2)) and Path(root, m.group(1)).is_file():
                out.add(m.group(1))
    return out


# ======================================================================================= driver
def read_file(rel, root):
    p = Path(root, rel)
    text = p.read_bytes().decode("utf-8")          # bytes, not read_text: universal newlines would hide a CRLF
    if rel.endswith(".lean"):
        return [cert_from_lean(ns, rel) for ns in parse_lean_data(text, rel)]
    return parse_text_certs(text, rel)


def run_file(rel, root, strict, fail_fast=False):
    """-> list of records, one per certificate instance in the file; a reading error is one ERROR record."""
    try:
        certs = read_file(rel, root)
    except (AuditError, OSError, UnicodeDecodeError) as e:
        return [{"file": rel, "label": None, "fmt": None, "status": "ERROR", "error": str(e)}], []
    recs = []
    for c in certs:
        t0 = time.time()
        try:
            r = audit_cert(c, smith_required=(rel in strict), fail_fast=fail_fast)
        except AuditError as e:
            recs.append({"file": rel, "label": c.label, "fmt": c.fmt, "status": "ERROR", "error": str(e)})
            continue
        recs.append({"file": rel, "label": c.label, "fmt": c.fmt, "m": c.m, "n": c.n, "line": c.line,
                     "nnz_A": c.A.nnz(), "digest": c.digest(), "seconds": round(time.time() - t0, 3),
                     "inverse_from": dict(c.inverse_from), **r})
    return recs, certs


def mutations(c):
    """Single-entry mutations of one certificate: for each matrix, (a) +1 on its first nonzero entry, (b) 1 at its first zero
    entry (or +1 on `d[0]` / D's diagonal).  Returns [(description, mutated Cert)]."""
    out = []
    names = ("A", "U", "V", "Uinv", "Vinv") + (("T",) if c.fmt == "lean-sparse" else ("D",))

    def clone():
        k = Cert(c.label, c.source, c.fmt, c.line, c.m, c.n)
        for nm in ("A", "U", "V", "D", "Uinv", "Vinv", "T"):
            M = getattr(c, nm)
            setattr(k, nm, M.copy() if M is not None else None)
        k.d, k.wf_issues, k.inverse_from, k.meta = (list(c.d) if c.d is not None else None), [], dict(c.inverse_from), c.meta
        return k

    for nm in names:
        M = getattr(c, nm)
        if M is None or M.r == 0 or M.c == 0:
            continue
        i = next((i for i, r in enumerate(M.rows) if r), None)
        if i is not None:
            j = next(iter(M.rows[i]))
            k = clone()
            row = getattr(k, nm).rows[i]
            row[j] += 1
            if row[j] == 0:
                del row[j]
            out.append((f"{nm}[{i},{j}] += 1", k))
        z = next(((i, j) for i in range(M.r) for j in range(M.c) if j not in M.rows[i]), None)
        if z:
            k = clone()
            getattr(k, nm).rows[z[0]][z[1]] = 1
            out.append((f"{nm}[{z[0]},{z[1]}] := 1 (was 0)", k))
    if c.fmt == "lean-sparse" and c.d:
        k = clone()
        k.d[0] += 1
        out.append(("d[0] += 1", k))
    return out


def run_mutations(certs_by_file, strict):
    rows = []
    for rel, certs in certs_by_file:
        for c in certs:
            for desc, k in mutations(c):
                try:
                    r = audit_cert(k, smith_required=(rel in strict), fail_fast=True)
                    status, why = r["status"], "; ".join(f"{x['name']}: {x['detail'] or 'fails'}" for x in r["checks"] if x["required"] and not x["ok"])[:160]
                except AuditError as e:
                    status, why = "ERROR", str(e)[:160]
                rows.append({"file": rel, "label": c.label, "mutation": desc, "rejected": status != "PASS", "status": status, "why": why})
    return rows


def environment():
    import subprocess
    def git(*a):
        try:
            return subprocess.run(["git", *a], cwd=ROOT, capture_output=True, text=True, timeout=30).stdout.strip()
        except Exception as e:  # noqa: BLE001
            return f"unavailable ({e})"
    return {"python": sys.version.split()[0], "platform": platform.platform(), "machine": platform.machine(),
            "git_head": git("rev-parse", "HEAD"), "git_branch": git("rev-parse", "--abbrev-ref", "HEAD"),
            "git_status_short": git("status", "--short"), "utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}


def legacy_compare(pairs, all_certs):
    """`--cert NAME=FILE`: the Lean namespace NAME must equal the matching block of the text certificate FILE."""
    ok = True
    for pair in pairs:
        name, rel = pair.split("=", 1)
        lean = next((c for _, cs in all_certs for c in cs if c.fmt == "lean-dense" and c.label == name), None)
        if lean is None:
            print(f"  [FAIL] no dense Lean namespace named {name}")
            ok = False
            continue
        blocks = parse_text_certs(Path(ROOT, rel).read_bytes().decode("utf-8"), rel)
        good = [b for b in blocks if b.A.same(lean.A)]
        if len(good) != 1:
            print(f"  [FAIL] {name} vs {rel}: {len(good)} blocks with the same A")
            ok = False
            continue
        b = good[0]
        for k in DENSE_NAMES:
            X, Y = getattr(b, k), getattr(lean, k)
            if X is None:
                print(f"    {k}: absent in {rel} (the Lean file has the exporter's computed inverse)")
                continue
            same = X.same(Y)
            ok &= same
            print(f"    {k}: {'identical' if same else 'DIFFERENT (' + X.first_diff(Y) + ')'}")
    return ok


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--root", default=str(ROOT))
    ap.add_argument("--json")
    ap.add_argument("--mutate", action="store_true")
    ap.add_argument("--fixtures", action="store_true")
    ap.add_argument("--files", nargs="+")
    ap.add_argument("--cert", action="append", default=[])
    ap.add_argument("pairs", nargs="*", help="legacy NAME=FILE")
    a = ap.parse_args(argv)
    root = Path(a.root).resolve()
    strict = strict_files(root)
    t0 = time.time()
    report = {"environment": environment(), "root": str(root)}
    all_certs, recs, rc = [], [], 0

    if a.files:
        for rel in a.files:
            r, cs = run_file(os.path.relpath(Path(rel).resolve(), root), root, strict)
            recs += r
            all_certs.append((rel, cs))
        disc = None
    else:
        disc = discover(root)
        report["discovery"] = disc
        for rel, _, _ in disc["lean_production"] + disc["text_production"]:
            r, cs = run_file(rel, root, strict)
            recs += r
            all_certs.append((rel, cs))
    report["strict_files"] = sorted(strict)

    # ---- output: coverage
    if disc is not None:
        print("== DISCOVERY")
        for key, title in (("lean_production", "Lean data modules (namespace SNFCert.Data.*)"), ("text_production", "text certificates (production inputs)"),
                           ("text_fixture", "text certificates in fixtures / experiments (informational, see --fixtures)"),
                           ("excluded", "excluded Lean matrix files"), ("unrecognised", "text files without matrix headers (not certificates)"),
                           ("uncategorised", "UNCATEGORISED (needs a decision)")):
            print(f"  {title}: {len(disc[key])}")
        for rel, cat, why in disc["excluded"]:
            print(f"    excluded {rel}: {why}")
        bydir = {}
        for rel, _, _ in disc["unrecognised"]:
            bydir[os.path.dirname(rel)] = bydir.get(os.path.dirname(rel), 0) + 1
        for dname, cnt in sorted(bydir.items()):
            print(f"    not a certificate (no matrix headers): {cnt} file(s) in {dname}/")
        for rel, cat, why in disc["uncategorised"]:
            print(f"    UNCATEGORISED {rel} ({cat})")
        if disc["uncategorised"]:
            rc = 1
    print("== CERTIFICATES")
    for r in recs:
        if r["status"] == "ERROR":
            print(f"  ERROR  {r['file']}: {r['error']}")
            rc = 1
            continue
        extra = "" if r["smith_ok"] else f"  [diagonalization only: " + ", ".join(
            x for x, ok in (("signs", r["smith"]["nonnegative"]), ("chain", r["smith"]["chain"])) if not ok) + " not Smith-normalised" + (" -- REQUIRED by strict" if r["smith_required"] else "") + "]"
        print(f"  {r['status']:5} {r['file']} :: {r['label']} [{r['fmt']}] {r['m']}x{r['n']}  free rank {r['smith']['free_rank']}, torsion {r['smith']['torsion']}{extra}")
        for ck in r["checks"]:
            if not ck["ok"]:
                print(f"           failed: {ck['name']}: {ck['detail']}")
        if r["status"] != "PASS":
            rc = 1
    ok_recs = [r for r in recs if r["status"] != "ERROR"]
    digests = {}
    for r in ok_recs:
        digests.setdefault(r["digest"], []).append(r)
    print("== SUMMARY")
    print(f"  files read: {len(all_certs)}; certificate instances: {len(recs)} "
          f"(PASS {sum(r['status'] == 'PASS' for r in recs)}, FAIL {sum(r['status'] == 'FAIL' for r in recs)}, ERROR {sum(r['status'] == 'ERROR' for r in recs)})")
    print(f"  distinct certificates (same m, n, A, U, V, diag(D)): {len(digests)}")
    for dg, rs in sorted(digests.items(), key=lambda kv: kv[1][0]["file"]):
        if len(rs) > 1:
            print(f"    {dg[:12]} appears {len(rs)} times: " + ", ".join(f"{r['file']}::{r['label']}" for r in rs))
    report["instances"] = recs
    report["distinct"] = {dg[:16]: [f"{r['file']}::{r['label']}" for r in rs] for dg, rs in digests.items()}

    if a.cert or a.pairs:
        print("== LEGACY COMPARISON")
        rc |= 0 if legacy_compare(a.cert + a.pairs, all_certs) else 1
    if a.fixtures and disc is not None:
        print("== FIXTURES (informational: reader outcome only; not counted above)")
        fx = []
        for rel, _, why in disc["text_fixture"]:
            r, _ = run_file(rel, root, strict)
            for x in r:
                fx.append(x)
                why = x.get("error", "")[:110] if x["status"] == "ERROR" else "; ".join(
                    f"{ck['name']}: {ck['detail'][:50]}" for ck in x.get("checks", []) if ck["required"] and not ck["ok"])[:110] or (
                    "Smith extras (required: the file is read with `strict`)" if x["status"] == "FAIL" else "")
                print(f"  {x['status']:5} {rel} :: {x.get('label')}  {why}")
        report["fixtures"] = fx
    if a.mutate:
        print("== MUTATIONS (every one must be rejected)")
        mrows = run_mutations([(rel, cs) for rel, cs in all_certs if cs], strict)
        surv = [x for x in mrows if not x["rejected"]]
        by = {}
        for x in mrows:
            by.setdefault(f"{x['file']}::{x['label']}", [0, 0])
            by[f"{x['file']}::{x['label']}"][0] += 1
            by[f"{x['file']}::{x['label']}"][1] += x["rejected"]
        for k, (tot, rej) in by.items():
            print(f"  {rej}/{tot} rejected  {k}")
        print(f"  total {len(mrows)} mutations, rejected {len(mrows) - len(surv)}, SURVIVED {len(surv)}")
        for x in surv:
            print(f"    SURVIVED {x['file']}::{x['label']}: {x['mutation']}")
        report["mutations"] = mrows
        if surv:
            rc = 1
    print(f"== {'ALL OK' if rc == 0 else 'PROBLEMS FOUND'}  ({time.time() - t0:.1f} s)")
    if a.json:
        Path(a.json).write_text(json.dumps(report, indent=1, default=str))
    return rc


if __name__ == "__main__":
    sys.exit(main())
