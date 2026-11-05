"""FAKE (hostile or broken) SNF producers for the tests of `#bc_auto` (task A2).  NOT a real producer; used only by
SNFCert/Lib/TestBCAutoCache.lean through `set_option snfCert.scriptsDir "tests/golden/fake_oracle/<mode>"`.

Same command line as scripts/snf_py.py:  IN OUT --from-cert --name N --nn K
modes:
  zero    writes a COHERENT certificate (U*A*V = D, U*Uinv = 1, V*Vinv = 1) for the all-zero matrix of the right shape
          (valid SNF data, but not the model's relation matrix: only the A = relationRows link can reject it)
  badD    copies the real A from IN, but U = V = 1 and D = 0, so U*A*V != D
  sleep   never finishes (60 s); also starts a grandchild `sleep 300` whose pid is written to .lake/snfcert-a2-test/gchild.pid
  deaf    ignores SIGTERM and sleeps (only SIGKILL stops it); its pid goes to .lake/snfcert-a2-test/deaf.pid
"""
import os, re, signal, subprocess, sys, time


def read_A(path):
    lines = open(path).read().split("\n")
    for i, ln in enumerate(lines):
        mt = re.match(r"^A \((\d+) x (\d+)\)$", ln)
        if mt:
            r, c = int(mt[1]), int(mt[2])
            return [[int(x) for x in lines[i + 1 + k].split()] for k in range(r)]
    sys.exit("no A block")


def eye(k):
    return [[int(i == j) for j in range(k)] for i in range(k)]


def zeros(m, n):
    return [[0] * n for _ in range(m)]


def write_cert(path, A, U, V, D, Ui, Vi):
    out = ["CERT 1", "FAKE n=2; fake oracle (A2 test)"]
    for key, M in (("A", A), ("U", U), ("V", V), ("D", D), ("Uinv", Ui), ("Vinv", Vi)):
        out.append(f"{key} ({len(M)} x {len(M[0])})")
        out += [" ".join(map(str, r)) for r in M]
    open(path, "w").write("\n".join(out) + "\n")


def main(mode):
    inp, outp = sys.argv[1], sys.argv[2]
    A = read_A(inp)
    m, n = len(A), len(A[0])
    if mode == "zero":
        write_cert(outp, zeros(m, n), eye(m), eye(n), zeros(m, n), eye(m), eye(n))
    elif mode == "badD":
        write_cert(outp, A, eye(m), eye(n), zeros(m, n), eye(m), eye(n))
    elif mode in ("sleep", "deaf"):
        os.makedirs(".lake/snfcert-a2-test", exist_ok=True)
        if mode == "deaf":
            signal.signal(signal.SIGTERM, signal.SIG_IGN)
            open(".lake/snfcert-a2-test/deaf.pid", "w").write(str(os.getpid()))
        else:
            g = subprocess.Popen(["sleep", "300"])
            open(".lake/snfcert-a2-test/gchild.pid", "w").write(str(g.pid))
        time.sleep(60)
        write_cert(outp, zeros(m, n), eye(m), eye(n), zeros(m, n), eye(m), eye(n))   # never reached in the tests
    else:
        sys.exit("unknown mode " + mode)
