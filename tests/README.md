# tests/ — negative tests and golden inputs

These files exist to be **rejected** or to feed rejection tests; they are not results of the project.

* `tests/lean/A3KernelOff.lean` — checks that `#snf_cert`, `#bc_cert` and `#bc_auto` refuse to run when the kernel's type checker is switched off. Run by CI gate 11 (`kernel-off test`).
* `tests/lean/A6TargetAxiom.lean` — declares an `axiom` **on purpose** to check that `#snf_cert … target` rejects a target that depends on it. It lives outside `SNFCert/` because the CI token gate forbids `axiom` declarations below `SNFCert/`. Run by CI gate 10 (`target-axiom test`).
* `tests/golden/` — golden inputs (group tables, certificates, caches), some deliberately malformed (`bad_A.cert`, `truncated.cert`, `bad_nonassoc.group`, `cache_tampered/`, …), used by the Python suites and by the command tests.
* Other negative-test fixtures live in `SNFCert/NegativeTests*.lean` and `SNFCert/Cert/Test*.lean`; they belong to the test libraries of `lakefile.toml` (`SNFCertCertTests`, and the aggregate `SNFCertTests`) and are **not** imported by `SNFCert.lean`
  (one of them, `SNFCert.Cert.TestTarget.RmSorry`, depends on `sorryAx` by design).

Run them with `bash scripts/ci.sh`. See [`REVIEWING.md`](../REVIEWING.md) §6 for why `sorry`, `native_decide` or `axiom` appear in these places and nowhere else in the built library.
