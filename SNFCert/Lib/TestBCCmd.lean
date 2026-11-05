import SNFCert.Lib.BCAuto

/-!
# Tests of `#bc_cert` and `#bc_auto` (Task F4)

Golden files: `tests/golden/` (groups `S3 C3`, certificates `S3.cert C3.cert` produced by `scripts/julia/snf_oracle.jl`
(`CERT 1`), `S3.legacy.cert` = the same without the version line, the cache `tests/golden/cache/` filled by
`scripts/snf_py.py`; negative fixtures are derived by `tests/golden/make_negatives.py`).  The paths are relative to the
project root (the directory in which `lake build` runs).

* positive: both commands, both designs, both certificate formats, cache hit, `check` mode; `#print axioms` of every
  generated theorem (printed, not guarded, so the CI axioms gate sees them);
* negative (`#guard_msgs`): wrong group, wrong `n`, tampered certificate, truncated or malformed files, non-associative
  table, non-group table / wrong certificate with `precheck false` (the **kernel** must reject), missing files,
  missing cache in `check` mode (and: `check` never launches the producer), no producer available;
* "no trace": after every failure no declaration (not even `X.table`) remains.
-/

set_option linter.style.longLine false
set_option linter.hashCommand false
set_option linter.style.setOption false

/-! ## Positive tests -/

/-- info: #bc_cert: S3_cert : BC_2(S3) ≃+ ℤ^0 × Π ℤ/dᵢ with d = [2]; A is 26×11 (certificate `tests/golden/S3.cert`, block `S3 n=2; Oscar snf_with_transform of the Lean model's relation matrix`) -/
#guard_msgs in
#bc_cert group "tests/golden/S3.group" n 2 cert "tests/golden/S3.cert" as S3_cert

-- legacy (header-less) certificate, dense design
#guard_msgs (drop info) in
#bc_cert group "tests/golden/S3.group" n 2 cert "tests/golden/S3.legacy.cert" dense as S3_legacy_dense

#guard_msgs (drop info) in
#bc_cert group "tests/golden/C3.group" n 2 cert "tests/golden/C3.cert" as C3_cert

-- oracle mode, CI form: the certificate comes from the golden cache; no process is started
set_option snfCert.cacheDir "tests/golden/cache"

/-- info: #bc_auto: S3_auto : BC_2(S3) ≃+ ℤ^0 × Π ℤ/dᵢ with d = [2]; A is 26×11 (oracle certificate, cache HIT tests/golden/cache/S3_n2_e5031fc4c856d798.cert) -/
#guard_msgs in
#bc_auto group "tests/golden/S3.group" n 2 check as S3_auto

#guard_msgs (drop info) in
#bc_auto group "tests/golden/C3.group" n 2 check as C3_auto

-- `check` never starts a process, even if a (missing) producer is configured and the cache is empty
set_option snfCert.julia "/nonexistent/julia" in
set_option snfCert.cacheDir "tests/golden/empty_cache" in
/-- error: #bc_auto: check mode: no cached certificate for this group and n (expected `tests/golden/empty_cache/C3_n2_909617d5f303d53e.cert` with its `.in` file) and external programs are not allowed. Generate it once without `check` (needs Julia+Oscar or Python), or provide a certificate with `#bc_cert`. -/
#guard_msgs in
#bc_auto group "tests/golden/C3.group" n 2 check as C3_nocache

-- the statement is the same for the hand-written theorem route: it is a statement about the user's table
/-- info: S3_cert.isGroup : S3_cert.table.IsGroupTab -/
#guard_msgs in
#check (S3_cert.isGroup : S3_cert.table.IsGroupTab)

#print axioms S3_cert
#print axioms S3_legacy_dense
#print axioms C3_cert
#print axioms S3_auto
#print axioms C3_auto
#print axioms S3_cert.isGroup

/-! ## Negative tests: user inputs -/

-- wrong group for the certificate (S3's certificate with C3's table): the shapes differ
/-- error: #bc_cert: the certificate does not match BC_2(G) for this group: the model has 4 relation rows and 5 symbols (a 4×5 matrix) but the certificate's A is 26×11. (Is it the matrix of Theorem 5.2 or of `bc_direct`, or a different group or `n`? The Lean model has its own relation matrix, see docs/guide/library/tutorial_U2.md.) -/
#guard_msgs in
#bc_cert group "tests/golden/C3.group" n 2 cert "tests/golden/S3.cert" as N_wrong_group

-- wrong n
/-- error: #bc_cert: the certificate does not match BC_3(G) for this group: the model has 50 relation rows and 18 symbols (a 50×18 matrix) but the certificate's A is 26×11. (Is it the matrix of Theorem 5.2 or of `bc_direct`, or a different group or `n`? The Lean model has its own relation matrix, see docs/guide/library/tutorial_U2.md.) -/
#guard_msgs in
#bc_cert group "tests/golden/S3.group" n 3 cert "tests/golden/S3.cert" as N_wrong_n

-- tampered A (the pre-check names the entry)
/-- error: #bc_cert: the certificate's A is not the relation matrix of BC_2(G) for this group: entry (0,0) is 1 in the model's matrix and 2 in the certificate's A -/
#guard_msgs in
#bc_cert group "tests/golden/S3.group" n 2 cert "tests/golden/bad_A.cert" as N_bad_A

-- tampered U, tampered D
/-- error: #bc_cert: the certificate is not valid: U·A·V ≠ D (first difference at entry (0,0): left side has 2, right side has 1) -/
#guard_msgs in
#bc_cert group "tests/golden/S3.group" n 2 cert "tests/golden/bad_U.cert" as N_bad_U

/-- error: #bc_cert: the certificate is not valid: U·A·V ≠ D (first difference at entry (0,0): left side has 1, right side has 3) -/
#guard_msgs in
#bc_cert group "tests/golden/S3.group" n 2 cert "tests/golden/bad_D.cert" as N_bad_D

-- malformed certificates
/-- error: #bc_cert: tests/golden/truncated.cert: line 30: block `S3 n=2; Oscar snf_with_transform of the Lean model's relation matrix`: matrix U has fewer than 26 rows (file ends at line 33) -/
#guard_msgs in
#bc_cert group "tests/golden/S3.group" n 2 cert "tests/golden/truncated.cert" as N_truncated

/-- error: #bc_cert: tests/golden/bad_version.cert: line 1: unsupported certificate version `CERT 2` (this reader knows `CERT 1` and the legacy header-less format) -/
#guard_msgs in
#bc_cert group "tests/golden/S3.group" n 2 cert "tests/golden/bad_version.cert" as N_version

/-- error: #bc_cert: tests/golden/bad_order.cert: `CERT 1`: the matrices must be exactly [A, U, V, D, Uinv, Vinv] in this order; found [A, V, U, D, Uinv, Vinv] -/
#guard_msgs in
#bc_cert group "tests/golden/S3.group" n 2 cert "tests/golden/bad_order.cert" as N_order

-- bad group files
/-- error: #bc_cert: the group file is not a group table: element 2 has no left inverse (column 2 does not contain the identity 0) -/
#guard_msgs in
#bc_cert group "tests/golden/bad_nonassoc.group" n 2 cert "tests/golden/S3.cert" as N_nonassoc

/-- error: #bc_cert: tests/golden/bad_truncated.group: truncated group file: the table has 3 rows, `order 6` requires 6 (file ends at line 6) -/
#guard_msgs in
#bc_cert group "tests/golden/bad_truncated.group" n 2 cert "tests/golden/S3.cert" as N_gtrunc

/-- error: #bc_cert: tests/golden/bad_version.group: line 1: unsupported group-file version `GROUP 2` (this reader knows `GROUP 1`) -/
#guard_msgs in
#bc_cert group "tests/golden/bad_version.group" n 2 cert "tests/golden/S3.cert" as N_gversion

/-- error: #bc_cert: cannot read the group file `tests/golden/missing.group` (looked in the working directory and next to the Lean file) -/
#guard_msgs in
#bc_cert group "tests/golden/missing.group" n 2 cert "tests/golden/S3.cert" as N_missing

/-! ## Negative tests: the KERNEL must reject (no elaborator-side pre-check) -/

section kernel
set_option snfCert.precheck false

/-- error: #bc_cert: the kernel rejected the check `the certificate's A is the relation matrix of the model BCModel n (enum table) (entry by entry)` (kernel: (kernel) application type mismatch) -/
#guard_msgs in
#bc_cert group "tests/golden/S3.group" n 2 cert "tests/golden/bad_A.cert" as K_bad_A

/-- error: #bc_cert: the kernel rejected the check `T·V = D` (kernel: (kernel) application type mismatch) -/
#guard_msgs in
#bc_cert group "tests/golden/S3.group" n 2 cert "tests/golden/bad_U.cert" as K_bad_U

/-- error: #bc_cert: the kernel rejected the check `U·A·V = D` (kernel: (kernel) application type mismatch) -/
#guard_msgs in
#bc_cert group "tests/golden/S3.group" n 2 cert "tests/golden/bad_D.cert" dense as K_bad_D

/-- error: #bc_cert: the kernel rejected the check `the table satisfies the group axioms (shape, identity 0, inverses, associativity)` (kernel: (kernel) application type mismatch) -/
#guard_msgs in
#bc_cert group "tests/golden/bad_nonassoc.group" n 2 cert "tests/golden/S3.cert" as K_nonassoc

/-- error: #bc_cert: the kernel rejected the check `the number of relation rows of the model equals m (the rows of the certificate's A)` (kernel: (kernel) application type mismatch) -/
#guard_msgs in
#bc_cert group "tests/golden/C3.group" n 2 cert "tests/golden/S3.cert" as K_wrong_group
end kernel

/-! ## No trace of a failed command -/

/-- error: Unknown identifier `N_bad_A` -/
#guard_msgs in
#check N_bad_A
/-- error: Unknown identifier `K_bad_A.table` -/
#guard_msgs in
#check K_bad_A.table
/-- error: Unknown identifier `K_nonassoc.table` -/
#guard_msgs in
#check K_nonassoc.table
/-- error: Unknown identifier `K_nonassoc.isGroup` -/
#guard_msgs in
#check K_nonassoc.isGroup

-- declaring the same name twice is an error
/-- error: #bc_cert: `S3_cert` is already declared -/
#guard_msgs in
#bc_cert group "tests/golden/S3.group" n 2 cert "tests/golden/S3.cert" as S3_cert

/-! ## Negative tests: oracle mode -/

-- the configured producer does not exist (no fallback when the producer is named)
set_option snfCert.julia "/nonexistent/julia" in
set_option snfCert.cacheDir ".lake/snfcert-test-cache" in
/-- error: #bc_auto: the Julia producer failed: `/nonexistent/julia` exited with code 255: could not execute external process '/nonexistent/julia' -/
#guard_msgs in
#bc_auto group "tests/golden/C3.group" n 2 via julia as O_nojulia

-- neither producer exists
set_option snfCert.julia "/nonexistent/julia" in
set_option snfCert.python "/nonexistent/python" in
set_option snfCert.cacheDir ".lake/snfcert-test-cache" in
/-- warning: #bc_auto: Julia producer failed, falling back to Python: `/nonexistent/julia` exited with code 255: could not execute external process '/nonexistent/julia'
---
error: #bc_auto: no SNF producer worked.
Julia: `/nonexistent/julia` exited with code 255: could not execute external process '/nonexistent/julia'
Python: `/nonexistent/python` exited with code 255: could not execute external process '/nonexistent/python' -/
#guard_msgs in
#bc_auto group "tests/golden/C3.group" n 2 as O_noproducer

-- non-group table in oracle mode
/-- error: #bc_auto: tests/golden/bad_nonassoc.group: the group file is not a group table: element 2 has no left inverse (column 2 does not contain the identity 0) -/
#guard_msgs in
#bc_auto group "tests/golden/bad_nonassoc.group" n 2 check as O_nonassoc

-- a cache entry whose `.in` file differs from the freshly computed matrix (hash collision or hand edit) is NOT used
set_option snfCert.cacheDir "tests/golden/cache_tampered" in
/-- error: #bc_auto: check mode: no cached certificate for this group and n (expected `tests/golden/cache_tampered/C3_n2_909617d5f303d53e.cert` with its `.in` file) and external programs are not allowed. Generate it once without `check` (needs Julia+Oscar or Python), or provide a certificate with `#bc_cert`. -/
#guard_msgs in
#bc_auto group "tests/golden/C3.group" n 2 check as O_tampered_cache
