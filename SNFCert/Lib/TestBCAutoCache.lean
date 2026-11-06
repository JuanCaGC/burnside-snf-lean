import SNFCert.Lib.BCAuto

/-!
# Tests of the cache protocol and the time-out of `#bc_auto` (Task A2)

Fake producers: `tests/golden/fake_oracle/` (`fake.py`; modes `zero`, `badD`, `sleep`, `deaf`), selected with
`set_option snfCert.oracle "python"` and `snfCert.scriptsDir`.  Every test uses its own cache directory below
`.lake/snfcert-a2-test/` (recreated by an `#eval`), paths relative to the project root.

* (a) a hostile producer that returns a *coherent* all-zero certificate (valid SNF data, wrong matrix), and one whose `U·A·V ≠ D`:
  rejected (with the pre-check, and by the kernel with `precheck false`); **the cache directory stays empty**;
* (b) a valid entry whose `.in` file no longer matches (so the command asks the producer again) is **not overwritten** by a bad run;
  afterwards a good producer repairs the entry and `check` mode hits it;
* (c) time-out: a producer that sleeps (and one that ignores SIGTERM) is killed, its grandchild too; error message; no leftovers;
* (c') A6 (audit 2, finding 1): a producer whose parent exits at once while a grandchild keeps the pipes open: the deadline covers the pipes;
* (e) A6 (audit 2, finding 4): the published bytes are the verified ones, even if a descendant of the producer rewrites its output file later;
* (d) normal path with the real `scripts/snf_py.py`: MISS publishes exactly `.in` + `.cert`, no temporary file; second use is a HIT.
-/

set_option linter.style.longLine false
set_option linter.hashCommand false
set_option linter.style.setOption false

open System in
/-- (re)create an empty directory. -/
def a2Reset (d : FilePath) : IO Unit := do
  if ← d.pathExists then IO.FS.removeDirAll d
  IO.FS.createDirAll d

open System in
/-- sorted names of the entries of `d` (`[]` if `d` does not exist). -/
def a2Ls (d : FilePath) : IO (List String) := do
  if !(← d.pathExists) then return []
  let es ← d.readDir
  return (es.toList.map (·.fileName)).mergeSort (· ≤ ·)

open System in
/-- assert that the directory `d` has exactly the entries `expected`. -/
def a2Expect (d : FilePath) (expected : List String) : IO Unit := do
  let got ← a2Ls d
  unless got == expected do
    throw <| IO.userError s!"A2 test: directory {d} contains {got}, expected {expected}"

/-- is the process `pid` (read from the file) gone?  Polls up to 3 s (the grandchild is reaped by init). -/
def a2Dead (pidFile : System.FilePath) : IO Unit := do
  let pid := (← IO.FS.readFile pidFile).trimAscii.toString
  for _ in [0:60] do
    let o ← IO.Process.output { cmd := "kill", args := #["-0", pid] }
    if o.exitCode != 0 then return
    IO.sleep 50
  throw <| IO.userError s!"A2 test: process {pid} (from {pidFile}) is still alive"

#eval a2Reset ".lake/snfcert-a2-test"

/-! ## (a) hostile producers: nothing is persisted -/

set_option snfCert.cacheDir ".lake/snfcert-a2-test/a" in
set_option snfCert.oracle "python" in
set_option snfCert.scriptsDir "tests/golden/fake_oracle/zero" in
/-- error: #bc_auto: the certificate's A is not the relation matrix of BC_2(G) for this group: entry (0,0) is -1 in the model's matrix and 0 in the certificate's A
(#bc_auto: the certificate came from cache MISS, produced by python → .lake/snfcert-a2-test/a/C3_n2_909617d5f303d53e.cert; it was not accepted, so it was not stored: the cache was not modified.) -/
#guard_msgs in
#bc_auto group "tests/golden/C3.group" n 2 as A2_zero
#eval a2Expect ".lake/snfcert-a2-test/a" []

set_option snfCert.cacheDir ".lake/snfcert-a2-test/a" in
set_option snfCert.oracle "python" in
set_option snfCert.scriptsDir "tests/golden/fake_oracle/badD" in
/-- error: #bc_auto: the certificate is not valid: U·A·V ≠ D (first difference at entry (0,0): left side has -1, right side has 0)
(#bc_auto: the certificate came from cache MISS, produced by python → .lake/snfcert-a2-test/a/C3_n2_909617d5f303d53e.cert; it was not accepted, so it was not stored: the cache was not modified.) -/
#guard_msgs in
#bc_auto group "tests/golden/C3.group" n 2 as A2_badD
#eval a2Expect ".lake/snfcert-a2-test/a" []

-- without the elaborator-side pre-check the *kernel* has to reject: same outcome
set_option snfCert.precheck false in
set_option snfCert.cacheDir ".lake/snfcert-a2-test/a" in
set_option snfCert.oracle "python" in
set_option snfCert.scriptsDir "tests/golden/fake_oracle/zero" in
/-- error: #bc_auto: the kernel rejected the check `the certificate's A is the relation matrix of the model BCModel n (enum table) (entry by entry)` (kernel: (kernel) application type mismatch)
(#bc_auto: the certificate came from cache MISS, produced by python → .lake/snfcert-a2-test/a/C3_n2_909617d5f303d53e.cert; it was not accepted, so it was not stored: the cache was not modified.) -/
#guard_msgs in
#bc_auto group "tests/golden/C3.group" n 2 as A2_zero_kernel
#eval a2Expect ".lake/snfcert-a2-test/a" []

/-! ## (b) a valid entry is not overwritten by a bad run; a good run repairs it -/

-- a valid S3 entry (copied from the golden cache) whose `.in` has an extra trailing line: the command treats it as a miss
#eval show IO Unit from do
  a2Reset ".lake/snfcert-a2-test/b"
  for ext in ["cert", "in"] do
    IO.FS.writeFile s!".lake/snfcert-a2-test/b/S3_n2_e5031fc4c856d798.{ext}"
      ((← IO.FS.readFile s!"tests/golden/cache/S3_n2_e5031fc4c856d798.{ext}") ++ (if ext == "in" then "\n" else ""))

set_option snfCert.cacheDir ".lake/snfcert-a2-test/b" in
set_option snfCert.oracle "python" in
set_option snfCert.scriptsDir "tests/golden/fake_oracle/zero" in
/-- error: #bc_auto: the certificate's A is not the relation matrix of BC_2(G) for this group: entry (0,0) is 1 in the model's matrix and 0 in the certificate's A
(#bc_auto: the certificate came from cache MISS, produced by python → .lake/snfcert-a2-test/b/S3_n2_e5031fc4c856d798.cert; it was not accepted, so it was not stored: the cache was not modified.) -/
#guard_msgs in
#bc_auto group "tests/golden/S3.group" n 2 as A2_b

#eval show IO Unit from do
  a2Expect ".lake/snfcert-a2-test/b" ["S3_n2_e5031fc4c856d798.cert", "S3_n2_e5031fc4c856d798.in"]
  let c ← IO.FS.readFile ".lake/snfcert-a2-test/b/S3_n2_e5031fc4c856d798.cert"
  unless c == (← IO.FS.readFile "tests/golden/cache/S3_n2_e5031fc4c856d798.cert") do
    throw <| IO.userError "A2 test (b): the valid cached certificate was overwritten"
  let i ← IO.FS.readFile ".lake/snfcert-a2-test/b/S3_n2_e5031fc4c856d798.in"
  unless i == (← IO.FS.readFile "tests/golden/cache/S3_n2_e5031fc4c856d798.in") ++ "\n" do
    throw <| IO.userError "A2 test (b): the cached input file was modified"

-- a good producer (the real `scripts/snf_py.py`) repairs the entry (same declaration name: the failed run left no trace)
set_option snfCert.cacheDir ".lake/snfcert-a2-test/b" in
set_option snfCert.oracle "python" in
#guard_msgs (drop info) in
#bc_auto group "tests/golden/S3.group" n 2 as A2_b
#eval show IO Unit from do
  a2Expect ".lake/snfcert-a2-test/b" ["S3_n2_e5031fc4c856d798.cert", "S3_n2_e5031fc4c856d798.in"]
  unless (← IO.FS.readFile ".lake/snfcert-a2-test/b/S3_n2_e5031fc4c856d798.in") == (← IO.FS.readFile "tests/golden/cache/S3_n2_e5031fc4c856d798.in") do
    throw <| IO.userError "A2 test (b): the .in file was not repaired"

set_option snfCert.cacheDir ".lake/snfcert-a2-test/b" in
/-- info: #bc_auto: A2_b_check : BC_2(S3) ≃+ ℤ^0 × Π ℤ/dᵢ with d = [2]; A is 26×11 (oracle certificate, cache HIT .lake/snfcert-a2-test/b/S3_n2_e5031fc4c856d798.cert) -/
#guard_msgs in
#bc_auto group "tests/golden/S3.group" n 2 check as A2_b_check

/-! ## (c) time-out -/

set_option snfCert.cacheDir ".lake/snfcert-a2-test/c" in
set_option snfCert.oracle "python" in
set_option snfCert.scriptsDir "tests/golden/fake_oracle/sleep" in
set_option snfCert.oracleTimeoutSec 1 in
/-- error: #bc_auto: the Python producer failed: `python3` did not finish within snfCert.oracleTimeoutSec = 1 s and was killed -/
#guard_msgs in
#bc_auto group "tests/golden/C3.group" n 2 as A2_sleep
#eval a2Expect ".lake/snfcert-a2-test/c" []
#eval a2Dead ".lake/snfcert-a2-test/gchild.pid"   -- the grandchild `sleep 300` died with the process group

-- a producer that ignores SIGTERM is stopped by the SIGKILL escalation
set_option snfCert.cacheDir ".lake/snfcert-a2-test/c" in
set_option snfCert.oracle "python" in
set_option snfCert.scriptsDir "tests/golden/fake_oracle/deaf" in
set_option snfCert.oracleTimeoutSec 1 in
/-- error: #bc_auto: the Python producer failed: `python3` did not finish within snfCert.oracleTimeoutSec = 1 s and was killed -/
#guard_msgs in
#bc_auto group "tests/golden/C3.group" n 2 as A2_deaf
#eval a2Expect ".lake/snfcert-a2-test/c" []
#eval a2Dead ".lake/snfcert-a2-test/deaf.pid"

/-! ## (c') the deadline also covers stdout/stderr held open by a descendant (A6, audit 2 finding 1) -/

open SNFCert.Lib in
#eval show IO Unit from do
  a2Reset ".lake/snfcert-a2-test/c2"
  IO.FS.createDirAll ".lake/snfcert-a2-test"
  IO.FS.writeFile ".lake/snfcert-a2-test/c2/in.txt" "T\nA (1 x 1)\n1\n"
  let t0 ← IO.monoMsNow
  -- the parent exits immediately (status 0, no output file); a grandchild `sleep 6` holds the inherited pipes.  Limit: 1 s.
  let r ← (runProducer "python3" #["tests/golden/fake_oracle/orphan/snf_py.py", ".lake/snfcert-a2-test/c2/in.txt",
      ".lake/snfcert-a2-test/c2/out.cert"] ".lake/snfcert-a2-test/c2/out.cert" false 1).toBaseIO
  let dt := (← IO.monoMsNow) - t0
  match r with
  | .ok _ => throw <| IO.userError "A2 test (c'): the orphan producer was not reported as a time-out"
  | .error e =>
    unless (toString e).endsWith "did not finish within snfCert.oracleTimeoutSec = 1 s and was killed" do
      throw <| IO.userError s!"A2 test (c'): unexpected error: {e}"
  unless dt < 3500 do   -- before the fix: ≈ 6000 ms (the whole life of the grandchild)
    throw <| IO.userError s!"A2 test (c'): the deadline was not enforced on the pipes ({dt} ms with a 1 s limit)"
#eval a2Dead ".lake/snfcert-a2-test/orphan.pid"      -- the grandchild died with the process group

/-! ## (e) the published bytes are the verified ones (A6, audit 2 finding 4) -/

-- The fake producer writes the valid golden S3 certificate, then starts a detached descendant (own stdio, same process group)
-- that overwrites the producer's output file with garbage 0.3 s later, i.e. after `#bc_auto` read it but while it is verifying.
set_option snfCert.cacheDir ".lake/snfcert-a2-test/e" in
set_option snfCert.oracle "python" in
set_option snfCert.scriptsDir "tests/golden/fake_oracle/tamper" in
#guard_msgs (drop info) in
#bc_auto group "tests/golden/S3.group" n 2 as A6_tamper
#eval show IO Unit from do
  IO.sleep 1500        -- let the descendant finish its overwrite (it targets the producer's temporary file, not the cache entry)
  a2Expect ".lake/snfcert-a2-test/e" ["S3_n2_e5031fc4c856d798.cert", "S3_n2_e5031fc4c856d798.in"]
  for ext in ["cert", "in"] do
    unless (← IO.FS.readFile s!".lake/snfcert-a2-test/e/S3_n2_e5031fc4c856d798.{ext}") == (← IO.FS.readFile s!"tests/golden/cache/S3_n2_e5031fc4c856d798.{ext}") do
      throw <| IO.userError s!"A6 test (e): the published .{ext} is not the verified one"

/-! ## (d) normal path: real producer, MISS then HIT, exactly `.in` + `.cert` in the cache -/

set_option snfCert.cacheDir ".lake/snfcert-a2-test/d" in
set_option snfCert.oracle "python" in
#guard_msgs (drop info) in
#bc_auto group "tests/golden/C3.group" n 2 as A2_d
#eval a2Expect ".lake/snfcert-a2-test/d" ["C3_n2_909617d5f303d53e.cert", "C3_n2_909617d5f303d53e.in"]

set_option snfCert.cacheDir ".lake/snfcert-a2-test/d" in
/-- info: #bc_auto: A2_d_hit : BC_2(C3) ≃+ ℤ^1 × Π ℤ/dᵢ with d = []; A is 4×5 (oracle certificate, cache HIT .lake/snfcert-a2-test/d/C3_n2_909617d5f303d53e.cert) -/
#guard_msgs in
#bc_auto group "tests/golden/C3.group" n 2 check as A2_d_hit

#print axioms A2_d
