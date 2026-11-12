import Lean
import SNFCert.Lib.BCCert

/-!
# `#bc_auto group "g.txt" n 2 [via julia|python] [check] as T` (Task F4, oracle mode)

```lean
#bc_auto group "tests/golden/S3.group" n 2 as BC2_S3           -- computes, asks an SNF producer if needed, kernel-checks
#bc_auto group "tests/golden/S3.group" n 2 check as BC2_S3     -- CI mode: cache only, never starts an external program
```

**Design (decision F4).**  The relation matrix of the Lean model (`GTab.relationRows`, 26×11 for S₃) is *not* the matrix of
Julia's `bc_direct` (24×11) nor of Theorem 5.2 (10×7), and the theorem needs the **model's** matrix.  So the oracle does not
need any Burnside code:

1. Lean reads the group file and computes `relationRows n` of the model itself, in the interpreter (untrusted evaluation;
   the kernel re-computes it later);
2. Lean writes this matrix as a text file (title line + `A (m x k)` block), asks an *SNF producer*
   (`scripts/julia/snf_oracle.jl`: Oscar's `snf_with_transform`; fallback `scripts/snf_py.py`) for a `CERT 1` file, and keeps it
   in a cache directory;
3. the certificate is parsed and goes through exactly the same back end as `#bc_cert` (`addBcDecls`): the kernel checks the group
   axioms, `A = denseRows (relationRows n)`, the SNF identities and the invariants.

The statement comes from the group file and `n` alone.  Whatever the producer returns can only make the command fail: the
producer is not trusted.  Cache: `<snfCert.cacheDir>/<label>_n<n>_<hash>.{in,cert}`, keyed by the *text of the input matrix* (the `.in`
file is compared on every hit, so a hash collision cannot return another matrix' certificate); the cached certificate is
re-verified by the kernel on every use.  `check` (or `set_option snfCert.offline true`) forbids starting any process.

**Cache publication (task A2).**  The producer never writes into the cache.  It reads a temporary copy of the input and writes
a temporary certificate (`<base>.<pid>-<time>.{in,cert}.tmp`, unique, in the cache directory); the certificate is parsed and goes
through the *same* back end as a cache hit (`addBcDecls`: pre-checks and kernel); **only if that succeeds** are the temporary
files are published, but not the ones the producer wrote (audit 2: a descendant could still modify them): Lean writes the
*verified text* itself (`certText`, and the input matrix) to fresh `<tmp>.pub` files and renames those (`IO.FS.rename`, atomic on
one file system) to the final names, `.cert` first and `.in` last (`.in` is what makes an entry visible).  The two renames are
*not* one transaction: if the second fails, the new `.cert` may already have replaced an old one (the entry stays invisible or
is re-verified on use; nothing unverified is ever trusted).  On any other failure the temporaries are deleted and the cache is
left exactly as it was.  The producer is started in its own process group and killed (SIGTERM, then SIGKILL after a grace
period) when it exceeds `snfCert.oracleTimeoutSec` (default 600; 0 = no limit); the limit also covers the end of its
stdout/stderr (see `runProducer`).

Options: `snfCert.cacheDir` (default `.lake/snfcert-cache`), `snfCert.oracle` (`auto`|`julia`|`python`), `snfCert.julia` (the
Julia executable; default `$SNFCERT_JULIA` or `julia`), `snfCert.juliaProject` (default `$SNFCERT_JULIA_PROJECT`, else the
default environment), `snfCert.python` (default `python3`), `snfCert.scriptsDir` (default `scripts`, then
`.lake/packages/SNFCert/scripts`).  On macOS `DYLD_LIBRARY_PATH`/`LD_LIBRARY_PATH` are removed for the Julia child only (Lake sets
the former to Lean's libraries, whose LLVM clashes with Julia's; `docs/reports/L2L5_julia_oracle.md`).
-/

set_option linter.style.longLine false

open Lean Elab Command Meta SNFCert SNFCert.BC SNFCert.Cert

namespace SNFCert.Lib

register_option snfCert.cacheDir : String := {
  defValue := ".lake/snfcert-cache"
  descr := "#bc_auto: directory of cached SNF certificates"
}
register_option snfCert.offline : Bool := {
  defValue := false
  descr := "#bc_auto: never start an external program (cache only); same as the `check` keyword"
}
register_option snfCert.oracle : String := {
  defValue := "auto"
  descr := "#bc_auto: SNF producer: auto (julia, then python), julia, or python"
}
register_option snfCert.julia : String := {
  defValue := ""
  descr := "#bc_auto: Julia executable (default $SNFCERT_JULIA or `julia`)"
}
register_option snfCert.juliaProject : String := {
  defValue := ""
  descr := "#bc_auto: Julia project with Oscar (default $SNFCERT_JULIA_PROJECT, else Julia's default environment)"
}
register_option snfCert.python : String := {
  defValue := "python3"
  descr := "#bc_auto: Python executable for the fallback producer scripts/snf_py.py"
}
register_option snfCert.oracleTimeoutSec : Nat := {
  defValue := 600
  descr := "#bc_auto: wall-clock limit in seconds for each SNF producer process (0 = no limit); on expiry the process group is killed and the producer counts as failed"
}
register_option snfCert.scriptsDir : String := {
  defValue := "scripts"
  descr := "#bc_auto: directory with julia/snf_oracle.jl and snf_py.py"
}

/-- The input of the SNF producer: title line and the `A (m x k)` block. -/
def matrixInputText (label : String) (n : Nat) (rows : List (List Int)) (k : Nat) : String :=
  let body := rows.map fun r => " ".intercalate (r.map toString)
  "\n".intercalate (s!"{label} n={n}; relation matrix of the Lean model BCModel (input for an SNF producer)" ::
    s!"A ({rows.length} x {k})" :: body) ++ "\n"

private def hex (x : UInt64) : String := String.ofList (Nat.toDigits 16 x.toNat)

/-- Cache base path (without extension) for an input text. -/
def cacheBase (dir : String) (label : String) (n : Nat) (input : String) : System.FilePath :=
  (System.FilePath.mk dir) / s!"{label}_n{n}_{hex (hash input)}"

/-- Find `rel` (e.g. `julia/snf_oracle.jl`) in the scripts directory, else in `.lake/packages/SNFCert/scripts`. -/
def findScript (dir rel : String) : IO String := do
  for base in [dir, ".lake/packages/SNFCert/scripts"] do
    let p : System.FilePath := (System.FilePath.mk base) / rel
    if ← p.pathExists then return p.toString
  throw <| IO.userError s!"cannot find the producer script `{rel}` (looked in `{dir}` and `.lake/packages/SNFCert/scripts`); set snfCert.scriptsDir"

/-- Grace period between SIGTERM and SIGKILL when a producer exceeds its time limit (ms). -/
def killGraceMs : Nat := 2000

/-- Poll `child` every 25 ms until it exits or `limitMs` (0 = unlimited) elapses; `some code` if it exited. -/
private def waitUntil {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg) (limitMs : Nat) :
    IO (Option UInt32) := do
  let t0 ← IO.monoMsNow
  repeat
    if let some c ← child.tryWait then return some c
    if limitMs != 0 && (← IO.monoMsNow) - t0 ≥ limitMs then return none
    IO.sleep 25
  return none

/-- Poll `done` every 25 ms until it holds (`true`) or `limitMs` (0 = unlimited) have passed since `t0` (`false`). -/
private def pollUntil (done : IO Bool) (t0 : Nat) (limitMs : Nat) : IO Bool := do
  repeat
    if ← done then return true
    if limitMs != 0 && (← IO.monoMsNow) - t0 ≥ limitMs then return false
    IO.sleep 25
  return false

/-- Run a producer and return the text of the output file. `env` strips the loader paths for Julia.

The child runs in its own session/process group (`setsid`) so that a time-out kills it *and* whatever it started.  The
`timeoutSec` seconds (0 = no limit) are ONE deadline for (i) the child's exit **and** (ii) the end of its stdout/stderr (EOF):
a descendant that inherited the pipes and outlives the parent (audit 2, finding 1: parent exits at once, grandchild keeps the
pipes open) is therefore also covered.  On expiry the whole group receives SIGTERM (plus `Child.kill` for the child itself),
and if the child or the pipes are still not finished `killGraceMs` later, SIGKILL for the group via the system `kill` command
(the group id is the child's pid thanks to `setsid`, and it stays reserved while any member lives).  A time-out is an `IO` error,
which `produceCert` treats like any other producer failure.  Limits (documented, not hidden): a descendant that leaves the group
itself (`setsid`/`setpgid`) while holding the pipes survives the SIGKILL; we then stop waiting for the pipes after another
grace period and still report the time-out (the reader threads are leaked).  (`IO.Process.output` cannot be used: it blocks until
the child ends.) -/
def runProducer (cmd : String) (args : Array String) (outPath : System.FilePath) (isJulia : Bool)
    (timeoutSec : Nat := 0) : IO String := do
  let env := if isJulia then #[("DYLD_LIBRARY_PATH", none), ("LD_LIBRARY_PATH", none)] else #[]
  if ← outPath.pathExists then IO.FS.removeFile outPath
  let child ← try IO.Process.spawn { cmd, args, env, stdin := .null, stdout := .piped, stderr := .piped, setsid := true }
    catch e => throw <| IO.userError s!"cannot launch `{cmd}`: {e}"
  -- drain both pipes concurrently (as `IO.Process.output` does), so a chatty child cannot block on a full pipe
  let outTask ← IO.asTask child.stdout.readToEnd Task.Priority.dedicated
  let errTask ← IO.asTask child.stderr.readToEnd Task.Priority.dedicated
  let t0 ← IO.monoMsNow
  let limitMs := timeoutSec * 1000
  let pipesDone : IO Bool := do pure ((← IO.hasFinished outTask) && (← IO.hasFinished errTask))
  -- (i) the child itself, (ii) EOF on both pipes, under the same deadline
  let exited ← waitUntil child limitMs
  let code? : Option UInt32 ←
    match exited with
    | none => pure none
    | some c => pure (if ← pollUntil pipesDone t0 limitMs then some c else none)
  let some code := code? | do
    let pid := child.pid
    let sig (s : String) : IO Unit :=
      try discard <| IO.Process.output { cmd := "kill", args := #[s, "--", s!"-{pid}"], stdin := .null } catch _ => pure ()
    let reaped ← IO.mkRef exited.isSome
    let settled : IO Bool := do
      unless ← reaped.get do
        if (← child.tryWait).isSome then reaped.set true
      pure ((← reaped.get) && (← pipesDone))
    unless exited.isSome do (try child.kill catch _ => pure ())
    sig "-TERM"
    let t1 ← IO.monoMsNow
    unless ← pollUntil settled t1 killGraceMs do
      sig "-KILL"                                    -- best effort; the group id equals the child's pid
      discard <| pollUntil settled (← IO.monoMsNow) killGraceMs
    if ← outPath.pathExists then (try IO.FS.removeFile outPath catch _ => pure ())
    throw <| IO.userError s!"`{cmd}` did not finish within snfCert.oracleTimeoutSec = {timeoutSec} s and was killed"
  let stdout ← IO.ofExcept outTask.get
  let stderr ← IO.ofExcept errTask.get
  if code != 0 then
    let tail (s : String) := String.intercalate "\n" ((s.splitOn "\n").reverse.take 12).reverse
    -- (if the program could not even be executed, the forked child's stdout is a copy of our own pending output: show stderr only)
    let detail := if stderr.trimAscii.isEmpty then tail stdout else tail stderr
    throw <| IO.userError s!"`{cmd}` exited with code {code}: {detail.trimAscii}"
  unless ← outPath.pathExists do
    throw <| IO.userError s!"`{cmd}` finished but did not write `{outPath}`"
  IO.FS.readFile outPath

/-- Ask the producers. Returns `(producer name, certificate text)`. -/
def produceCert (opts : Options) (inPath outPath : System.FilePath) (label : String) (n : Nat) :
    CommandElabM (String × String) := do
  let which := snfCert.oracle.get opts
  let scripts := snfCert.scriptsDir.get opts
  let juliaCmd ← do
    let o := snfCert.julia.get opts
    if o != "" then pure o else pure ((← IO.getEnv "SNFCERT_JULIA").getD "julia")
  let juliaProj ← do
    let o := snfCert.juliaProject.get opts
    if o != "" then pure o else pure ((← IO.getEnv "SNFCERT_JULIA_PROJECT").getD "")
  let pyCmd := snfCert.python.get opts
  let timeoutSec := snfCert.oracleTimeoutSec.get opts
  let viaJulia : IO String := do
    let script ← findScript scripts "julia/snf_oracle.jl"
    let args := (if juliaProj != "" then #[s!"--project={juliaProj}"] else #[]) ++
      #[script, inPath.toString, outPath.toString]
    runProducer juliaCmd args outPath true timeoutSec
  let viaPython : IO String := do
    let script ← findScript scripts "snf_py.py"
    runProducer pyCmd #[script, inPath.toString, outPath.toString, "--from-cert", "--name", label, "--nn", toString n]
      outPath false timeoutSec
  -- IO-level `try`: a `try … catch` in `CommandElabM` would replay earlier log messages on the next error
  let attempt (x : IO String) : IO (Except String String) := do
    match ← x.toBaseIO with
    | .ok s => pure (.ok s)
    | .error e => pure (.error (toString e))
  match which with
  | "julia" =>
    match ← attempt viaJulia with
    | .ok s => return ("julia", s)
    | .error e => throwError "#bc_auto: the Julia producer failed: {e}"
  | "python" =>
    match ← attempt viaPython with
    | .ok s => return ("python", s)
    | .error e => throwError "#bc_auto: the Python producer failed: {e}"
  | "auto" =>
    match ← attempt viaJulia with
    | .ok s => return ("julia", s)
    | .error e =>
      logWarning m!"#bc_auto: Julia producer failed, falling back to Python: {e}"
      match ← attempt viaPython with
      | .ok s => return ("python", s)
      | .error e2 => throwError "#bc_auto: no SNF producer worked.\nJulia: {e}\nPython: {e2}"
  | other => throwError "#bc_auto: unknown snfCert.oracle `{other}` (expected auto, julia or python)"

/-- The controlled copy (written by Lean itself, never opened by the producer) that gets published: `<tmp>.pub`. -/
def pubOf (tmp : System.FilePath) : System.FilePath := System.FilePath.mk (tmp.toString ++ ".pub")

/-- Delete the temporary files of a rejected or failed run (never the final cache files). -/
def discardTmp (tmpIn tmpCert : System.FilePath) : IO Unit := do
  for p in [tmpIn, tmpCert, pubOf tmpIn, pubOf tmpCert] do
    try if ← p.pathExists then IO.FS.removeFile p catch _ => pure ()

/-- `#bc_auto group "g.txt" n 2 [via julia|python] [check] as T`.

REVIEW: the declared statement is exactly that of `#bc_cert` (see there) for the group of `g.txt` and `n`; the certificate is
obtained from an untrusted SNF producer applied to the model's own relation matrix (or read from the cache), and re-verified
by the kernel.  `check` (cache only) never starts a process; a cache miss is an error in that mode. -/
syntax (name := bcAutoCmd) "#bc_auto " &"group " str &" n " num (&" via " (&"julia" <|> &"python"))? (&" check")? " as " ident : command

@[command_elab bcAutoCmd] def elabBcAuto : CommandElab := fun stx => do
  refuseKernelOff "#bc_auto"
  let some gpath := stx[2].isStrLit? | throwUnsupportedSyntax
  let some n := stx[4].isNatLit? | throwUnsupportedSyntax
  let viaOpt : Option String :=
    if stx[5].isNone then none
    else some ((stx[5][1].reprint.getD "").trimAscii.toString)
  let checkMode := !stx[6].isNone
  let id := stx[8]
  let opts ← getOptions
  let opts := match viaOpt with
    | some v => opts.set `snfCert.oracle v
    | none => opts
  let offline := checkMode || snfCert.offline.get opts
  let verbose := snfCert.verbose.get opts
  let g ← loadGroup "#bc_auto" gpath
  if let some msg := g.diagnose then
    throwError "#bc_auto: {gpath}: the group file is not a group table: {msg}"
  -- 1. the model's relation matrix (interpreter; untrusted, re-computed by the kernel)
  let t0 ← IO.monoMsNow
  let (rows, k) := modelOf g n
  if rows.isEmpty || k == 0 then
    throwError "#bc_auto: BC_{n}({g.label}) has {rows.length} relation rows and {k} symbols; the certificate formats need a non-empty matrix (a trivial or one-generator presentation is not supported)"
  let dense := denseRows k rows
  if verbose then logInfo m!"#bc_auto: relation matrix {rows.length}×{k} computed in the interpreter: {(← IO.monoMsNow) - t0} ms"
  let input := matrixInputText g.label n dense k
  -- 2. cache lookup / producer
  let dir := snfCert.cacheDir.get opts
  let base := cacheBase dir g.label n input
  let inPath := base.addExtension "in"
  let certPath := base.addExtension "cert"
  let mut how := ""
  let mut howShort := ""      -- `how` without the (non-deterministic) timing: used in error messages
  let mut certText := ""
  -- temporary files of a cache miss: `some (tmpIn, tmpCert)` until published or discarded (task A2)
  let mut fresh : Option (System.FilePath × System.FilePath) := none
  let hit ← do
    if (← certPath.pathExists) && (← inPath.pathExists) then pure ((← IO.FS.readFile inPath) == input)
    else pure false
  if hit then
    certText ← IO.FS.readFile certPath
    howShort := s!"cache HIT {certPath}"
    how := howShort
  else if offline then
    throwError "#bc_auto: check mode: no cached certificate for this group and n (expected `{certPath}` with its `.in` file) and external programs are not allowed. Generate it once without `check` (needs Julia+Oscar or Python), or provide a certificate with `#bc_cert`."
  else
    let t1 ← IO.monoMsNow
    IO.FS.createDirAll dir
    let uniq := s!"{← IO.Process.getPID}-{hex (← IO.monoNanosNow).toUInt64}"
    let tmpIn := System.FilePath.mk s!"{base}.{uniq}.in.tmp"
    let tmpCert := System.FilePath.mk s!"{base}.{uniq}.cert.tmp"
    fresh := some (tmpIn, tmpCert)
    IO.FS.writeFile tmpIn input
    let (prod, text) ← try produceCert opts tmpIn tmpCert g.label n
      catch e => discardTmp tmpIn tmpCert; throw e
    certText := text
    howShort := s!"cache MISS, produced by {prod} → {certPath}"
    how := s!"cache MISS, produced by {prod} in {(← IO.monoMsNow) - t1} ms → {certPath}"
  -- 3. parse and verify exactly as `#bc_cert`; a fresh certificate enters the cache only after this succeeded
  let c ← match parseCert certText none with
    | .ok c => pure c
    | .error e =>
      if let some (ti, tc) := fresh then
        discardTmp ti tc
        throwError "#bc_auto: the certificate returned by the producer is malformed: {e}\n(#bc_auto: the cache was not modified.)"
      throwError "#bc_auto: the certificate ({certPath}) is malformed: {e}"
  let whoShort : String := howShort
  try
    addBcDecls stx id "#bc_auto" g n c false (some (rows, k)) s!"oracle certificate, {how}"
  catch e =>
    if let some (ti, tc) := fresh then
      discardTmp ti tc
      throwError "{e.toMessageData}\n(#bc_auto: the certificate came from {whoShort}; it was not accepted, so it was not stored: the cache was not modified.)"
    throwError "{e.toMessageData}\n(#bc_auto: the certificate came from {whoShort}; it was not accepted. Delete the cache files `{inPath}` and `{certPath}` to regenerate it.)"
  if let some (ti, tc) := fresh then
    -- publish (audit 2, finding 4): the files the producer wrote (`ti`, `tc`) are NOT renamed, since a descendant of the producer
    -- could still modify them.  We write the very text that was parsed and verified (`certText`; `input` for the `.in` file) to
    -- fresh files `<tmp>.pub` that only Lean has opened, and rename those: `.cert` first, `.in` last.  The two renames are
    -- NOT one transaction: if the second fails, the new `.cert` is already in place; the entry stays invisible (a hit needs
    -- `.in` to equal the input) and a certificate is re-verified on every use anyway.
    try
      IO.FS.writeFile (pubOf tc) certText
      IO.FS.writeFile (pubOf ti) input
      IO.FS.rename (pubOf tc) certPath
      IO.FS.rename (pubOf ti) inPath
      discardTmp ti tc
    catch ex =>
      discardTmp ti tc
      logWarning m!"#bc_auto: the certificate was verified but could not be stored in the cache ({ex.toMessageData}); it will be recomputed next time"

end SNFCert.Lib
