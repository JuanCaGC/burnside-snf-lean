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

/-- Run a producer and return the text of the output file. `env` strips the loader paths for Julia. -/
def runProducer (cmd : String) (args : Array String) (outPath : System.FilePath) (isJulia : Bool) : IO String := do
  let env := if isJulia then #[("DYLD_LIBRARY_PATH", none), ("LD_LIBRARY_PATH", none)] else #[]
  if ← outPath.pathExists then IO.FS.removeFile outPath
  let out ← try IO.Process.output { cmd, args, env, stdin := .null }
    catch e => throw <| IO.userError s!"cannot launch `{cmd}`: {e}"
  if out.exitCode != 0 then
    let tail (s : String) := String.intercalate "\n" ((s.splitOn "\n").reverse.take 12).reverse
    -- (if the program could not even be executed, the forked child's stdout is a copy of our own pending output: show stderr only)
    let detail := if out.stderr.trimAscii.isEmpty then tail out.stdout else tail out.stderr
    throw <| IO.userError s!"`{cmd}` exited with code {out.exitCode}: {detail.trimAscii}"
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
  let viaJulia : IO String := do
    let script ← findScript scripts "julia/snf_oracle.jl"
    let args := (if juliaProj != "" then #[s!"--project={juliaProj}"] else #[]) ++
      #[script, inPath.toString, outPath.toString]
    runProducer juliaCmd args outPath true
  let viaPython : IO String := do
    let script ← findScript scripts "snf_py.py"
    runProducer pyCmd #[script, inPath.toString, outPath.toString, "--from-cert", "--name", label, "--nn", toString n]
      outPath false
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

/-- `#bc_auto group "g.txt" n 2 [via julia|python] [check] as T`.

REVIEW: the declared statement is exactly that of `#bc_cert` (see there) for the group of `g.txt` and `n`; the certificate is
obtained from an untrusted SNF producer applied to the model's own relation matrix (or read from the cache), and re-verified
by the kernel.  `check` (cache only) never starts a process; a cache miss is an error in that mode. -/
syntax (name := bcAutoCmd) "#bc_auto " &"group " str &" n " num (&" via " (&"julia" <|> &"python"))? (&" check")? " as " ident : command

@[command_elab bcAutoCmd] def elabBcAuto : CommandElab := fun stx => do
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
  let mut certText := ""
  let hit ← do
    if (← certPath.pathExists) && (← inPath.pathExists) then pure ((← IO.FS.readFile inPath) == input)
    else pure false
  if hit then
    certText ← IO.FS.readFile certPath
    how := s!"cache HIT {certPath}"
  else if offline then
    throwError "#bc_auto: check mode: no cached certificate for this group and n (expected `{certPath}` with its `.in` file) and external programs are not allowed. Generate it once without `check` (needs Julia+Oscar or Python), or provide a certificate with `#bc_cert`."
  else
    let t1 ← IO.monoMsNow
    IO.FS.createDirAll dir
    IO.FS.writeFile inPath input
    let tmp := base.addExtension "tmp"
    let (prod, text) ← produceCert opts inPath tmp g.label n
    IO.FS.writeFile certPath text
    if (← tmp.pathExists) then IO.FS.removeFile tmp
    certText := text
    how := s!"cache MISS, produced by {prod} in {(← IO.monoMsNow) - t1} ms → {certPath}"
  -- 3. parse and verify exactly as `#bc_cert`
  let c ← match parseCert certText none with
    | .ok c => pure c
    | .error e => throwError "#bc_auto: the certificate ({certPath}) is malformed: {e}"
  let who : String := how
  try
    addBcDecls stx id "#bc_auto" g n c false (some (rows, k)) s!"oracle certificate, {who}"
  catch e =>
    throwError "{e.toMessageData}\n(#bc_auto: the certificate came from {who}; it was not accepted. Delete the cache files `{inPath}` and `{certPath}` to regenerate it.)"

end SNFCert.Lib
