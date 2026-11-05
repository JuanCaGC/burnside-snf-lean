import Lean

open Lean Elab Command

/-!
REVIEW: Experiment only: stdout is untrusted text, never a theorem or proof.
The cache key records executable, arguments and a program version string.
SNFCERT_ORACLE_VERSION overrides `cmd --version` (needed for nonstandard CLIs).
Cache hits suppress all command side effects: use stdout as the artifact, or keep
output files separately. This spike does not parse certificates or certify BC.
-/

private def checkedOutput (cmd : String) (args : Array String) : IO String := do
  -- Lake's macOS library path selects Lean's LLVM inside Julia (incompatible).
  -- Remove it only in the Julia child; retain the parent's environment otherwise.
  let env := if cmd == "julia" || cmd.endsWith "/julia" then
      #[("DYLD_LIBRARY_PATH", none), ("LD_LIBRARY_PATH", none)]
    else #[]
  let out ← try IO.Process.output { cmd, args, env } catch e =>
    throw <| IO.userError s!"oracle: cannot launch '{cmd}': {e}"
  if out.exitCode != 0 then
    throw <| IO.userError s!"oracle: '{cmd}' exited {out.exitCode}\n{out.stderr}\n{out.stdout}"
  return out.stdout

/-- REVIEW: Execute an untrusted process at elaboration time; cache stdout only.
The .key sidecar detects hash collisions before reusing a cached result. -/
private def runOracle (cmd : String) (args : Array String) : CommandElabM Unit := do
  try
    let version ← match ← IO.getEnv "SNFCERT_ORACLE_VERSION" with
      | some v => pure v
      | none => checkedOutput cmd #["--version"]
    let key := reprStr (cmd, args, version)
    let dir : System.FilePath := ".lake/snfcert-cache"
    let path := dir / s!"{hash key}.txt"
    let keyPath := dir / s!"{hash key}.key"
    IO.FS.createDirAll dir
    if (← path.pathExists) && (← keyPath.pathExists) then
      if (← IO.FS.readFile keyPath) != key then
        throwError "oracle: cache hash collision at {path}"
      logInfo m!"oracle cache HIT {path}\n{← IO.FS.readFile path}"
    else
      let stdout ← checkedOutput cmd args
      IO.FS.writeFile path stdout
      IO.FS.writeFile keyPath key
      logInfo m!"oracle cache MISS {path}\n{stdout}"
  catch e => throwError "{e.toMessageData}"

syntax (name := runOracleCmd) "#run_oracle " str (ppSpace str)* : command
elab_rules : command
  | `(#run_oracle $cmd:str $args:str*) => runOracle cmd.getString (args.map (fun arg => arg.getString))

#run_oracle "python3" "-c" "print('L2 trivial stdout')"
#run_oracle "python3" "-c" "print('L2 trivial stdout')"

-- Always probe the live environment, rather than a potentially stale cached value.
run_cmd do
  for key in ["PATH", "JULIA_PROJECT", "HOME", "DYLD_LIBRARY_PATH", "LD_LIBRARY_PATH"] do
    logInfo m!"inherited {key}={repr (← IO.getEnv key)}"

-- Set SNFCERT_SPIKE_JULIA=1 to opt into the slower external demonstration.
-- HOME expansion is done explicitly: IO.Process does not run a shell.
run_cmd do
  if (← IO.getEnv "SNFCERT_SPIKE_JULIA") == some "1" then
    let home ← IO.getEnv "HOME"
    let some home := home | throwError "HOME is missing"
    let args := #[s!"--project={home}/Groups/bc", "scripts/julia/export_group.jl",
      "S3", "experiments/L2/S3.group"]
    runOracle "julia" args
    runOracle "julia" args
