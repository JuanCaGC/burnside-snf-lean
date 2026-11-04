import Lake
open System Lake DSL

/-! Scratch project for task C3: builds the `HexSmithTheory` dependency closure of
`kim-em/hex-dev@84fc884` (vendored, sparse checkout under `vendor/hex-dev`) against OUR Lean/Mathlib.
Only the pieces of upstream's `lakefile.lean` needed for that closure are reproduced. -/

package hexprobe where
  -- NOTE: upstream sets doc.verso := true (needs the `verso` package); we leave it off.
  leanOptions := #[⟨`maxSynthPendingDepth, (3 : Nat)⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.35.0"

private def hexArithOTarget (pkg : Package) (src : String) : FetchM (Job FilePath) := do
  let stem := (src.dropEnd 2).toString
  let oFile := pkg.dir / defaultBuildDir / "HexArith" / "ffi" / s!"{stem}.o"
  let srcTarget ← inputTextFile <| pkg.dir / "vendor" / "hex-dev" / "HexArith" / "ffi" / src
  buildFileAfterDep oFile srcTarget fun srcFile => do
    let flags := #["-I", (← getLeanIncludeDir).toString, "-fPIC", "-O3", "-DLEAN_EXPORTING"]
    createParentDirs oFile
    proc {
      cmd := "cc"
      args := #["-c", "-o", oFile.toString, srcFile.toString] ++ flags
      env := #[("TMPDIR", some (← IO.FS.realPath (oFile.parent.getD ".")).toString)]
    }

target hexarithWideO pkg : FilePath := hexArithOTarget pkg "wide_arith.c"
target hexarithGcdO pkg : FilePath := hexArithOTarget pkg "extended_gcd.c"

@[default_target]
lean_lib HexBasic where srcDir := "vendor/hex-dev"

lean_lib HexArith where
  srcDir := "vendor/hex-dev"
  precompileModules := true

lean_lib HexArithNative where
  srcDir := "vendor/hex-dev"
  roots := #[`HexArithNative]
  globs := #[.one `HexArithNative, .one `HexArith.UInt64.Wide, .one `HexArith.Nat.ExtendedGcd]
  precompileModules := true
  moreLinkObjs := #[hexarithWideO, hexarithGcdO]
  moreLinkArgs := #["-lgmp"]

lean_lib HexMatrix where srcDir := "vendor/hex-dev"
lean_lib HexRowReduce where srcDir := "vendor/hex-dev"
lean_lib HexDeterminant where srcDir := "vendor/hex-dev"
lean_lib HexHermite where
  srcDir := "vendor/hex-dev"
  precompileModules := true
lean_lib HexSmith where
  srcDir := "vendor/hex-dev"
  precompileModules := true
lean_lib HexMatrixTheory where srcDir := "vendor/hex-dev"
lean_lib HexRowReduceTheory where srcDir := "vendor/hex-dev"
lean_lib HexHermiteTheory where srcDir := "vendor/hex-dev"
lean_lib HexSmithTheory where srcDir := "vendor/hex-dev"

-- Upstream test modules, built to check the tactic works on our toolchain.
lean_lib HexSmithTheoryTests where
  srcDir := "vendor/hex-dev"
  roots := #[`HexSmithTheory.Tests, `HexSmithTheory.QuickstartTests, `HexSmithTheory.LintTests]

-- Our main-project sources, compiled read-only from the repository root into this scratch project's build dir.
lean_lib SNFCert where
  srcDir := "../.."
  roots := #[`SNFCert.Core, `SNFCert.Torsion, `SNFCert.Checker, `SNFCert.Data.Snf, `SNFCert.Data.C2S3,
    `SNFCert.Instances, `SNFCert.InstancesC2S3]

-- Probe files (data, checks, `smith` runs, bridge).
lean_lib HexProbe where
  globs := #[.submodules `HexProbe]
