import SNFCert.BC.Stage.S4

/-!
# R1 experiment: is `dropTrivialRows`' quadratic `acc.contains` the S₄ bottleneck?  (NOT imported by the root)

Benchmarks, on the real S₄ chunks (`Stage.S4.chunksL`: 2568 raw rows -> 542 rows), in the kernel:
* `bench_norm`  : normalise + drop empty rows only (common to both variants);
* `bench_old`   : the model's fold (`dedupRun`, i.e. `acc.contains r` / `acc ++ [r]`);
* `bench_fast`  : hash buckets (256) + reversed accumulator.
`fast = old` is only *tested* here (by `decide +kernel` on S₄); see `docs/reports/R1_lean_perf.md` §4 for the status of a proof.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option profiler true
set_option profiler.threshold 500
namespace R1
open SNFCert SNFCert.BC SNFCert.BC.Stage.S4

/-- Cheap hash of a row (Nat arithmetic only: GMP-accelerated in the kernel). -/
def hashRow (r : SparseRow) : ℕ :=
  r.foldl (fun s p => (s * 1000003 + p.1 * 7919 + p.2.natAbs * 31 +
    (match p.2 with | Int.ofNat _ => 0 | Int.negSucc _ => 17)) % 1000000007) 0

def nB : ℕ := 256

def fastStep (st : List SparseRow × List (List SparseRow)) (r : SparseRow) :
    List SparseRow × List (List SparseRow) :=
  let i := hashRow r % nB
  if (st.2.getD i []).contains r then st else (r :: st.1, st.2.set i (r :: st.2.getD i []))

def normRows (cs : List (List SparseRow)) : List SparseRow :=
  (cs.flatten.map SparseRow.normalize).filter fun r => !r.isEmpty

def fastRun (cs : List (List SparseRow)) : List SparseRow :=
  ((normRows cs).foldl fastStep ([], List.replicate nB [])).1.reverse

#eval (normRows chunksL).length
#eval fastRun chunksL == rowsL
theorem bench_fast : fastRun chunksL = rowsL := by decide +kernel
theorem bench_old : GTab.dedupRun [] chunksL = rowsL := by decide +kernel

end R1
