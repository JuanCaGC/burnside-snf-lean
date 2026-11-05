# A5 — format edge cases and the «what does each command guarantee» table

Labels: **PROVED** (kernel/`#guard_msgs`, builds), **MEASURED** (I ran it), **READ** (code read, not run), **NOT DONE**.

## Part 1 — documentation
* **DONE.** `TRUST.md` §3d: one table, rows `#snf_cert` (sparse / dense), `… target`, `… strict`, `#bc_cert`, `#bc_auto`,
  `bc_of_check`/`bc_of_sparse_check`, plain `decide +kernel` instances; columns (a) statement, (b) kernel checks, (c) not checked,
  (d) pointers. Every cell is **READ** from the cited file:line (Cmd.lean, Lemmas.lean, Target.lean, BCCert.lean, BCAuto.lean,
  BCGeneric.lean, BC2*.lean); the `0 × n` target limit and the unselected-block message are **MEASURED** (`TestEdge`).
  Not verified: `#bc_cert … n 0` behaviour (READ only: syntax takes any numeral), the Python exporter on empty dimensions.
* **Stale statements** (audit §5), checked one by one on master:
  already fixed before this task: `TRUST.md` «A wrong datum…» (now limited to the selected block), `TRUST.md` gap 3/6 (A₅ done), README A₅ line,
  `docs/design/library.md` header note, `L1_snf_cert_cmd.md` summary item 6.
  changed here: `README.md:70` («derived from the definition» → executable model + pointer to `TRUST.md` §4),
  `docs/reports/R9_a5_fast.md` §0 item 1 («from the definition» → «from the executable model», gaps named),
  `TRUST.md` §3 (unselected blocks), `docs/guide/library/README.md` (edge-case bullet).

## Part 2 — format policy and edge cases
* **Unselected blocks. DONE, MEASURED.** Policy: selection semantics + an `info` line naming the blocks that were not validated
  (`Parse.parseCertInfo`, `Cmd.lean`). No new failure mode. Stricter «validate all» not done (changes which files are accepted).
  Two existing pins (`TestNegative.lean`, `X_ok_blk`, `X_ok_idx`) gained that info line: that is the only message change.
  `TestSmall` uses `certs/snf_certificates.txt` with `block`, so it now also logs the info line; those commands are not pinned, I could not run `TestSmall`
  here (its data modules were not built in this worktree), only read that it has no `#guard_msgs` on them.
* **Zero dimensions. DONE, MEASURED.** `Parse.lean` no longer rejects them; sizes come from headers (`Block.dims`). `0×2`, `2×0`, `0×0`
  pass in sparse, dense, `strict`, and (`Matrix`) `target`, with the kernel; `#print axioms` of one of them lists only the 3 standard axioms.
  No change to `Lemmas`, the sparse checker or `Certificate.sound`. One elaborator-side fix: `checkTarget` read `n` from the first row (wrong for `0×n`).
  A `List (List ℤ)` target cannot express `0×n` (documented).
* **Pins `TestEdge.lean` (new, 28 commands).** accepted: tabs, CRLF, no final newline, `-0`, `0002`, 101-digit entry (both designs), title lie;
  rejected: `+2`, U+2212, U+00A0. Data from `scripts/cert_make_edge.py`; `.gitattributes` marks them `-text` so git does not rewrite the CRLF file.
* **Title lie. DOCUMENTED** in `docs/spec/formats.md` («Política de formato» §4).

## Verification
`lake env lean` on `Parse`, `Cmd`, `TestEdge`, `TestNegative`: clean. `scripts/check_layers.py`: OK. Full `bash scripts/ci.sh`: see the PR description.
