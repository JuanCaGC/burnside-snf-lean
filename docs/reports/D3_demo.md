# D3 — demo kit for the progress check (branch `claude/d3-demo-82f346`)

**Result.** `demo/` (5 Lean files, `run_all.sh`, a Spanish `README.md` with a 5-minute run-of-show) works on this machine.
Part 2 (stale docstrings) done as comments only. CI result: see the last section.
Machine: MacBook Apple M4, 24 GB, macOS (Darwin 25.6.0); `.lake` cloned from the main checkout with `cp -c -R` (APFS clone), no cold build
for the demos; Lean 4.35.0. Another session (B7, read-only) was running in parallel, so absolute times may be slightly pessimistic.

## 1. What was run and MEASURED

`lake env lean demo/DemoN….lean` from the project root, every file, warm disk cache unless stated:

| file | exit | wall-clock (MEASURED) | notes |
|---|---|---|---|
| `Demo1_snf_cert.lean` | 1 (by design: 2 rejections + 1 `unknown identifier`) | 4.0–4.6 s (first run after cloning `.lake`: **39.7 s**, cold disk cache) | good S₃ block accepted, `#print axioms` = the 3 standard axioms |
| `Demo2_target.lean` | 1 (2 rejections) | 4.2–4.9 s | `target` positive/negative, `strict` diag(2,3) rejected / diag(2,4) accepted |
| `Demo3_bc_cert.lean` | 1 (1 rejection + 1 `unknown identifier`) | 4.7–5.5 s | `#bc_cert` S₃ accepted; `bad_A.cert` rejected |
| `Demo4_bridge.lean` | 0 | 4.0–4.1 s | statement + axioms of `bridge_general`, `BCModel_enum_independent`, `BC2_S3_abstract_general`, `colEquiv_phi` |
| `Demo5_A5.lean` | 0 | 4.0–4.2 s | `BC2_A5` statement + axioms, no recomputation |

`bash demo/run_all.sh` (timeit.py wrapper, one line per file): two consecutive runs, ≈ 22 s each, `rc=0` (all as expected). All outputs are pasted in
`demo/README.md` exactly as obtained.

## 2. Failures / things that went differently from the plan

* **No file failed to run or needed an import fix**; every module needed is importable from outside `SNFCert/`
  (`SNFCert.Cert.Cmd`, `SNFCert.Data.Sparse.S3`, `SNFCert.Lib.BCAuto`, `SNFCert.Roadmap.BridgeGeneral`, `SNFCert.BC.BC2A5`).
* Demos 1–3 exit with code 1 *on purpose* (the rejections are the point). This is visible and potentially confusing in a live setting; the README says so.
* The failed commands leave no declaration, so the last line of Demos 1 and 3 (`#check S3_bad`) prints an `Unknown identifier` error: intended
  («no trace»), but it is a third red line on screen.
* The first run after the `.lake` clone took ~40 s, not 4 s (cold disk cache). Warm it before the talk.
* `run_all.sh` checks only the exit status (`exit 1` / `ok`) against what is expected. A demo that failed *differently* (e.g. 5 errors instead of 3) would still
  show `AS EXPECTED`. For the actual messages use the pasted outputs or run the file directly. I did not add a gate that compares full output.
* `scripts/timeit.py` truncates output to 8 lines; `run_all.sh` therefore prints only the status line (`DEMO_VERBOSE=1` shows those 8 lines).
* The demo is **not** a CI gate (it would raise the count of 11 gates, cited in several docs). It is only in the forbidden-token scan scope. Suggestion:
  run `bash demo/run_all.sh` by hand on the day.

## 3. What each demo shows — and does NOT show

1. **`#snf_cert`**: the kernel checks a text certificate; corrupted certificate rejected both by the untrusted pre-check and by the kernel.
   Does NOT show: that the matrix `A` is the relation matrix of `BC_n(G)` (no `target`); the command only validates the selected block (the output says so).
2. **`target`/`strict`**: statement about *the user's* matrix; certificate of another matrix rejected; Smith chain checked. Does NOT show:
   that the user's matrix is the right one (that is Demo 3/4).
3. **`#bc_cert`**: group file → the kernel recomputes the relation matrix of the *model* `BCModel` → theorem about the model. Does NOT show: that the
   model is the paper's `BC_n(G)` (Demo 4), nor the correctness of the `GROUP 1` file as the intended group (it is checked to be *a* group table; `S3.group` being S₃ is a fact about the file).
4. **`bridge_general`**: statement and axioms only (no proof is replayed). Shows: abstract `BC_n(G)` (R7's `FreeSym ⧸ relBC true`) `≃+` model for every enumerated finite group.
   Does NOT show: that `relBC`/`Thm52.Sym` match the paper's definition (this is the human review of the `REVIEW:` statements, `review_packet.md`), nor that the isomorphism
   is anything but an abstract group isomorphism; `BCModel_enum_independent` says nothing about the matrices.
5. **A₅**: statement and axioms of `BC2_A5`. Does NOT show: the 2939×209 computation (not recomputed); `BC2_A5` is about the *model* `BCModel 2 a5E`; combining
   it with `bridge_general` for A₅ (`abstract_of_model`) is possible but was not done in the demo file.

## 4. Part 2 — stale docstrings (comments only)

* `SNFCert/BC/SymbolFacts.lean` (module docstring): "Not proved here" now says "Not proved **in this file**" and points to B4 `SubgroupBridge.lean` (`subgroups_complete`),
  B3 `CharBridge.lean` (`toCircle_surjective`, `chars_bridge`), B6c `BridgeGeneral.lean` (`bridge_general`).
* `SNFCert/BC/Group.lean` (`GroupEnum` docstring): independence of the order "is not proved in this file; it is proved, as an abstract isomorphism, by
  `BCModel_enum_independent`" (caveat: nothing about the matrices).
* `docs/guide/lean/trust_map.md` §T-D items 1 and 4 corrected (item 1 struck through with the pointers, noting that the three `BC2_*` theorems themselves don't use completeness; item 4 now points to `BCModel_enum_independent`).
  Other places that may repeat the stale claim were not searched exhaustively (`grep` only in the two Lean files and `trust_map.md`).
* No code or statement changed. `scripts/ci.sh`: only the forbidden-token scan gained `demo` as a directory. `docs/design/project_map.md`: one row for `demo/`.

## 5. CI
`bash scripts/ci.sh` run ONCE at the end, on this branch (after the docstring edits, which force a full rebuild): **all 11 gates PASS**
(lake build 979 s on this loaded machine, forbidden tokens, axioms gate, python suites, layer check, data-file deps, bc_auto producer/cache, target-axiom,
downstream, downstream negative, lake data-file rebuild test). The demo files were run BEFORE the rebuild (against the clone of master's build) and not re-run
after it; the edits since are comments only.
