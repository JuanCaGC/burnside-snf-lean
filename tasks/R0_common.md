# Common rules for the research tasks R1–R5 (read after `CLAUDE.md`)

* **Honesty first.** Every number comes from a command you ran (quote it). Label every statement as MEASURED, PROVED (Lean build green, or a proof
  you wrote out in full), COMPUTED (a program says so), CONJECTURE, or READ (taken from a source — say which). A clean negative result is a
  valid result. Never present a conjecture as a theorem.
* **Do not modify the student's Julia repository.** `~/Groups` / `JuanCaGC/combinatorial-burnside-groups` is read-only for you: clone it into
  `vendor/groups` (gitignored) at commit `055d1b5` if you need it, never push there. Proposed changes to it go in this repo as `.diff` files
  under `docs/patches/julia/`.
* **The paper.** arXiv:2112.12801 (Tschinkel–Yang–Zhang, *Combinatorial Burnside groups*). Try `curl -sSL https://arxiv.org/abs/2112.12801` and the
  PDF; the cloud network policy may block arXiv (a previous session got `403`). If it is blocked, do NOT look for a workaround: say so, and use the
  student's notes in `docs/paper_notes/` (paraphrases of the paper with provenance labels; they may contain errors) plus the public Julia
  repo's `bc/REPORT.md`, `bc/validation_output.txt`. Say in your report which source you used for each claim.
* **The Lean project.** Do not change statements of existing theorems or the meaning of `REVIEW:` definitions. Never run two Lean builds at
  once (the cloud machine has 15 GB and the heavy modules need ≈ 4–8 GB private memory (R1/C10 measured; peak RSS reports 8–12 GB because of shared Mathlib pages): `SNFCert.Instances`, `SNFCert.InstancesC2S3`, `SNFCert.BC.Stage.S4`).
  New Lean files must keep `lake build` green with no `sorry` / `native_decide` and standard axioms; scratch work that cannot meet that goes
  under `experiments/<task>/` (not imported by the root).
* **Other sessions** run in parallel on other branches (C6 write-up, C9 BC foundations, R1–R5). Stay inside your own files; the only shared
  file you may touch is the root `SNFCert.lean` (one import line) and `.gitignore`.
* **Output.** Your report goes in `docs/reports/<TASK>.md`, written for a student who must understand and defend it: start with a 10-line
  summary, then evidence, then "what I did not do / could not verify". Commit small, push often on your own branch, open a PR against `master`
  at the end. Stop at the time-box even if unfinished; push a partial report rather than nothing.
