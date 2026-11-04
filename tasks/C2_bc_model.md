# Task C2 — `BC_n(G)` defined inside Lean, and the group computed from the definition

Read first: `CLAUDE.md`, **`docs/spec/bc_definition.md` (the specification; follow it)**, `SNFCert/Checker.lean`,
`SNFCert/Instances.lean`. The Julia reference is `bc_direct` in
<https://github.com/JuanCaGC/combinatorial-burnside-groups/blob/055d1b5/bc/BurnsideC.jl> (read it; clone if needed).

## Why
Today Lean proves "the group presented by the matrix `A` is …", but `A` comes from Julia: nothing in Lean says
`A` is the relation matrix of `BC_n(G)`. The professor's feedback: put the connection between the group and the
matrices into Lean — given a group `G`, *Lean* builds the presentation from the definition; any external tool
only supplies an untrusted SNF certificate, which the kernel checks. The **statements are the student's**:
your job is to implement the spec faithfully, make every definition easy to review, and test it against the
independent Julia implementation.

## Deliverables (in this order; commit and push after each step)
**Step A — presentation infrastructure** (`SNFCert/Presentation.lean`, small, generic)
* A presented abelian group: generators indexed by a finite type / `Fin ngens`, relations as sparse integer rows;
  `PresentedGroup := (Fin ngens → ℤ) ⧸ rowSpan (matrix of the relations)` and the lemma that it is
  `Coker` of that matrix, so `Certificate.sound` (or the sparse checker of task C1 if its branch is available)
  applies unchanged.

**Step B — the model** (`SNFCert/BC/…`): subgroups, abelian subgroups, centralisers, `Y` between `H` and
`Z_G(H)`, characters as `ZMod D`-valued functions, symbols (multisets of ≤ n nonzero generating characters),
the relations (C) for all `g`, (V), (B2) with the `Θ₂` term. Docstrings starting with `REVIEW:` that map each
definition to the formula in the spec. Everything computable and evaluable by the kernel for `|G| ≤ 24`.

**Step C — differential tests against Julia**
* A Lean `#eval` (or `lake exe`) printing the symbols in the oracle format of the spec; `scripts/compare_symbols.py`
  checks set-equality with `certs/oracle/direct_symbols_*.txt` for S₃ (n = 2, 3), C₃ (n = 2), then S₄, C₂×S₃ (n = 2).
  Also assert the symbol counts of the table in the spec.
* Any mismatch is a finding: decide (and write down) whether Lean or Julia mis-implements the paper's text.

**Step D — end to end for S₃** (`n = 2`): Lean exports the relation matrix (`#eval` → file), an *untrusted* Python
producer writes an SNF certificate (write `scripts/snf_py.py`: sparse integer elimination tracking `U, Uinv, V, Vinv`
and producing the text format of `certs/`; sanity-check it by reproducing the `D` of `certs/*.txt`; or
`pip install cypari` and use PARI's `matsnf(M,1)`), the exporter makes a Lean data module, the kernel checks it,
and you prove
`theorem BC2_S3 : Nonempty (BCModel 2 (Equiv.Perm (Fin 3)) ≃+ ZMod 2)` (names up to you).

**Step E (only if A–D are done)** S₄ and C₂×S₃ (`n = 2`). The dense checker is too slow for S₄ (270×107
relations); look for the branch of task C1 (`git fetch --all; git branch -r | grep -i -E 'fast|sparse'`) and merge it
if it exists; otherwise report the blocker. Stretch: the declarative statement of the relations plus a proof that
the executable list is exactly it (Tier 3 of the spec).

## Acceptance criteria
* `lake build` green, no `sorry`/`native_decide`, standard axioms.
* Steps A–D complete for S₃ with the symbol set **equal** to the oracle (not just the count).
* `docs/reports/C2_bc_model.md`: design, every deviation from the spec, mismatches with Julia and how you
  resolved them, timings, and an explicit list "what the student must review" (each `REVIEW:` definition).

## Guidance
* If Mathlib's `Equiv.Perm` is too slow in the kernel, represent permutations as image lists and prove, once, the
  isomorphism with `Equiv.Perm (Fin k)`; the *theorem* should still be about the Mathlib group.
* Subgroup enumeration: closure of cyclic subgroups under joins (iterate to a fixpoint) is complete.
* Characters of `H`: enumerate via images of generators and extend, then *verify* hom-ness; check `#characters = |H|`.
* Keep relation generation `O(#symbols · |G|)`; no cleverness that is not obviously equal to the spec.
* Do not "fix" the definition to make numbers come out right; if the numbers disagree, report.

## Stop conditions
≈ 6 h wall-clock or when Step D is complete and documented, whichever first (continue to Step E only if time is
left). If blocked > 1 h on one issue, write it up in the report and move on.
