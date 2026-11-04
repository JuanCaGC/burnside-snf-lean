# Task C9 — shrink what is trusted in the Lean model of `BC_n(G)`

Read first: `CLAUDE.md`, `docs/spec/bc_definition.md`, `docs/reports/C2_bc_model.md` (deviations 1–6), `docs/reports/C7_bc_step_e.md`
("What is still NOT proved"), `docs/reports/C8_bc_audit.md` (§0, §8), `SNFCert/Presentation.lean`, `SNFCert/BC/{Group,Char,Model}.lean`,
`SNFCert/BC/BC2S3.lean`. Everything is merged in `master`; start from it.

## Why
`BCModel n E` is defined by *executable* code (`relationRows`: loops, `flatMap`, normalisation, de-duplication). The student must defend
that this code is the paper's definition. Every property proved about it, and every step that turns code into mathematics,
reduces what has to be read by hand. Statements are the student's; you prove things *about* the existing definitions and add
more readable **declarative** statements next to them. **Do not change the meaning of any existing `REVIEW:` definition.**

## Targets, in priority order (stop when the time-box ends; a clean partial result is fine)
**T1 — cleaning preserves the relations (easy, do first).** `relationRows` applies `dropTrivialRows`
(`SparseRow.normalize`: merge repeated columns, drop zero coefficients; drop empty rows; drop repeated rows). Prove
`rowSpan (relMatrix …(dropTrivialRows rows)) = rowSpan (relMatrix … rows)` (as submodules of `Fin n → ℤ`, for any `rows`, using
`SparseRow.coeff_normalize` and the fact that dropping an empty or repeated row does not change the span), and the corollary
`BCModel n E ≃+ PresentedGroup … (raw rows)`: the group defined with the raw, unnormalised relations, where `raw = syms.flatMap (relC ++ relV ++ relB2)`.

**T2 — a declarative description of the relations (the valuable one).** In a new file `SNFCert/BC/Declarative.lean` define, for a
`GTab` `T`, `n`, the symbol list `syms`:
* the free abelian group on symbols `Fin syms.length → ℤ` (or `syms.length`-indexed `Finsupp`) and, as a **`Set` / predicate with
  quantifiers**, the relations exactly as in the spec §1: (C) "for every `g` of the group", (V) "for all positions `i ≠ j` with `b_i + b_j = 0`",
  (B2) "for all positions `i < j`: if `b_i = b_j` …; else … `+ Θ₂` iff no `b_k ∈ ⟨δ⟩`" — written so that a reader sees the paper's formula,
  referring to small helper functions (`conj`, `restrict`, `sub`, `kernel`) defined *once* and documented;
* prove that the span of the declarative set equals the row span of `relationRows` (⊆ and ⊇; that is, the loops/`flatMap` produce
  exactly the quantified relations, no more and no fewer). Use the theorems of T1 to get rid of the normalisation.
Corollary: `BCModel n E ≃+ (free group on symbols) ⧸ span (declarative relations)`. Mark the declarative definitions with `REVIEW:` docstrings that quote spec §1.

**T3 — (B2) side condition (cheap kernel check).** C2 proved in the kernel that "some `b_k ∈ ⟨δ⟩`" ⇔ "`β|_{ker δ}` has a zero entry" for S₃ only.
Prove it **in general** for the model's characters if you can (it is the standard fact: for characters of a finite abelian group,
`b|_{ker δ} = 0 ⇔ b ∈ ⟨δ⟩`; over value tables mod `D` this is elementary but needs care), otherwise extend the kernel check to the
other groups for which staged data exist.

**T4 — (optional, only if T1–T2 are finished) independence of the `GroupEnum` order.** For two enumerations `E, E'` of the same group,
`Nonempty (BCModel n E ≃+ BCModel n E')`. If it is out of reach in the time-box, write down precisely what the obstacle is (which bijection of symbols,
where the proof breaks) in the report — that is a useful result too.

## Rules
`lake build` green; no `sorry`, no `native_decide`; standard axioms (add new theorems to `SNFCert/Axioms.lean` and the root imports);
never run two Lean builds at once on the cloud machine (OOM); the heavy modules `SNFCert.Instances`, `SNFCert.InstancesC2S3`,
`SNFCert.BC.Stage.S4` must be built one at a time (see the C7 report) — avoid depending on them: import only `SNFCert.Presentation`
and `SNFCert.BC.{Group,Char,Model}` from your new files. Commit and push after each target; log in `docs/reports/C9_bc_foundations.md`
(what is proved, exact statements, what is not, how long each took).

## Stop
≈ 5 h wall-clock.
