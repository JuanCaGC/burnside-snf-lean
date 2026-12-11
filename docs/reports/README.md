# docs/reports — informes de tareas (históricos)

> **Aviso.** Cada informe describe el estado del repositorio **el día en que se escribió** y no se reescribe.
> Varios dicen «no probado» de cosas que después se probaron (completitud de subgrupos y caracteres, puente
> general, `BC2_A5`, enlaces de A₅/D₅/D₇), o citan conteos antiguos (gates del CI, tamaño de matrices).
> **El estado vigente está en [`docs/STATUS.md`](../STATUS.md).** Si un informe y STATUS no coinciden, vale STATUS.
> Todos los informes fueron escritos por sesiones de IA (Claude o GPT/Codex), salvo que digan otra cosa.

Prefijos: `C*` tareas de nube (verificador, modelo, auditorías), `R*` investigación y rendimiento, `L*`/`F*`/`A*`
biblioteca y comandos, `B*` puente modelo ↔ definición abstracta, `D*` documentación, `GPT_*`/`referee_*`/`review_*`
auditorías cruzadas, `research_*` teoría (pruebas en papel, **no** verificadas en Lean).

Informes de diciembre 2026 (cierre del proyecto): [`repair_certificate_audit.md`](repair_certificate_audit.md) (reparación de la auditoría independiente de certificados),
[`writeup_integration_2026_12_02.md`](writeup_integration_2026_12_02.md) y [`writeup_rewrite_2026_12_07.md`](writeup_rewrite_2026_12_07.md) (integración y reescritura del informe; la segunda termina con la sección de cierre del 11 dic).

Informes de esta rama (nov. 2026): [`review_fixes_2026_11.md`](review_fixes_2026_11.md),
[`docs_unification_2026_11.md`](docs_unification_2026_11.md), carpeta `review_2026_11/`.

## Lista (generada con `ls`, 12 nov 2026)

- [`A2_cache_validate.md`](A2_cache_validate.md) — A2 — `#bc_auto`: validate before publishing to the cache; producer time-out
- [`A3_lake_deps.md`](A3_lake_deps.md) — Task A3 — Lake tracks the data files read by `#snf_cert` / `#bc_cert` / `#bc_auto`
- [`A4_downstream.md`](A4_downstream.md) — A4 — SNFCert como paquete externo (`experiments/downstream/`)
- [`A5_format_edge.md`](A5_format_edge.md) — A5 — format edge cases and the «what does each command guarantee» table
- [`A6_audit2_fixes.md`](A6_audit2_fixes.md) — A6 — fixes for the Codex audit, round 2 (`docs/reports/GPT_audit_round2.md`)
- [`B1_pontryagin.md`](B1_pontryagin.md) — B1 — Pontryagin duality for `Sym.gen` (branch `claude/b1-pontryagin-70b173`)
- [`B2_s3_bridge.md`](B2_s3_bridge.md) — B2 — the S₃ bridge: abstract `BC₂(S₃)` ≃ `BCModel 2 s3E` (branch `claude/b2-s3-bridge-8bee44`)
- [`B3_char_bridge.md`](B3_char_bridge.md) — B3 — Character bridge: `T.chars` (ℤ/D-valued lists) ↔ homomorphisms `H → Circle` (branch `claude/b3-ch
- [`B4_subgroups.md`](B4_subgroups.md) — B4 — Completeness of the subgroup enumeration `T.subgroups` (branch `claude/b4-subgroups-e84302`)
- [`B6a_symbols.md`](B6a_symbols.md) — B6a — the symbols of the model are the symbols of the paper, for an arbitrary enumerated group (branch `clau
- [`B6b1_relations.md`](B6b1_relations.md) — B6b-1 — relations (V) and (B2) *without* `Θ₂`, and (4.1): model rows ↔ abstract generators, for every `
- [`B6b2_conj_theta.md`](B6b2_conj_theta.md) — B6b-2 — relation (C) and the `Θ₂` term of (B2): model rows = R7's generators (branch `claude/b6b2-c-theta
- [`B6c_assembly.md`](B6c_assembly.md) — B6c — assembly of the general bridge `BC_n(G)` (paper, R7) `≃` `BCModel n E` (branch `claude/b6c-assembly-
- [`B7_cross.md`](B7_cross.md) — B7-cross — cross corollaries «Julia's Theorem-5.2 matrix ≃ direct-definition model» for A₅, D₅, D₇
- [`B7_feasibility.md`](B7_feasibility.md) — B7 — estudio de viabilidad: matrices de Julia (Teorema 5.2) ⇒ teoremas sobre `BC_n(G)` para grupos grandes
- [`C10_audit_merged.md`](C10_audit_merged.md) — C10 — independent audit of the code merged on 2026-11-04/05 (R1, R4, R6, C9)
- [`C1_fast_checker.md`](C1_fast_checker.md) — C1 — sparse, fast certificate checker: report
- [`C2_bc_model.md`](C2_bc_model.md) — Report C2 — `BC_n(G)` defined inside Lean
- [`C3_hex_probe.md`](C3_hex_probe.md) — C3 — probing the `hex` Smith-normal-form libraries against our certificates
- [`C5_audit.md`](C5_audit.md) — C5 — independent audit of the Lean development (red team)
- [`C6_writeup_draft.md`](C6_writeup_draft.md) — Report C6 — first draft of the write-up (`paper/writeup.tex`)
- [`C7_bc_step_e.md`](C7_bc_step_e.md) — Report C7 — `BC₂(C₂×S₃)` and `BC₂(S₄)` proved in Lean from the definition
- [`C8_bc_audit.md`](C8_bc_audit.md) — C8 — independent audit of the Lean definition of `BC_n(G)` (red team, third implementation)
- [`C9_bc_foundations.md`](C9_bc_foundations.md) — Report C9 — foundations of the BC model (what is now a theorem instead of code to read)
- [`D1_packet.md`](D1_packet.md) — D1 — paquete de revisión de los enunciados `REVIEW:` (nota de método y límites)
- [`D2_writeup_update.md`](D2_writeup_update.md) — D2 — update of the write-up, the progress-check guide and the defence questions (branch `claude/d2-writeup-5
- [`D3_demo.md`](D3_demo.md) — D3 — demo kit for the progress check (branch `claude/d3-demo-82f346`)
- [`Dp_certs.md`](Dp_certs.md) — Task Dp-certs — kernel-checked evidence for the `BC₂(D_p)` formula, p = 5 … 31
- [`F1_packaging.md`](F1_packaging.md) — F1 — packaging the repository as a Lean library
- [`F4_bc_cert_auto.md`](F4_bc_cert_auto.md) — F4 — `#bc_cert` and `#bc_auto` (glue of L1, L3/L4, L2/L5)
- [`GPT_audit_library.md`](GPT_audit_library.md) — Auditoría independiente de la biblioteca SNFCert
- [`GPT_audit_round2.md`](GPT_audit_round2.md) — Auditoría Codex, ronda 2 (alcance: B1–B4, L6, A2, A5)
- [`L1_snf_cert_cmd.md`](L1_snf_cert_cmd.md) — L1 — `#snf_cert "cert.txt" as myThm` (spike S1 + phase F2 of `docs/design/library.md`)
- [`L2L5_julia_oracle.md`](L2L5_julia_oracle.md) — L2/L5 — integración Julia ↔ Lean
- [`L3L4_generic_bc.md`](L3L4_generic_bc.md) — Report L3/L4 — spikes S3 (group input by Cayley table) and S4 (generic `bc_of_check`)
- [`L6_target_matrix.md`](L6_target_matrix.md) — L6 — `#snf_cert … target <term>` and `strict` (branch `claude/l6-target-matrix-dcad9e`)
- [`R1_lean_perf.md`](R1_lean_perf.md) — R1 — Lean side: where do build time and memory go, and what can safely be made faster?
- [`R2_julia_review.md`](R2_julia_review.md) — R2 — Review of the Julia/OSCAR implementation (`combinatorial-burnside-groups` @ `055d1b5`)
- [`R3_explore.md`](R3_explore.md) — R3 — Computational exploration of BC_n(G) beyond the paper's tables
- [`R3_explore_tables.md`](R3_explore_tables.md) — R3 — generated tables (output of `python3 scripts/bc_explore.py`, all sections)
- [`R4_formal_roadmap.md`](R4_formal_roadmap.md) — R4 — Reading the paper critically, and a formalisation roadmap for Theorem 5.2
- [`R5_open_problems.md`](R5_open_problems.md) — R5 — Formulas, bounds and open problems suggested by the paper
- [`R6_modular_certificates.md`](R6_modular_certificates.md) — R6 — Certificates for the modular structure of `B_n(𝔽_p^r)` as a `GL_r(𝔽_p)`-module
- [`R7_thm52_lean.md`](R7_thm52_lean.md) — R7 — Theorem 5.2 in Lean: symbols, Ψ/Φ, relation compatibility (L3–L9 of the R4 roadmap)
- [`R8_modular_next.md`](R8_modular_next.md) — R8 — Modular structure of `B_n(𝔽_p^r)`: Norton wired in Lean, composition factors up to isomorphism, new 
- [`R9_a5_fast.md`](R9_a5_fast.md) — R9 — `BC_2(A₅)` from the definition in Lean: faster kernel computation, proved equal to the reference defi
- [`docs_b6.md`](docs_b6.md) — Docs-B6 — documentation brought up to `master` 103a96d (general bridge, A6, audits)
- [`docs_unification_2026_11.md`](docs_unification_2026_11.md) — docs_unification_2026_11 — plan para unificar y corregir los textos
- [`referee_codex_claude_report.md`](referee_codex_claude_report.md) — Arbitraje de Codex (GPT) del informe teórico de Claude: informe tal como se recibió
- [`referee_gpt_report.md`](referee_gpt_report.md) — Arbitraje adversarial del informe teórico de GPT/Codex (`research_theory_gpt.md`)
- [`research_theory_brief.md`](research_theory_brief.md) — Encargo de investigación TEÓRICA (sin implementar): ¿qué problema se puede responder, qué resultado ampli
- [`research_theory_claude.md`](research_theory_claude.md) — Investigación teórica (Claude): ¿qué se puede demostrar sobre los grupos de Burnside combinatorios?
- [`research_theory_gpt.md`](research_theory_gpt.md) — Investigación teórica (GPT/Codex): informe tal como se recibió
- [`review_fixes_2026_11.md`](review_fixes_2026_11.md) — review_fixes_2026_11 — Tanda 1 de arreglos tras la revisión de noviembre
