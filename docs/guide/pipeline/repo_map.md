# Mapa del repositorio

> **Estado vigente (12 nov 2026):** la hoja canónica es [`docs/STATUS.md`](../../STATUS.md). Este archivo se escribió antes (5–6 nov) y conserva filas históricas; si dice otra cosa, vale STATUS.

> **Actualización Docs-B6 (5–6 nov 2026, `master` `103a96d`).** Este mapa se escribió el 4 nov y **describe el repositorio de entonces** (C1–R6). Para el estado actual (qué está probado, qué no, un renglón por módulo Lean, carpetas que no son Lean, gates de CI) lee `docs/design/project_map.md`. Lo que sigue se corrigió donde se sabía obsoleto; la tabla de la §2 solo llega hasta R6 y la §2b añade las tareas posteriores. Los recuentos de abajo son de entonces: el 5 nov `project_map.md` mide 869 archivos versionados (yo conté 870 con `git ls-files` en `103a96d`), 252 `.lean` y 319 commits.

Árbol anotado de las carpetas de primer nivel y de las subcarpetas que importan, y la tabla de cada tarea
(C1–C9, R1–R6) con su brief, su informe, su PR y los ficheros que añadió.

Recuento de ficheros versionados (`git ls-files`, 2026-11-04; **obsoleto**, ver arriba): 489 en total; `SNFCert/` 86, `docs/` 109, `experiments/`
142, `scripts/` 80 (incluye 2 `.pyc`), `certs/` 17, `data/` 28, `tasks/` 15, `paper/` 2.

---

## 1. Árbol anotado

```text
burnside-snf-lean/
├── CLAUDE.md          Instrucciones para agentes (reglas duras, trampas ya aprendidas). AGENTS.md es una copia idéntica
│                      salvo el título. Leer primero.
├── AGENTS.md          Reglas para otro agente. Nació como copia de CLAUDE.md; ya **no es idéntica** (p. ej. difieren las cifras de `lake build`): al
│                      editar una, revisa la otra.
├── TRUST.md           Qué hay que creer para confiar en un teorema y qué garantiza cada comando (tabla §3d). **Leer antes de usar un resultado.**
├── LICENSE            MIT.
├── README.md          Resumen de una pantalla: qué prueba el proyecto y qué NO prueba.
├── NOTES.md           Diario del proyecto: decisiones de la Fase 1, el trust base y una sección por tarea (C1…R6).
├── lakefile.toml      Configuración de Lake: proyecto `SNFCert`, dependencia Mathlib `v4.35.0`.
├── lake-manifest.json Versiones fijadas de Mathlib y dependencias (no editar a mano).
├── lean-toolchain     `leanprover/lean4:v4.35.0`.
├── SNFCert.lean       Raíz de `lake build`: lista de `import` de todos los módulos que cuentan. Cada rama añadió
│                      una línea. Los módulos que no aparecen aquí (Toy, Spike, Modular/Data/P2R3N3L2) no se compilan.
├── .gitignore         Ignora `.lake/`, `vendor/`, `__pycache__/`, `.aux/.pdf` de LaTeX, `data/.cache/`.
├── .DS_Store          (versionado por error; ver reproduce.md §8)
│
├── SNFCert/           CÓDIGO LEAN (fuera del alcance de estas guías; ver las guías de Lean)
│   ├── Core.lean, Torsion.lean, Checker.lean    Teoremas 1 y 2, checker denso, soundness.
│   ├── Presentation.lean, PresentedLattice.lean Retículo presentado (C2/C9).
│   ├── Instances*.lean, SparseInstances.lean    Aplicación a S₃, S₄, C₂×S₃, A₅, D₅, D₇, S₅, S₆.
│   ├── Axioms.lean, NegativeTests.lean          Auditoría `#print axioms`; certificados corruptos rechazados (C5).
│   ├── Data/          GENERADO. `Snf.lean`, `C2S3.lean`, `BCModelS3.lean` (denso) y `Sparse/` (10 ficheros). Ver data_and_certs.md.
│   ├── Sparse/        Checker disperso (C1): `Defs`, `Soundness`, `Bridge` (R1).
│   ├── BC/            Modelo de `BC_n(G)` dentro de Lean (C2, C7, C8, C9, R9). Definición (`Model`, `Group`, `Groups`, `Char`), `Dump`, los teoremas
│   │                  `BC2S3`, `BC2S4`, `BC2C2S3`, `BC2A5`, etapas generadas (`Stage/`, `StageF/`), generadores (`StageGen*.lean`), `Fast.lean` (R9),
│   │                  `AuditC8*`. (El recuento «28 ficheros» del 4 nov ya no vale: hay muchos más por `StageF/`; ver `project_map.md` §4.)
│   ├── Cert/, Lib/    Comandos de usuario: `#snf_cert` (`Cert/Cmd`, L1/L6), `#bc_cert`, `#bc_auto`, `bc_of_check` (`Lib/*`, L3/L4/F4) y sus pruebas.
│   ├── Modular/       R6: `Action`, `Perm`, `Chain`, `Norton`, `Reduction`, `Audit`, `All` (agregador), `Data/` (generado).
│   ├── Roadmap/       R4: `Mobius`, `PresentedIso`, `PsiS3`, `PsiS3Data` (generado), `Thm52Cross`. R7: `Thm52Sym/Rel/Conj/Decomp`, `LemmaB`. Pista B: `Pontryagin` (B1),
│   │                  `BridgeS3` (B2), `CharBridge` (B3), `SubgroupBridge` (B4), `SymBridge*` (B6a), `RelBridge*` (B6b/B6c), **`BridgeGeneral`** (B6c: `bridge_general`).
│   └── Spike/, Toy.lean   Material de la Fase 0 (no se compila desde la raíz).
│   (la raíz `SNFCert.lean` agrega todo; `lakefile.toml` define varias bibliotecas por capas, ver `project_map.md` §3)
│
├── certs/             Certificados de Julia y del modelo Lean (texto plano). Ver data_and_certs.md §1–2.
│   ├── snf_certificates.txt        Fuente de `Data/Snf.lean` (S₃, S₄).
│   ├── a5/d5/d7/s5/s6_n2.txt       Certificados de Julia (con Uinv/Vinv).
│   ├── c2s3_certificate.txt        C₂×S₃; `c2s3_run.log` es su log.
│   ├── bc_model_*_n2.txt           Matrices del modelo BC de Lean (vía `snf_py.py`).
│   ├── oracle/                     Símbolos de la definición directa (Julia) para comparar con Lean.
│   └── gen_more.log                Log de `gen_more_certs.sh`.
│
├── tests/, ci/, docbuild/   `tests/golden` (grupos y certificados para `#bc_cert`/`#bc_auto`, productores falsos), plantilla de CI, `lakefile` de documentación (no probado).
│
├── data/              Tablas de R3 y certificados de R6 (Python). No los importa Lean.
│   ├── bc_table.csv, group_invariants.csv   256 grupos, `BC_n(G)` para n calculado por `bc52.py`.
│   └── modcert/                    26 ficheros: 20 certificados (`certA_`, `certB_`, `certSt_`) + salidas y logs.
│
├── scripts/           Herramientas Python, shell y Julia (38 ficheros de primer nivel + `modcert/` + `r2/`).
│   │                  Tabla completa en scripts.md.
│   ├── export_snf.py, export_snf_sparse.py, snf_py.py     Certificados → Lean.
│   ├── gen_cert.jl, gen_c2s3_cert.jl, gen_more_certs.sh, export_direct_symbols.jl, direct_stats.jl, theta_check.jl   Julia.
│   ├── bc52.py, bc_groups.py, bc_table.py, bc_pass2.py, bc_explore.py, test_bc52.py    R3: Teorema 5.2 en Python.
│   ├── audit_bc_py.py, audit_compare_lean.py, compare_symbols.py, run_c8_audit.sh      C8: auditoría.
│   ├── r4_*.py                     R4: comprobaciones del Teorema 5.2 y de Ψ.
│   ├── regen_bc_data.sh, regen_bc_sparse.sh, regen_stage.sh, gen_group_enums.py, check_cokernels.sh, run_symbol_tests.sh
│   ├── audit_reparse.py, check_tex_names.py, count_symbols.py, bench_sparse.py, memtime.py, memprof.py, profile_build.py, timeit.py, cloud_bootstrap.sh
│   ├── modcert/                    R6: `bn.py` (enunciado), `cert_a/b/st.py`, `produce.py`, `export_lean.py`, `check_all.py`, `tests/`.
│   └── r2/                         R2: harness Julia sin Oscar y volcados GAP (requiere GAP, no ejecutable tal cual).
│
├── docs/              Documentación. Hay tres públicos y uno de trabajo:
│   ├── PLAN.md, related_work.md, cloud_env.md    Plan del curso (español), trabajo relacionado, entorno de la nube.
│   ├── spec/bc_definition.md       Especificación de la definición de `BC_n(G)` (el estudiante debe revisarla); `spec/formats.md` formatos de archivo.
│   ├── design/                     `project_map.md` (estado actual), `next_steps.md`, `library.md`, `decisions.md`.
│   ├── paper_notes/                Notas del estudiante sobre el paper (español), con `bc_note.tex`.
│   ├── reports/                    Un informe por tarea (`C*`, `R*`, `L*`, `F*`, `A*`, `B*`, `D2`, y `GPT_audit_*` = auditorías de otra IA) y sus datos: `R1_data/`, `R2_evidence/`.
│   ├── patches/julia/              Seis parches propuestos a la librería Julia (no aplicados) + README (R2).
│   └── guide/                      ESTAS GUÍAS (pipeline, lean, research). Solo añaden, no cambian nada del código.
│
├── experiments/       Exploraciones aisladas, no importadas por el root.
│   ├── R5/                         ~70 ficheros: scripts Python y salidas de R5 (ver scripts.md §7.1).
│   ├── hexprobe/                   Proyecto Lean aislado de C3 (sonda de `hex`): su propio lakefile.
│   ├── R1/, R4/                    Benchmarks Lean (R1) y esqueleto de R4.
│
├── paper/             LaTeX del borrador (C6, D2, Docs-B6): `writeup.tex` y `Makefile` (`make -C paper`). Compila con `tectonic paper/writeup.tex` (8 páginas, 12 nov); `scripts/check_tex_names.py` y
│                      `scripts/check_tex_syntax.py` son comprobaciones que no necesitan TeX.
│
└── tasks/             Briefs de las tareas iniciales (C1…C9, R0…R6; 15 archivos). Las tareas posteriores (L, F, A, B, D) se lanzaron con briefs que no están aquí; su rastro son los informes de `docs/reports/`.
```

Tres carpetas merecen atención especial:

* **`SNFCert/Data/`, `SNFCert/Modular/Data/`, `SNFCert/BC/Stage/` (algunos), `data/modcert/`, `certs/`**: no se editan
  a mano. Si aparece un error ahí, se arregla el generador. Ver `reproduce.md` §4.
* **`experiments/`**: lo que hay ahí no tiene garantía de compilar ni de ser correcto; es material de trabajo.
* **`docs/guide/`**: documentación. No hay código.

---

## 2. Tabla de tareas

Brief = `tasks/…`. Informe = `docs/reports/…`. PR = número de la PR fusionada (en `git log --merges`). Rama = la
que da `NOTES.md` (cuando la da). Ficheros = los que añadió la PR (según `git diff --diff-filter=A` contra su primer padre);
no es la lista completa de lo que cambió.

| Tarea | Brief | Informe | PR (merge) | Rama (según NOTES.md) | Ficheros que añadió (resumen) |
|---|---|---|---|---|---|
| **C1** — checker disperso rápido | `tasks/C1_fast_checker.md` | `docs/reports/C1_fast_checker.md` | #3 (`8d55402`) | `claude/focused-edison-0hrzfk` | `SNFCert/Sparse/Defs.lean`, `Soundness.lean`, `SNFCert/SparseInstances.lean`; `SNFCert/Data/Sparse/{A5,C2xS3,D5,D7,S3,S4,S5,S6}.lean`; `scripts/export_snf_sparse.py`, `scripts/bench_sparse.py` (+ un `.pyc`) |
| **C2** — `BC_n(G)` definido en Lean | `tasks/C2_bc_model.md` | `docs/reports/C2_bc_model.md` | #2 (`005b3d9`) | `claude/zealous-davinci-aelvcs` | `SNFCert/BC/{BC2S3,Char,Dump,Export,Group,Groups,GroupsS4C2S3,Model,Tests}.lean`; `SNFCert/Presentation.lean`; `SNFCert/Data/BCModelS3.lean`; `certs/bc_model_s3_n2.txt`; `scripts/{check_cokernels.sh, compare_symbols.py, gen_group_enums.py, regen_bc_data.sh, run_symbol_tests.sh, snf_py.py}` |
| **C3** — sonda de las librerías `hex` | `tasks/C3_hex_probe.md` | `docs/reports/C3_hex_probe.md` | #4 (`929788a`) | `claude/determined-allen-ooyf7m` | `experiments/hexprobe/**` (proyecto aislado, 66 ficheros, incluidos logs) |
| **C4** | — | — | — | — | **No existe** como tarea en el repo: no hay brief ni PR. «C4» solo aparece como «C4/D5 tests» en el informe C2 (commit `4e27036`). NO VERIFICADO si hubo más |
| **C5** — auditoría independiente | `tasks/C5_audit.md` | `docs/reports/C5_audit.md` | #1 (`0aadc8d`) | `claude/fervent-lamport-g604j9` | `SNFCert/NegativeTests.lean`, `scripts/audit_reparse.py` |
| **C6** — borrador de la memoria (LaTeX) | `tasks/C6_writeup_draft.md` | `docs/reports/C6_writeup_draft.md` | #7 (`107db97`) | `claude/jolly-davinci-6qneqx` | `paper/writeup.tex`, `paper/Makefile`, `scripts/check_tex_names.py` |
| **C7** — `BC₂(C₂×S₃)` y `BC₂(S₄)` probados | `tasks/C7_bc_step_e.md` | `docs/reports/C7_bc_step_e.md` | #6 (`5dda6be`) | `claude/youthful-cerf-w46wwh` | `SNFCert/BC/{BC2C2S3,BC2S4,RowAgree,Stage,StageGen}.lean`; `SNFCert/BC/Stage/{C2xS3,S4}.lean`; `SNFCert/Data/Sparse/{BCModelS4,BCModelC2xS3}.lean`; `certs/bc_model_{c2xs3,s4}_n2.txt`; `scripts/{memtime.py, regen_bc_sparse.sh, regen_stage.sh}` |
| **C8** — auditoría independiente de la definición | `tasks/C8_bc_audit.md` | `docs/reports/C8_bc_audit.md` (+ `C8_audit_run.log`) | #5 (`c35bb67`) | `claude/hopeful-hawking-p0em4m` | `SNFCert/BC/{AuditC8,AuditC8Main}.lean`; `scripts/{audit_bc_py.py, audit_compare_lean.py, run_c8_audit.sh}`; `docs/reports/C8_audit_run.log` |
| **C9** — fundamentos del modelo | `tasks/C9_bc_foundations.md` | `docs/reports/C9_bc_foundations.md` | #8 (`23bc2ab`) | `claude/wizardly-cray-hfhrlr` | `SNFCert/BC/{Clean,Declarative,SideCondition,SymbolFacts}.lean`; `SNFCert/PresentedLattice.lean` |
| **R1** — rendimiento de Lean | `tasks/R1_lean_perf.md` | `docs/reports/R1_lean_perf.md` (+ `R1_data/`) | #14 (`61d99a5`) | `claude/dazzling-bell-jx2yh6` | `SNFCert/Sparse/Bridge.lean`, `SNFCert/SparseSmall.lean`; `SNFCert/BC/Stage/S4Parts/*.lean`; `docs/reports/R1_data/**` (48 logs **vacíos**); `experiments/R1/{DedupBench,MulBench}.lean`; `scripts/{count_symbols.py, memprof.py, profile_build.py}` |
| **R2** — revisión de la librería Julia | `tasks/R2_julia_review.md` | `docs/reports/R2_julia_review.md` (+ `R2_evidence/`) | #12 (`29311ec`) | `claude/blissful-carson-39f0xn` | `docs/patches/julia/` (6 `.diff` + README); `docs/reports/R2_evidence/**`; `scripts/r2/**` (19 ficheros) |
| **R3** — exploración más allá de las tablas | `tasks/R3_explore.md` | `docs/reports/R3_explore.md`, `R3_explore_tables.md` | #13 (`2245255`) | `claude/vibrant-knuth-mfgvrp` | `scripts/{bc52.py, bc_groups.py, bc_table.py, bc_pass2.py, bc_explore.py, test_bc52.py}`; `data/bc_table.csv`; `data/group_invariants.csv` |
| **R4** — lectura crítica del paper y roadmap | `tasks/R4_formal_roadmap.md` | `docs/reports/R4_formal_roadmap.md` | #9 (`9518009`) | `claude/gallant-hopper-1ao6lj` | `SNFCert/Roadmap/{Mobius,PresentedIso,PsiS3,PsiS3Data,Thm52Cross}.lean`; `experiments/R4/RoadmapSkeleton.lean`; `scripts/{r4_check_mobius.py, r4_extra_vanishing.py, r4_psi_check.py, r4_psi_s3.py}` |
| **R5** — matemáticas, cotas, problemas abiertos | `tasks/R5_open_problems.md` | `docs/reports/R5_open_problems.md` | #10 (`8321a1f`) | `claude/friendly-goodall-viinle` | `experiments/R5/**` (73 ficheros: 70 más 3 `.pyc` versionados por error); no toca Lean |
| **R6** — certificados para `B_n(F_p^r)` como `GL_r`-módulo | `tasks/R6_modular_certificates.md` | `docs/reports/R6_modular_certificates.md` | #11 (`8d2908d`) | `claude/zealous-faraday-yqci35` | `SNFCert/Modular/{Action,All,Audit,Chain,Norton,Perm,Reduction}.lean` y `Modular/Data/` (3); `data/modcert/**` (26); `scripts/modcert/**` (18 + `tests/` 3) |

Notas sobre la tabla:

* El brief común de R1–R5 es `tasks/R0_common.md` (y el de R6 también lo cita). `CLAUDE.md` tiene las reglas duras
  para todas las tareas.
* Las PRs y las ramas se derivan de `git log --merges` y de `NOTES.md`. Las ramas que NOTES.md no da están marcadas
  con «—» o sin dato; no las inventé.
* Algunos ficheros de una tarea los modificaron otras tareas después (por ejemplo `SNFCert.lean`, que recibió una
  línea de cada rama). Esta tabla solo dice lo que **añadió** cada PR.

---

## 2b. Tareas posteriores (añadido por Docs-B6, 6 nov 2026)

PR = número en `git log --merges` (`git log --merges --format='%h %s'`); informe = `docs/reports/…`. «Qué añadió» es un resumen mío de la cabecera del informe/`NOTES.md`, no la lista de archivos (no la calculé con `git diff`).

| Tarea | PR | Informe | Qué añadió |
|---|---|---|---|
| C10 — auditoría fusionada | #18 | `C10_audit_merged.md` | `NegativeTestsC10.lean`, auditoría de axiomas |
| R7 — Teorema 5.2 en Lean | #19 | `R7_thm52_lean.md` | `Roadmap/Thm52*.lean`, `LemmaB.lean` |
| R8 — teoría modular, siguiente paso | #20 | `R8_modular_next.md` | `Modular/Norton{Mat,Chain}.lean` |
| L3/L4 — grupo por tabla y `bc_of_check` | #21 | `L3L4_generic_bc.md` | `Lib/GroupTab.lean`, `Lib/BCGeneric.lean` |
| L1 — comando `#snf_cert` | #22 | `L1_snf_cert_cmd.md` | `Cert/*` |
| F1 — empaquetado | #23 | `F1_packaging.md` | bibliotecas por capas, `scripts/ci.sh`, `check_layers.py` |
| R9 — `BC₂(A₅)` | #24 | `R9_a5_fast.md` | `BC/Fast.lean`, `BC/StageF/A5/*`, `BC/BC2A5.lean` |
| F4 — `#bc_cert`/`#bc_auto` | #25 | `F4_bc_cert_auto.md` | `Lib/BCCert.lean`, `Lib/BCAuto.lean` |
| L6 — `target`/`strict` | #26 | `L6_target_matrix.md` | `Cert/Target.lean` |
| B1 — Pontryagin | #27 | `B1_pontryagin.md` | `Roadmap/Pontryagin.lean` |
| B3 — caracteres | #28 | `B3_char_bridge.md` | `Roadmap/CharBridge.lean` |
| A2 — validar la caché | #29 | `A2_cache_validate.md` | `Lib/BCAuto.lean` (editado), pruebas |
| B2 — puente S₃ | #30 | `B2_s3_bridge.md` | `Roadmap/BridgeS3.lean` |
| D2 — write-up y guías | #31 | `D2_writeup_update.md` | `paper/writeup.tex` y guías actualizados |
| A5 — formatos frontera, tabla de garantías | #32 | `A5_format_edge.md` | `TRUST.md` §3d, `Cert/TestEdge.lean` |
| B4 — subgrupos completos | #33 | `B4_subgroups.md` | `Roadmap/SubgroupBridge.lean` |
| A4 — consumidor externo | #34 | `A4_downstream.md` | `experiments/downstream/` |
| B6a — símbolos | #35 | `B6a_symbols.md` | `Roadmap/SymBridge*.lean` |
| B6b-2 — relaciones (C) y Θ₂ | #36 | `B6b2_conj_theta.md` | `Roadmap/RelBridge{Base,C,Theta}.lean` |
| B6b-1 — columnas, (V), (B2) | #37 | `B6b1_relations.md` | `Roadmap/RelBridge{,V,B2,B2b}.lean` |
| B6c — ensamblaje: `bridge_general` | #38 | `B6c_assembly.md` | `Roadmap/RelBridge{Ord,Assembly}.lean`, `BridgeGeneral.lean` |
| A6 — correcciones de la 2.ª auditoría Codex | #39 | `A6_audit2_fixes.md` (auditoría: `GPT_audit_round2.md`) | arreglos en `Lib/BCAuto.lean`, `Cert/Cmd.lean`, `experiments/downstream/` |

En curso al escribir esto (sin fusionar, **no** las cuento como hechas): A3 (los `.cert`/`.group` como dependencias de Lake) y D1 (paquete de lectura de los `REVIEW:`); ramas `claude/a3-lake-deps-*` y `claude/d1-packet-*`.

---

## 3. Lo que este mapa no cubre

* El contenido matemático de cada informe: eso lo cubren las guías de `docs/guide/lean/` y `docs/guide/research/`.
* El código Lean en detalle: ver `docs/guide/lean/` (otra sesión).
* Los ficheros de `docs/paper_notes/` (notas del estudiante en español). Están listados en el árbol, no resumidos aquí.
