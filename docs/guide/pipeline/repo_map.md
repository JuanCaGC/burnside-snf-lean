# Mapa del repositorio

Árbol anotado de las carpetas de primer nivel y de las subcarpetas que importan, y la tabla de cada tarea
(C1–C9, R1–R6) con su brief, su informe, su PR y los ficheros que añadió.

Recuento de ficheros versionados (`git ls-files`, 2026-11-04): 489 en total; `SNFCert/` 86, `docs/` 109, `experiments/`
142, `scripts/` 80 (incluye 2 `.pyc`), `certs/` 17, `data/` 28, `tasks/` 15, `paper/` 2.

---

## 1. Árbol anotado

```text
burnside-snf-lean/
├── CLAUDE.md          Instrucciones para agentes (reglas duras, trampas ya aprendidas). AGENTS.md es una copia idéntica
│                      salvo el título. Leer primero.
├── AGENTS.md          Copia de CLAUDE.md para otro agente.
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
│   ├── BC/            Modelo de `BC_n(G)` dentro de Lean (C2, C7, C8, C9). 28 ficheros (incluidos los de `Stage/`): definición (`Model`, `Group`,
│   │                  `Groups`, `Char`), `Dump` (volcado de la matriz), `BC2S3`, `BC2S4`, `BC2C2S3` (los teoremas),
│   │                  `Stage/` (etapas generadas), `StageGen.lean` (generador), `AuditC8*` (auditoría).
│   ├── Modular/       R6: `Action`, `Perm`, `Chain`, `Norton`, `Reduction`, `Audit`, `All` (agregador), `Data/` (generado).
│   ├── Roadmap/       R4: `Mobius`, `PresentedIso`, `PsiS3`, `PsiS3Data` (generado), `Thm52Cross`.
│   └── Spike/, Toy.lean   Material de la Fase 0 (no se compila desde la raíz).
│
├── certs/             Certificados de Julia y del modelo Lean (texto plano). Ver data_and_certs.md §1–2.
│   ├── snf_certificates.txt        Fuente de `Data/Snf.lean` (S₃, S₄).
│   ├── a5/d5/d7/s5/s6_n2.txt       Certificados de Julia (con Uinv/Vinv).
│   ├── c2s3_certificate.txt        C₂×S₃; `c2s3_run.log` es su log.
│   ├── bc_model_*_n2.txt           Matrices del modelo BC de Lean (vía `snf_py.py`).
│   ├── oracle/                     Símbolos de la definición directa (Julia) para comparar con Lean.
│   └── gen_more.log                Log de `gen_more_certs.sh`.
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
│   ├── spec/bc_definition.md       Especificación de la definición de `BC_n(G)` (el estudiante debe revisarla).
│   ├── paper_notes/                Notas del estudiante sobre el paper (español), con `bc_note.tex`.
│   ├── reports/                    Un informe por tarea (`C*.md`, `R*.md`) y sus datos: `R1_data/`, `R2_evidence/`.
│   ├── patches/julia/              Seis parches propuestos a la librería Julia (no aplicados) + README (R2).
│   └── guide/                      ESTAS GUÍAS (pipeline, lean, research). Solo añaden, no cambian nada del código.
│
├── experiments/       Exploraciones aisladas, no importadas por el root.
│   ├── R5/                         ~70 ficheros: scripts Python y salidas de R5 (ver scripts.md §7.1).
│   ├── hexprobe/                   Proyecto Lean aislado de C3 (sonda de `hex`): su propio lakefile.
│   ├── R1/, R4/                    Benchmarks Lean (R1) y esqueleto de R4.
│
├── paper/             LaTeX del borrador (C6): `writeup.tex` (≈ 45 KB) y `Makefile` (`make -C paper`).
│
└── tasks/             Briefs de las tareas (C1…C9, R0…R6). Cada uno dice qué leer, qué entregar y las reglas.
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

## 3. Lo que este mapa no cubre

* El contenido matemático de cada informe: eso lo cubren las guías de `docs/guide/lean/` y `docs/guide/research/`.
* El código Lean en detalle: ver `docs/guide/lean/` (otra sesión).
* Los ficheros de `docs/paper_notes/` (notas del estudiante en español). Están listados en el árbol, no resumidos aquí.
