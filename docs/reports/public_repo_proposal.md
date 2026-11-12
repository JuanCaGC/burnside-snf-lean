# public_repo_proposal — copias candidatas para hacer público el trabajo

Escrito por Claude (IA) el 12 nov 2026 a petición del estudiante. **Nada de esto está subido ni fusionado.** Son dos ramas
locales huérfanas (un solo commit, sin historial), pensadas para revisar y descartar si no gustan.

| repositorio | rama candidata | dónde está el worktree | base |
|---|---|---|---|
| Lean (`burnside-snf-lean`, hoy **privado**) | `claude/public-results-proposal` | `.claude/worktrees/public-results-proposal/` (dentro de este proyecto) | árbol de `claude/review-fixes-2026-11` @ `d8c439c` |
| Julia (`combinatorial-burnside-groups`, hoy **público**) | `claude/public-results-proposal` | worktree temporal en el scratchpad de la sesión (si ya no existe, la rama sigue en `/Users/juancagc/Groups`) | `claude/exact-arithmetic` @ `1060f1d` |

## Criterio

Publicar **el resultado y lo que permite comprobarlo**: código, certificados, scripts que los generan, pruebas y el CI. No publicar el
proceso interno: guías de estudio y defensa, registro de sesiones de IA, experimentos, logs, el borrador de write-up.
El `README.md`, `TRUST.md` y el write-up los pone el estudiante: en la candidata de Lean hay **stubs** de `README.md` y `TRUST.md`
(un comentario `PLACEHOLDER` y los comandos de compilación) y **no hay `paper/`**.

## Lean: qué entra

* Raíz: `LICENSE` (MIT), `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `SNFCert.lean`, `SNFCertTests.lean`, `.gitignore`, `.gitattributes`, `docbuild/`, `ci/`.
* `SNFCert/` completo salvo `Spike/` y `Toy.lean` (fase 0; el experimento con `native_decide` vive en `Spike/`).
* `certs/` (sin `*.log`), `data/`, `tests/`, `demo/`.
* `scripts/`: exportadores, generadores de datos, oráculos de Python, `ci.sh` y sus gates. Se quitaron 16 scripts de exploración que nadie cita
  (`bc_explore`, `bc_pass2`, `bench_sparse`, `memprof`, `profile_build`, `r2/`, …); se conservaron los que el código o las guías citan.
* `experiments/downstream/` (lo necesita un gate del CI); el resto de `experiments/` no.
* `docs/`: `STATUS.md` (borrador de IA, **a decisión del estudiante** si se queda), `spec/`, `guide/lean/` (sin `defense_questions.md` ni
  `f_audit_tests_spikes.md`), `guide/library/`, `guide/research/review_packet.md` (lo lee el gate de cobertura `REVIEW`), `design/library.md` (con nota
  de que sus referencias apuntan al repositorio de trabajo) y **26 informes** de `docs/reports/` (los que el código y las guías citan), con un
  `README.md` que avisa que son históricos y que muchas rutas internas no están.

Cambios mecánicos en la copia (no en el repositorio de trabajo): globs de `SNFCert.Spike`/`Toy` quitados de `lakefile.toml`; rutas absolutas
`/Users/juancagc/Groups/bc` → variable `BC_DIR` (por defecto `~/Groups/bc`) en 7 scripts de Julia/sh y en 3 informes; enlaces rotos de guías arreglados
(0 enlaces `.md` rotos); comentario del `lakefile` que decía `test_lake_data_deps.sh` (es `.py`).

## Lean: qué NO entra (y dónde sigue)

Sigue todo en el repositorio privado.

| no entra | por qué |
|---|---|
| `NOTES.md`, `CLAUDE.md`, `AGENTS.md`, `tasks/` | registro de sesiones de IA e instrucciones para agentes. **Decisión del estudiante:** la regla del curso es que lo escrito por IA quede registrado; si hay que entregar ese registro, se puede dar en un repositorio aparte o en el privado |
| ~134 de los 160 informes de `docs/reports/`, `docs/reports/review_2026_11/` | historia de trabajo; contienen afirmaciones superadas y rutas internas |
| `docs/guide/pipeline/`, `docs/guide/research/` (salvo `review_packet.md`), `docs/paper_notes/`, `docs/PLAN.md`, `docs/design/` (salvo `library.md`), `docs/related_work.md`, `docs/cloud_env.md` | material de estudio y defensa del estudiante, planes, notas personales |
| `experiments/{L2,L5,R1,R4,R5,R8,hexprobe}`, volcados de perfil (`docs/reports/R1_data/`, ~4 MB) | exploración y logs |
| `paper/` | el write-up lo escribe el estudiante |

## Lean: verificación

Ver «Resultado de las comprobaciones» al final.

## Julia: qué cambia respecto de `claude/exact-arithmetic`

El repositorio ya es público, así que **no se puede quitar lo ya publicado** sin reescribir historia. La candidata solo recorta el árbol:

* se quitan los cuatro registros crudos de agentes (`bc/gl_module_codex_report.md`, `gl_p7_codex_report.md`, `gl_r3_codex_report.md`, `gl_make_report.py`) y los lanzadores `bc/gl_run_*.py` (rutas absolutas al binario de Julia);
* se arreglan las tres menciones de esos informes en `bc/REPORT.md` y dos comentarios de `bc/gl_classify_p3.jl`;
* se conserva todo lo demás: `BurnsideC.jl`, `validate*.jl`, certificados, `REPORT.md` (con la corrección M2) y los `gl_*.jl` con sus `*_output.txt`.

**Lo que ya es público y esta candidata no resuelve:** (a) `bc/CODEX_LOG.md` y `bc/guia/*` ya no están en el árbol de `main` pero siguen en el historial;
(b) los commits llevan tu correo personal como autor; (c) `bc/gl_classify_p7_attempt1_output.txt` conserva una ruta absoluta (no se edita un log);
(d) en `main` siguen los cuatro informes de Codex hasta que se fusione algo.
Para (a) y (b) solo sirve reescribir historia (`git filter-repo` + force-push), que no se hace sin tu OK explícito y rompe forks y enlaces.
`gl_vanishing_check.jl` y su salida (sin seguimiento en tu `main`) no están en la candidata.

## Qué debe hacer el estudiante antes de publicar

1. Escribir `README.md`, `TRUST.md` y el write-up; decidir si `docs/STATUS.md` se queda (está en español y firmado como borrador de IA).
2. Decidir dónde queda el registro de uso de IA (`NOTES.md`).
3. Leer la lista de «no entra» y mover de un lado a otro lo que quiera.
4. Barrer el historial en busca de secretos si se publica sobre el repositorio existente (`gitleaks`/`trufflehog`); la candidata no tiene historial.
5. Para publicar: o bien crear un repositorio nuevo con la rama huérfana, o bien (con `--force`, solo si aceptas perder el historial) reemplazar el actual. No se ha hecho ninguna de las dos.

## Resultado de las comprobaciones (12 nov 2026)

* Candidata de Lean (commit huérfano, 1 commit): `bash scripts/ci.sh` en una copia limpia → **14 de 14 gates PASS** (`lake build` en frío, 2334 s con la máquina compartida). 0 enlaces `.md` rotos.
* Los informes de `docs/reports/` copiados siguen teniendo referencias internas a archivos que no están (avisado en su `README.md`).
* Julia 1.12.4 + OSCAR sí están en el Mac del estudiante (una primera versión de este informe decía lo contrario sin haberlo comprobado).
* Rama `claude/clean-main` de Julia (historial conservado + 1 commit de limpieza): `julia --project=. validate.jl` → 48/48; `validate.jl all` → **88/88**, salida 0.
* `scripts/gen_cert.jl` con `BC_DIR` apuntando a esa rama, S₃ n=2: matriz 10×7, `U·A·V = D`, grupo `ℤ/2`, coincide; salida en el scratchpad, nada escrito en el repositorio. Los demás scripts con `BC_DIR` (`gen_c2s3_cert.jl`, `export_direct_symbols.jl`, `direct_stats.jl`, `theta_check.jl`, `gen_more_certs.sh`) no se ejecutaron.
* Nada subido, nada fusionado.
