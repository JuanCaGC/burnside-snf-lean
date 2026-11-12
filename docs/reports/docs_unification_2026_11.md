# docs_unification_2026_11 — plan para unificar y corregir los textos

Rama `claude/review-fixes-2026-11` (Lean) y `claude/exact-arithmetic` (Julia, local). Escrito por Claude (IA) el
12 nov 2026 a petición del estudiante. La sección «Resultado» del final se rellena al ejecutar.

## Principio

Una sola fuente de verdad: [`docs/STATUS.md`](../STATUS.md). Cada texto vivo se compara con ella y con el código.
No se cambia ningún enunciado de Lean ni ninguna definición; en `.lean` solo comentarios.

## Clases de archivos y qué se hace con cada una

| clase | archivos | acción |
|---|---|---|
| A. Entregable | `paper/writeup.tex` | reescribir a ≤ 10 páginas; quitar los `\todo` que se pueden resolver con el código; dejar marcados solo los que son del estudiante (primera persona, autoría, lectura del artículo); añadir versión/convención del artículo y las dos explicaciones de `Θ₂`; compilar |
| B. Públicos | `README.md`, `TRUST.md`, `AGENTS.md` | alinear con STATUS (conteo de gates, D₅/D₇/A₅, corolarios abstractos, versión del artículo) |
| C. Guías del estudiante | `docs/guide/lean/`, `library/`, `pipeline/`, `research/` | corregir afirmaciones desfasadas, nombres que ya no existen, conteos; enlazar a STATUS. `review_packet.md` solo se resincroniza con su script |
| D. Diseño y plan | `docs/PLAN.md`, `docs/design/`, `docs/spec/`, `docs/related_work.md`, `docs/paper_notes/` | corregir estado; no reescribir decisiones |
| E. Históricos | `docs/reports/*` (84), `tasks/*` | **no se reescriben**. Índice `docs/reports/README.md` con aviso «histórico; vale STATUS». Única excepción: errores de hecho en los informes de esta rama |
| F. Comentarios de código | `SNFCert/**/*.lean` (no `Data/`), `scripts/` | comentarios y docstrings desfasados (nombres inexistentes, «not proved» que ya es teorema, «TODO» hechos). Los bloques `REVIEW:` solo se tocan si citan algo falso, y cada cambio se lista para el estudiante |
| G. Generados | `SNFCert/Data/`, `certs/`, `*_output.txt`, `BC/Stage*/` | no se tocan |
| H. Julia | `README.md`, `bc/REPORT.md`, `bc/gl_module_notes.md`, informes `gl_*` | corrección M2 (fórmula de inducción parabólica) en `gl_module_notes.md:50–83` y `REPORT.md:201–208`; coherencia README ↔ REPORT; nota sobre la rama de aritmética exacta. Los `*_codex_report.md` son históricos: solo un aviso |
| I. `NOTES.md` | — | no se reescribe; una sección corta al final con la rama y este informe |

## Orden de ejecución

1. STATUS (hecho antes de este plan).
2. Write-up (Claude, a mano).
3. En paralelo, agentes de Codex con conjuntos de archivos disjuntos: (C-lean) `docs/guide/lean` + `library`;
   (C-rest) `docs/guide/pipeline` + `research`; (B+D) públicos, diseño, plan, spec; (F) comentarios de código;
   (H) Julia. Ningún agente ejecuta `lake build` ni hace commits; Claude revisa cada diff antes de confirmarlo.
4. Índice de históricos y sección de `NOTES.md`.
5. Verificación: `lake build`, `bash scripts/ci.sh`, compilación del PDF, `review_packet_check.py`.
6. Commits pequeños por clase; push de la rama de Lean. La de Julia no se sube sin permiso.

## Lo que este plan no hace

* No aprueba nada por el estudiante: el write-up sigue siendo un borrador de IA hasta que el estudiante lo haga suyo.
* No toca los informes históricos aunque contengan afirmaciones superadas.
* No unifica el idioma: público y código en inglés, guías en español.

## Resultado

(pendiente)
