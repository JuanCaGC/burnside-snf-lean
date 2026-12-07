# Integración del write-up y de la auditoría — 2 diciembre 2026

## Alcance y estado para la siguiente sesión

Trabajo realizado por OpenAI Codex a petición del usuario: corregir el candidato fusionado, integrar la auditoría reparada y validar Lean, CI y PDF. Worktree: `.claude/worktrees/review-fixes-2026-11`, rama existente `claude/lemma51-2026-11-22`, base `5ee6673`. La integración está **sin commit y sin push**. No se hizo un merge de ramas ni se movió HEAD: se aplicaron selectivamente los archivos de la reparación `2dc73e5`, adaptando CI al estado reciente.

El candidato es `paper/writeup_merged.tex`. **No se sustituyó `paper/writeup.tex`**, ni el de este worktree ni el del checkout principal. Los dos archivos inicialmente no versionados (`writeup_merged.tex` y `scripts/bn_variants_check.py`) eran trabajo previo de Claude: se editó el primero y se preservó el segundo. No cambiar ni descartar esos archivos al consolidar.

## Cambios

- Se añadió la reducción manual de las cinco clases de caracteres de C₃. La fórmula literal de v1 da `c=2a, e=2b, d=0, d=c+e`, por tanto `Z ⊕ Z/2`. La fórmula con casos da `c=a, e=b, d=0, d=c+e`, por tanto `Z`. No depende de confiar en el nuevo algoritmo Python de Smith.
- Se comparó la discrepancia con la descomposición de la propia v1. Para 2022/2024 se escribió explícitamente el cociente `BC₂(C₃)^nontriv`. Se añadió el caso tautológico de dos caracteres cero y se corrigieron las referencias internas.
- Se integraron los tres scripts de auditoría y el informe/evidencia de `2dc73e5`. Se añadió la auditoría exacta como puerta de CI y sus 42 tests a la suite Python, conservando las puertas nuevas de master. La plantilla de CI llama al mismo script.
- Se alinearon README, TRUST, STATUS y REVIEWING: fechas/URLs de los PDFs, relación operacional, ausencia de una prueba Lean de la equivalencia con el texto externo, 15 puertas actuales, y separación de mediciones históricas. Se retiraron los conteos de commits como medida de autoría. **Quedaron sin alinear** `docs/README.md` y `docs/guide/library/README.md` (decían 14 puertas) y una medición sin identificar en la introducción de README; se corrigieron en la revisión posterior (abajo).
- En Lean solo cambió el comentario de `RelB` en `Lemma51Def.lean`, con el mismo número de líneas para conservar el índice de revisión. No cambiaron definiciones, enunciados, pruebas, certificados ni datos generados.
- Se acortó el título de la sección 4 y la leyenda de la tabla 2, y se ajustó la bibliografía para eliminar los avisos de maquetación. Se retiraron los TODO técnicos de integración y de alineación; el de alineación se retiró antes de que estuviera resuelto (ver revisión posterior). No se inventaron aprobaciones ni testimonios personales.

## Validación

Los comandos se ejecutaron desde este worktree. Evidencia: `writeup_integration_2026_12_02_data/`.

- `bash scripts/ci.sh`: **15/15 puertas aprobadas**, código de salida 0, 178.78 s totales; `lake build` completó 9253 trabajos (48 s), auditoría de 248 declaraciones (236 con los tres axiomas estándar y 12 con un subconjunto). Resultado final en `ci_result.json` y `ci.log`. Incluye `lake build`, sin flags de omisión. Es una compilación **incremental**, no una nueva compilación en frío.
- `python3 -I scripts/test_audit_reparse.py`: 42 tests aprobados (`audit_tests.txt`).
- `python3 -I scripts/audit_reparse.py --mutate --json .../audit.json`: 38 instancias, 24 certificados distintos, 459 mutaciones rechazadas, ningún fallo (`audit.txt`, `audit.json`).
- `python3 -B scripts/bn_variants_check.py`: reproduce los grupos de C₃ para n=2..5 (`bn_variants.txt`); no certifica el algoritmo de Smith en general.
- `python3 -B scripts/check_tex_names.py paper/writeup_merged.tex`: 34 nombres, 0 sin resolver.
- `python3 -B scripts/check_tex_syntax.py paper/writeup_merged.tex`: pasa; no reemplaza la compilación real.
- Compilador integrado del editor: éxito. `tectonic --keep-logs paper/writeup_merged.tex`: éxito sin avisos de cajas, citas o referencias (`latex.log`). PDF de 9 páginas; se inspeccionaron visualmente todas las páginas y se revisaron de nuevo las afectadas por la última edición. Sin desbordamientos ni texto cortado. Las páginas son densas, pero el documento queda dentro del límite de 10.
- `scripts/review_packet_check.py`: 162 líneas REVIEW, cobertura del 100%. `git diff --check`: pasa.

Las pruebas negativas de CI producen errores Lean deliberados: su éxito consiste en rechazar el consumidor o certificado incorrecto. No confundir esas líneas con un fallo de la campaña; consultar el resumen de puertas.

## Reproducción y procedencia

La base por sí sola no contiene estos cambios sin commit. `baseline.sha256.json` registra el estado inicial; `writeup_merged.before.tex.txt` conserva el candidato recibido. El manifiesto final y el diff registran los cambios de esta integración. La evidencia heredada de `repair_certificate_audit_data/` mantiene sus fechas y revisiones originales; la nueva ejecución se guarda separadamente.

No se volvió a ejecutar Julia. No se afirma una compilación en frío de esta integración. La inspección del PDF no sustituye la revisión de autoría y comprensión del estudiante. Las fuentes posteriores se identifican por URL y fecha; no se afirma una comparación íntegra de sus veinte páginas.

## Pendiente para Claude y el autor

1. Revisar los cambios locales y decidir la adopción de `writeup_merged.tex` como `paper/writeup.tex`. Los comandos por defecto aún apuntan al archivo antiguo.
2. Completar los nueve TODO personales; quedan dos TECH: bibliografía final y revisión/hash de la entrega (incluye el control de compilación en frío de la versión final).
3. Cuando el usuario autorice guardar/publicar en Git, incluir también los scripts e informes nuevos; no basta con el diff de archivos ya versionados. No se ha publicado nada durante esta tarea.
4. Registrar el commit definitivo. Repetir CI si cambian entradas ejecutables y revisar el PDF tras los cambios personales.
5. Los informes históricos no se reescribieron: sus antiguas frases sobre la fórmula de v1 y sobre «14 puertas» describen el estado de aquellas sesiones. El paquete de aprobación recibió solo una nota (ver revisión posterior); las aprobaciones históricas se conservan.

## Incidencias de la edición

Dos intentos de sustituir el comentario se detuvieron por una comprobación del número de líneas antes de escribirlo; se corrigió preservando las referencias REVIEW. Una sustitución de texto LaTeX se detuvo por un escape de expresión regular antes de guardar; se repitió correctamente. No fueron fallos matemáticos ni de compilación.

## Revisión posterior (2 dic 2026, Claude, a petición del usuario)

Revisión del trabajo anterior y correcciones **solo documentales**; no se tocó ningún archivo Lean, certificado o dato en este paso. Sin commit y sin push. `paper/writeup.tex` y `AGENTS.md` no se modificaron.

### Qué se corrigió

- **Cuerpo del write-up** (`paper/writeup_merged.tex`): se retiraron las notas transitorias («integrado localmente en este working tree», «todavía no es un commit», «compila sin avisos y se revisó visualmente») y la remisión a este informe. La información pertinente para la reproducibilidad se conserva con la forma de hechos fechados: las fuentes descritas son `5ee6673` más la reparación de la auditoría (`2dc73e5`) y un cambio solo de comentario en la documentación de `RelB`; las puertas pasaron 14/14 en `a6182d0` (332 s) y en `d9cb4ef` (158 s), y 15/15 (179 s) en un árbol basado en `5ee6673` antes de commitear; ninguna es una ejecución de la revisión final (queda un TODO técnico). La nota de IA dice que Codex corrigió el texto e integró la reparación el 2 dic; ya no remite a este informe. El seguimiento de la integración vive aquí y en `NOTES.md`.
- **Maquetación:** el título de la sección 3 llevaba matemáticas en el marcador del PDF (tres avisos de `hyperref`); ahora usa `\texorpdfstring`.
- **Avisos «Integration update»:** retirados de README, TRUST, STATUS y REVIEWING (eran notas de proceso sobre un árbol sin commit).
- **Referencias al CI actual (15 puertas):** `docs/README.md` (tabla de carpetas y apartado 7, donde la medición de `a6182d0` se identifica como de 14 puertas), `docs/guide/library/README.md` (lista de puertas, con la auditoría de certificados) y la introducción de `README.md` (14 puertas en `a6182d0`, 15 en un árbol basado en `5ee6673` antes de commitear, compilación en frío de `b8e5b8f`).
- **Paquete de revisión** (`docs/guide/research/review_packet.md`): en R154 (`RelB`) se añadió una «nota posterior» que dice que cambió únicamente la explicación documental del docstring (mismas líneas; sin cambios en `RelB`, `relB` ni en los teoremas), que la explicación nueva **está pendiente de revisión del estudiante y no se da por aprobada**, y que se conserva la aprobación del 22 nov. Se añadió una línea equivalente en los límites del paquete (§8). Las aprobaciones históricas no se modificaron.

### Verificación de este paso

Compilación con `tectonic --keep-logs paper/writeup_merged.tex`: éxito, **9 páginas**, 0 avisos de cajas, citas, referencias ni `hyperref` (`paper/writeup_merged.log`, ignorado por git); se revisaron visualmente las páginas 8 y 9. `check_tex_names.py`: 35 nombres, 0 sin resolver; `check_tex_syntax.py`: pasa; `review_packet_check.py`: 100 %; todos los enlaces relativos de los `.md` resuelven (salvo dos falsos positivos en fórmulas); `git diff --check`: pasa. TODO: 9 personales y 2 técnicos. No se repitió el CI completo: los cambios de este paso no tocan Lean ni código ejecutable.

### Qué quedó alineado y qué permanece pendiente

Alineado con 15 puertas: README, TRUST, STATUS, REVIEWING, `docs/README.md`, `docs/guide/library/README.md`, `ci/github-actions-ci.yml`, `scripts/ci.sh` y `paper/writeup_merged.tex`.

Con «14 puertas» a propósito, por ser históricos y estar identificados por revisión y fecha: `NOTES.md` (entradas del 2 dic), las mediciones de `a6182d0` y `b8e5b8f` en STATUS, REVIEWING y README, y `docs/reports/*`. Con «14 puertas» sin tocar por instrucción o por ser notas fechadas: `AGENTS.md` (decisión del usuario), `paper/writeup.tex` (se preserva) y las notas del 12 nov de `docs/design/{library,next_steps,project_map}.md`.

Pendiente:

1. ~~Revisión del estudiante de la nueva explicación del docstring de `RelB` (R154)~~: **aprobada el 2 dic 2026** con el alcance y la base (lectura de Claude de los textos impresos) registrados en el paquete (R154), `docs/STATUS.md` §4 y el informe de revisión guiada («Aprobación explícita 5»).
2. Al adoptar el candidato como `paper/writeup.tex`, **renombrarlo** y actualizar las referencias a `paper/writeup_merged.tex` que quedan en README, TRUST, STATUS, REVIEWING y en el docstring de `RelB` (solo comentario, mismas líneas).
3. Los 9 TODO personales y los 2 TECH (bibliografía final; hash de la revisión entregada, con CI y compilación en frío de esa revisión).
4. **Al commitear** (con autorización del usuario) añadir también los archivos sin seguimiento: `paper/writeup_merged.tex`, `scripts/bn_variants_check.py`, `scripts/test_audit_reparse.py`, `docs/reports/repair_certificate_audit.md` y su carpeta de datos, y este informe con su carpeta de datos.
5. Un cambio de comentario en `Lemma51Def.lean` modifica ese archivo: antes de la entrega conviene repetir `lake build` y el CI sobre la revisión definitiva.
