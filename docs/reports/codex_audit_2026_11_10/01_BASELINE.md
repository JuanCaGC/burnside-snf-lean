# Línea base y verificaciones ejecutadas

Fecha de la auditoría: 10 noviembre 2026. Lean parte de `96bc29387abffcce52a5f28ffaf1a9e758f38690`; Julia de `055d1b5ad88ecca508dc074d4667dbd2daac8876`. Ambos hashes se comprobaron contra GitHub con `git ls-remote`, sin actualizar el contenido de los checkouts. Rama de esta revisión: `codex/audit-2026-11-10`.

## Alcance físico

Inventario inicial: 920 archivos versionados en Lean, entre ellos 264 `.lean`, 121 `.md`, 120 `.py`, 27 `.jl`, 22 `.sh`, cuatro `.tex`; 80 archivos versionados en Groups, entre ellos 24 `.jl`, siete `.py`, cuatro `.g`, seis `.md`. Parte del material son datos generados, experimentos históricos y registros, no módulos del build principal. Hay hashes SHA-256 iniciales de fuentes versionadas y archivos no versionados preexistentes en `evidence/baseline_hashes.json`.

Archivos protegidos sin subir: `docs/guide/.DS_Store`, `docs/reports/review_2026_11/`, y en Groups `bc/gl_vanishing_check.jl` y `bc/gl_vanishing_check_output.txt`. No se adoptó la revisión anterior como resultado de esta auditoría.

## CI oficial: los once gates pasan

Comando: `bash scripts/ci.sh`, ejecutado de nuevo en este checkout. Evidencia completa: [ci.log](evidence/ci.log).

- Build: 9246 trabajos, éxito; 7 s, **con caché caliente**.
- Búsqueda de tokens prohibidos: sin coincidencias fuera de las exclusiones documentadas.
- Gate de axiomas: éxito, 33 s.
- Suites Python: éxito, 15 s.
- Capas: éxito del gate, con la infracción heredada explícitamente permitida.
- Dependencias de archivos de datos: éxito.
- Productores/caché `bc_auto`: éxito, 13 s.
- Axioma introducido en target: rechazo esperado, prueba pasa.
- Consumidor downstream: éxito, 7 s.
- Consumidor deliberadamente roto: falla como debe, gate negativo pasa.
- Invalidación de caché por cambiar un byte: todos los casos pasan; 92 s medidos por el script (91 s en resumen del shell).

Los errores impresos por pruebas negativas **no** son errores inesperados. El resultado final es `CI: ALL GATES PASSED`. Se leyó previamente el código que modifica temporalmente fixtures: restaura bytes en `finally`. La verificación de hashes al cerrar distingue estas modificaciones transitorias de cambios persistentes.

Esto no equivale a una compilación íntegra desde cero ni audita el binario del kernel. No se borró `.lake` ni se repitió innecesariamente el build completo.

## Pruebas adicionales

- [Certificados independientes](09_RECOMPUTATION.md): 20 certificados, 20 mutaciones rechazadas; sin importar código del proyecto.
- `core_edges.lean`: pasa; dimensiones cero, rectangularidad, signos, diagonal sin cadena y filas dispersas mal formadas.
- `math_bridge_probe.lean`: pasa; acción de `theorem52` sobre generadores por `rfl`, transporte de S4/C2S3/A5 al cociente abstracto y frontera n=0.
- `tooling_empty_target.lean`: reproduce el rechazo incorrecto de dimensión definida; los casos literal y con precheck desactivado sí pasan.
- Tests R8 fuera del CI: 15/15 pasan (`evidence/tooling_r8_tests.log`).
- Escaneo completo de axiomas: 9128 declaraciones importadas de módulos del proyecto; **una** depende de `sorryAx`, el fixture `RmSorry`. Las restantes 9127 no presentan axiomas fuera de la lista permitida. No confundir este resultado con el gate oficial de 236 declaraciones; véase [T1](04_TOOLING.md).
- Julia `validate.jl all`: 88/88 (`evidence/julia_validate_all.log`); tests TOM y GL repetidos y descritos en `06_JULIA.md`.
- `paper/writeup.tex`: compila con Tectonic a 18 páginas. Las heurísticas de sintaxis y 185 nombres Lean pasan. Hay 23 `\todo` y warnings de maquetación.
- `scripts/review_packet_check.py`: **falla**; véase `07_DOCUMENTATION.md`.

## Independencia y límites

Tres agentes auxiliares hicieron lecturas y pruebas antes de ser interrumpidos por un límite de uso. El principal retomó sus archivos, verificó los contraejemplos y escribió la síntesis. Un mensaje de un agente no se contó como prueba. Los tiempos anteriores dependen de caché, máquina y concurrencia; no son un benchmark comparativo entre versiones.
