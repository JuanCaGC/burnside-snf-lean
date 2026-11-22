# Documentación y material de entrega

## D1 — Media: packet REVIEW incompleto y referencias desplazadas

`python3 scripts/review_packet_check.py` falla. Cuenta 145 líneas REVIEW en SNFCert, pero solo 125 mencionadas y presentes en el índice. De las 20 ausentes, 9 corresponden a líneas desplazadas en `BC/Group.lean` y `BC/SymbolFacts.lean`; 11 a material nuevo de `DpCerts` y `Thm52CrossMore`. Hay 9 entradas que ya no apuntan a REVIEW. [Log completo con ubicaciones](evidence/review_packet_check.log).

No son necesariamente veinte enunciados enteramente nuevos: parte del problema es indexación por línea. Recomendación: actualizar el packet y usar nombres Lean como identificadores estables, conservando líneas como ayuda; incorporar el checker al CI. Un packet «100 % completo» es falso para este HEAD. La revisión humana de los enunciados sigue siendo tarea del estudiante; esta auditoría no la registra como hecha por él.

## D2 — Media: estado actual contradictorio entre documentos

- `README.md:15,71` todavía dice que BCModel no está enlazado/completo respecto de la definición abstracta; `:26` anuncia correctamente `BridgeGeneral`. El probe de [03](03_MATHEMATICS.md) confirma que el puente general permite transportar S₄, C₂S₃ y A₅.
- `README.md:22` incluye D₅ y D₇ entre los que carecen de enlace, pero `Thm52CrossMore` ya contiene los cruces concretos. S₅/S₆ deben distinguirse.
- El ejemplo de dependencia de README conserva `https://github.com/OWNER/REPO` y `rev = "main"`; no es una instrucción reproducible para el origin real, cuya rama base aquí es master. No se determinó ni cambió la visibilidad pública del repositorio.
- AGENTS.md y algunos encabezados antiguos describen el hueco matriz→BC como enteramente abierto; son fotografías anteriores. `Core.lean` puede legítimamente limitarse a SNF, pero esa limitación del módulo no debe presentarse como limitación de todo el proyecto actual.
- `docs/guide/research/open_questions.md` conserva una tabla con 17 TODO/10 páginas y texto posterior con 23 TODO; también conserva el estado previo a `NortonMat` antes de sus actualizaciones. Las adendas no corrigen las tablas que el lector ve primero.
- La definición del artículo y su versión deben corregirse según M1; las notas GL y la fórmula de Möbius según M2/R1. Estos son problemas matemáticos, no solo estilo.

Mejorar con una página breve de estado vigente y enlaces a teoremas concretos. Los reportes históricos deben conservar fecha/commit y etiquetarse como históricos, sin reescribir su evidencia original.

## Write-up: compilación efectiva, aún es un borrador

Se ejecutó Tectonic sobre `paper/writeup.tex`, con salida exclusivamente en `evidence/tex/` (ignorada por Git). **Compila a 18 páginas A4**, 224582 bytes en esta ejecución. [Log](evidence/tex_compile.log). No se habían de asumir las afirmaciones antiguas «nunca compilado» como estado actual.

Las herramientas de sintaxis y nombres pasan: 185 nombres Lean resueltos, 19 labels y 7 bibitems; quedan **23 `\todo`**. [Sintaxis](evidence/tex_syntax.log), [nombres](evidence/tex_names.log). La cuota local de `docs/PLAN.md:60` es 3–10 páginas: el borrador no la cumple. Hay warnings de cajas desbordadas, hasta 36.32 pt. No se afirma una inspección visual completa ni se entrega el PDF como documento terminado; el producto solicitado son estos informes Markdown.

Prioridad de edición: seleccionar los teoremas esenciales, precisar versión/convención y confianza, resolver TODO con palabras del estudiante y recortar apéndices. Corregir la maquetación después de ese recorte. Las otras fuentes TeX históricas no se compilaron todas.

## Demo

Se repitió `DEMO_VERBOSE=1 bash demo/run_all.sh`: los cinco ejemplos dan el estado esperado. Demos 1–3 rechazan entradas deliberadamente alteradas y por eso salen con 1; demos 4–5 salen con 0. [Log](evidence/demo.log). Los mensajes de error en ese log forman parte de la demostración y no deben resumirse como cinco builds ordinarios exitosos.
