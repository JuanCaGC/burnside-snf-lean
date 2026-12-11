# Reescritura del write-up — 7 diciembre 2026

Rama: `codex/writeup-final-2026-12-07`. Base: `ac4c0b754f68f45534bbeed79410b8e71f25aa3f`.

## Plan

1. Conservar las definiciones y el alcance matemático; presentar una contribución del curso centrada en comprensión y verificación.
2. Desarrollar la prueba del cokernel y un ejemplo conductor de S3, distinguiendo matriz directa y matriz por bloques.
3. Integrar las explicaciones duplicadas; conservar C3 como comprobación de las convenciones y resumir el puente, Theorem 5.2 y Lemma 5.1.
4. Reducir cronología, conteos de líneas y benchmarks; remitir a los informes existentes sin borrar evidencia histórica.
5. Mantener la atribución y los límites de comprensión ya declarados por el autor, sin dar por aprobada esta nueva redacción.
6. Comprobar nombres, referencias, argumentos y maquetación; compilar el PDF con el Makefile y revisar todas sus páginas.

No se editarán Lean, Julia, datos ni configuración. No se harán commits ni push. Copia anterior y huellas de archivos: `/Users/juancagc/Revisiones/writeup_rewrite_2026_12_07/`.

## Estado

Completado. La nueva fecha comunicada por el usuario es 16 diciembre 2026. El PDF final de esta reescritura ocupa 9 páginas, dentro de las 3–10 solicitadas.


## Resultado editorial

- El resumen distingue la contribución revisada por el estudiante del desarrollo más amplio asistido por IA.
- Cinco secciones principales: problema, certificados, ejemplo S3, decisiones de formalización, resultados/validación/límites.
- Prueba del cokernel desarrollada en tres pasos: misma red de filas bajo U, transporte por V, cociente coordenada a coordenada. Se aclaran ℤ/0ℤ, columnas libres y filas nulas; se usa N para columnas y n para grado.
- Ejemplo S3 con los once símbolos: seis de subgrupos C2, cinco de C3; anulación de los primeros, reducción de los demás a x+y=0 y x=y, y no trivialidad por un mapa a ℤ/2. La diagonal de Julia se interpreta separadamente de la matriz del modelo.
- Se conservan Θ₂, la comparación de variantes de C3, el puente general y la forma operacional de Lemma 5.1. Se mantienen los límites sobre S5/S6, D5/D7, el puente de bloques Julia y la identificación con el artículo.
- Se fusionan las explicaciones duplicadas; se retiran del cuerpo cronologías y benchmarks que permanecen en informes históricos. Las referencias Lean explícitas pasan de 35 a 17.
- Se preserva el contenido personal previamente confirmado, sin afirmar que la nueva redacción ya recibió la revisión final del autor. Se acredita la reescritura a Codex.
- Las referencias a números de ítems se sustituyen por referencias de secciones; se elimina la frase ambigua sobre Julia dentro del CI.

## Comprobaciones realizadas

- `make -C paper`: correcto. 17 nombres Lean, ninguno sin resolver; 12 etiquetas y 9 entradas bibliográficas; sintaxis heurística correcta.
- Compilación Tectonic: 9 páginas, sin avisos TeX en la ejecución final. Se corrigió un desbordamiento en el primer borrador sin cambiar márgenes ni tamaño de letra.
- Se renderizaron y revisaron visualmente las nueve páginas: sin fórmulas cortadas, solapamientos ni problemas visibles de tabla o referencias.
- Revisión matemática manual del argumento de U,V,D; del criterio de restricción; del cálculo exhaustivo de S3 y de las relaciones de C3. No se añadieron teoremas Lean.
- `scripts/bn_variants_check.py`: reproduce ℤ frente a ℤ⊕ℤ/2 para n=2; logs externos.
- `scripts/third_oracle_check.py`: 11/11 casos correctos, incluidos S3 y C3.
- `git diff --check`: limpio.
- No se repitió el CI completo ni `lake build`: no cambian código, datos ni entradas ejecutables. Las comprobaciones de esta sesión son editoriales y de los ejemplos; no se presentan como una nueva ejecución de CI de la futura revisión de entrega.

## Archivos y evidencia

Se modificaron `paper/writeup.tex`, este informe y una nota breve en `NOTES.md`. El PDF de salida es `paper/writeup.pdf`, ignorado por Git. La copia anterior, la nueva, los renders y logs quedan en `/Users/juancagc/Revisiones/writeup_rewrite_2026_12_07/`. No se tocó el checkout principal ni se hicieron commits/push.

La comparación de hashes de los archivos rastreados permite verificar que los únicos cambios respecto a ac4c0b7 son el TEX y la nota de NOTES; el informe es un archivo nuevo. La rama permanece `codex/writeup-final-2026-12-07` en el worktree `review-fixes-2026-11`.

## Pendientes de cierre

1. Lectura final del autor: la reescritura está completa, pero no se da por aprobada su nueva formulación. Especial atención al resumen y al apartado de contribución personal.
2. Fijar la revisión que se entregará y registrar su validación; el texto conserva un único marcador TECH para este cierre y la lectura final. No se inventa un hash futuro ni se afirma una ejecución sobre él.
3. Retirar ese marcador al cerrar la entrega. No hace falta ampliar las matemáticas para completar esta reescritura.

## Cierre final (11 diciembre 2026)

La reescritura de este informe fue revisada y editada después por el autor junto con Claude y Codex, y se adopta como versión definitiva de `paper/writeup.tex`. Cambios decididos por el autor sobre el texto de Codex: se eliminaron el pendiente del commit de entrega, el marcador TECH y las frases que indicaban lectura pendiente; la fecha queda fija (16 de diciembre de 2026); se redujeron las repeticiones y la discusión de versiones del artículo (queda la distinción mínima para C₃); se aclaró que las dos entradas elegidas a la izquierda de las relaciones operativas son no nulas; se retiró la cifra de memoria; la explicación de la caché dice que se guardaban certificados rechazados, con fallos posteriores y sin teoremas falsos; y se explicitaron las mejoras de especificación y validación.

Comprobado el 11 de diciembre contra el código y los informes: `Cert/Cmd.lean` contiene funciones `partial`; `TRUST.md` y `A2_cache_validate.md` respaldan la caché y los objetivos con axiomas adicionales; `rowLattice_congr` y `rowLattice_filter_of_zero` respaldan filas repetidas y nulas; `BCModel_enum_independent`; `BC2_C3_generic` (ℤ); las dimensiones de la tabla coinciden con `docs/STATUS.md`. El PDF tiene 9 páginas, sin avisos de TeX, con 17 nombres Lean resueltos. El pendiente «lectura final del autor» y el marcador TECH de la sección anterior quedan cerrados. El commit publicado se indica en la entrega, no en el documento. El resultado de `lake build` y del CI sobre el árbol integrado se registra en `NOTES.md`.
