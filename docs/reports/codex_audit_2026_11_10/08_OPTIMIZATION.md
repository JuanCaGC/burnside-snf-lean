# Mejoras y optimización, por prioridad

No se implementaron cambios de producción. Las prioridades separan corrección, facilidad de revisión y rendimiento; las estimaciones de ganancia sin medición se indican como propuestas.

## Primero: garantizar exactitud y observabilidad

1. Eliminar overflow en `cokernel_group` antes de optimizar el pivoteo. BigInt/ZZ o reinicio exacto con operaciones comprobadas; regresión con la matriz 2×2 de J1 y diagonales mayores que Int. Medir coste con matrices reales y el mismo resultado exacto.
2. Aislar fixtures negativos de imports públicos y auditar todas las dependencias axiomáticas. Sustituir el parseo por líneas por una auditoría directa de Lean o formato robusto.
3. Hacer que `validate.jl` falle por exit status cuando falle una expectativa; validar parámetros primos de certB. Estas mejoras hacen creíbles los benchmarks y automatizaciones posteriores.
4. Corregir unidades RSS antes de decidir que una tarea requiere más RAM. Registrar plataforma, versiones, commit, número de threads, caché y tipo de medición.

## Lean: mantener y extender el camino disperso

Se repitieron obligaciones de S₄ en archivos nuevos, con idéntica importación `SNFCert.Instances`, un solo proceso Lean a la vez y `decide +kernel`. Datos de [perf_runs.json](evidence/perf_runs.json):

- Solo importar: 3.643 s.
- Cinco comprobaciones dispersas (forma y productos separados; D es diagonal por construcción): 3.640 s.
- Cuatro comprobaciones densas (UAV, dos inversas y diagonal): 36.766 s.

Son mediciones únicas con caché de módulos, del tiempo total del proceso; **no** microbenchmarks de kernel ni rebuilds fríos. El resultado disperso está en el ruido de arranque/importación y no permite asignarle un coste negativo al restar la línea base. La diferencia total sí corrobora que la representación dispersa ya evita el coste dominante de estas obligaciones densas. No atribuir a una optimización nueva algo ya presente en el repositorio.

[Probes disperso](probes/perf_sparse.lean), [denso](probes/perf_dense.lean), [importación](probes/perf_import.lean). El checker disperso prueba forma de las matrices, diagonal y cuatro productos; su soundness se revisó en [02](02_LEAN_CORE.md).

Siguientes opciones, sin promesa de factor numérico:

- Preservar `UA=T`, `TV=D`, inversas enteras y filas canónicas; evitar volver a `Matrix.det` evaluado o un único `decide` gigante.
- Reducir importaciones en la biblioteca pública: datos/instancias/test suites no deberían encarecer a quien solo necesita el teorema SNF. Medir tamaño de cierre de imports y tiempo downstream después de separar.
- Cachear estructura e índices durante generación y ordenar salida de forma determinista. Mantener certificados pequeños por bloques cuando el isomorfismo de la presentación en bloques esté justificado.
- Exponer constructores de presentaciones bien formadas para evitar dimensiones/listas inconsistentes en APIs de bajo nivel, sin alterar los enunciados protegidos.
- Para series de módulos, conservar programas verificables y matrices de spin; el buscador puede ser heurístico, el resultado comprobado debe ser determinista.

## Julia: reducir trabajo sin cambiar el grupo calculado

La eliminación dispersa por unidad ya aprovecha filas cortas y columnas de baja incidencia. Después de reparar exactitud, comparar una cola actualizable de candidatos con `sortperm(length.(rows))` por pasada. Evitar escanear filas muertas y medir fill-in, tamaño máximo de coeficientes y matriz residual, no solo tiempo total.

Reutilizar estructuras de subgrupos/caracteres y órbitas entre grados cuando las claves de caché incluyan grupo/acción/grado pertinentes. El camino TOM ya pasó una comparación con el camino directo en S₄,…,S₈; conservar esa prueba diferencial si se amplía su uso.

Para producir certificados, el coste cuadrático de U densa puede dominar. Explorar operaciones elementales registradas o certificados por bloques con reconstrucción exacta, conservando las transformaciones y la igualdad con A original. No eliminar relaciones «redundantes» sin guardar cómo se transporta el retículo.

El caso p=2 ofrece una optimización matemática: la prueba por apartamentos evita Smith para el bloque superior si se acepta y documenta esa teoría. No sustituir automáticamente el cálculo general de BC por una dimensión de Steinberg: hacen falta el caso r=1 y las multiplicidades/acciones de Y de [M2](03_MATHEMATICS.md).

## Mantenimiento del proyecto

Versionar explícitamente la fuente matemática y distinguir biblioteca, tests, experimentos, datos generados e informes históricos. Añadir al CI el checker del packet REVIEW y un pequeño conjunto de regresiones para estos contraejemplos. Unificar la página de estado y archivar resultados con comandos, hashes y log de salida, como en esta auditoría.

No se recomienda incorporar todo a la vez. Primer conjunto de cambios: exactitud Julia y estado de salida; segundo: límites de confianza; tercero: bugs de formato/dimensiones; cuarto: documentación y benchmarks. Mantener commits independientes y repetir solo las comprobaciones afectadas.
