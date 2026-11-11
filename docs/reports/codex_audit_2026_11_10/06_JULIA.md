# Julia, OSCAR, GAP y resultados experimentales

Repositorio leído: `/Users/juancagc/Groups`, commit `055d1b5ad88ecca508dc074d4667dbd2daac8876`. Entorno real: Julia 1.12.4, OSCAR 1.8.2, GAP 4.16.1. A diferencia del entorno cloud descrito en AGENTS, estas herramientas sí están instaladas en este Mac. No se cambió ningún archivo del repositorio Julia.

## J1 — Alta: overflow silencioso antes de la SNF exacta

`bc/BurnsideC.jl:162` define `Row = Dict{Int,Int}`. En `cokernel_group`, la eliminación por pivote unidad calcula `old - f*v` con enteros de máquina (`:230`). Esa operación puede desbordarse antes de convertir la matriz residual a ZZ.

Contraejemplo reproducido en 64 bits:

```text
A = [[1, 2^32], [2^32, 0]]
det(A) = −2^64
SNF exacta: diag(1, 2^64) ⇒ coker(A) = ℤ/(2^64)
cokernel_group: (Z, (0,0)) ⇒ declara rango libre 1
```

El pivote 1 elimina la segunda fila y el coeficiente `−2^64` se convierte en 0 por overflow. `certify_snf`, que construye ZZ directamente sin esa eliminación, da el resultado correcto. [Probe](probes/julia_boundary_probe.jl), [log](evidence/julia_boundary_probe.log). El mismo probe comparó **500 matrices pequeñas** aleatorias con SNF exacta: todas coinciden. El error depende de magnitud/intermedios, no aparece necesariamente en ejemplos pequeños.

Impacto: la rutina general puede producir un grupo incorrecto con apariencia de éxito. No se encontró un valor publicado concreto afectado; los veinte certificados revisados independientemente son correctos. Los resultados calculados solamente mediante esta rutina necesitan una cota de coeficientes o recomputación exacta antes de una garantía universal.

Corrección recomendada: `BigInt`/ZZ durante toda la eliminación. Alternativa: operaciones comprobadas (`checked_mul`, `checked_sub`, negaciones/abs extremos) y reinicio exacto desde una copia **intacta** de la entrada. Convertir a BigInt después de desbordarse no recupera información. Revisar también `Int(d)` al leer la diagonal (`:263`) y los productos usados para ensamblar factores invariantes: limitan la representación de torsión grande. Mantener índices como Int.

## J2 — Media: el validador imprime fallos pero sale con éxito

`bc/validate.jl` acaba en `summary()` sin `exit` dependiente de `T.bad`. El [probe](probes/julia_validate_exit_probe.jl) carga las definiciones sin activar el despacho principal y pasa deliberadamente una expectativa equivocada para C₃ en grado 2. Imprime `passed: 0 failed: 1`, pero termina normalmente. [Log](evidence/julia_validate_exit_probe.log).

Un pipeline que solo mire el exit status puede aprobar resultados fallidos. Añadir `exit(T.bad == 0 ? 0 : 1)` en el punto de entrada, conservando funciones reutilizables sin salida forzada. El resultado 88/88 de esta revisión se leyó en el log; no se infirió solo de un código 0.

## J3 — Baja: validación del dominio y normalización

El probe obtuvo `bc(C₃,0)=0` y `bc(C₃,−1)=0`; `ab("Z/0")=0`; `ab("(Z/2)^0") != ab("0")`. Conviene rechazar grados negativos, documentar n=0 según [M1](03_MATHEMATICS.md), y rechazar módulo 0 o interpretarlo explícitamente como ℤ. Una multiplicidad cero debería desaparecer de la forma normal. Son entradas límite de API; no prueban que las tablas para grados positivos sean erróneas.

## Validación repetida

- `validate.jl all`: **88/88**. [Log](evidence/julia_validate_all.log).
- `validate_tomlib.jl small`: compara los caminos de subgrupos y tablas de marcas en S₄,…,S₈ y sus resultados BC₂; todos pasan. 27.82 s. [Log](evidence/julia_tom_small.log).
- `gl_verify.jl 5`: dimensión libre 46, torsión `(ℤ/5)^2`; carácter exacto de norma 10. Las ecuaciones de escisión mod 5 tienen rango 92 y aumentado 93: no hay escisión compatible con los generadores. 17.66 s. [Log](evidence/julia_gl5.log).
- `gl_verify.jl 7`: rango libre 159 y torsión `(ℤ/14)^3`; prueba sobre los 2016 elementos de GL₂(F₇), y obstrucciones de escisión tanto mod 2 como mod 7. 17.96 s. [Log](evidence/julia_gl7.log).
- `gl_steinberg_check.jl`: r=3 y r=4 dan dimensiones 8 y 64, con irreducibilidad absoluta reportada por GAP. 21.84 s. [Log](evidence/julia_steinberg.log). Se añadió recomputación independiente de presentaciones/apartamentos, descrita en [05](05_RESEARCH.md).
- Verificación Python de acciones para p=2,3: pasa; [log](evidence/julia_python_action_verify.log).

Las pruebas GL usan los algoritmos del proyecto, OSCAR y GAP: son repetición efectiva, pero no independencia total de implementación. La coincidencia de valores absolutos de caracteres de Brauer sola no identificaría un módulo; los argumentos de apartamentos y las comprobaciones adicionales son piezas distintas.

La eliminación por unidad es matemáticamente válida y la estructura de relaciones coincide con los casos contrastados. La selección por filas cortas y baja incidencia busca reducir fill-in; es razonable. El problema J1 está en el tipo numérico, no en esa transformación algebraica.

## Cobertura pendiente

No se repitieron todas las exploraciones históricas para primos grandes, todos los casos S₉/S₁₀, ni las tablas de caracteres de mayor tamaño. No se ejecutó el archivo Julia preexistente sin subir `gl_vanishing_check.jl`. No hay benchmark previo/posterior porque no se implementó ningún cambio. La afirmación documentada de inducción GL completa tiene el error [M2](03_MATHEMATICS.md), aunque los cálculos del bloque superior sobrevivan.
