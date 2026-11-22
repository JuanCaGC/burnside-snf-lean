# Núcleo Lean, presentaciones y certificados modulares

## Veredicto acotado

No encontré un fallo matemático en los enunciados y pruebas revisados del núcleo. El build oficial y su gate de axiomas pasan. **La auditoría ampliada sí encuentra una dependencia de `sorryAx` en el fixture `RmSorry`, importado por la raíz**: véase [T1](04_TOOLING.md). Los teoremas finales y puentes examinados solo usan los axiomas permitidos. Esto es una evaluación de las definiciones y del alcance, además de la aceptación por Lean, no una garantía sobre toda interpretación posible de nombres y comentarios.

## Núcleo SNF

Lectura de `Core.lean`, `Torsion.lean`, `Checker.lean`:

1. `rowSpan A` es la imagen de `A.vecMulLinear`: son **filas** de relaciones y `n` generadores. La orientación del producto `x ↦ xV` es coherente con `UAV=D`.
2. Multiplicar por `U` unimodular deja el retículo de filas; multiplicar por `V` lo transporta mediante un automorfismo. La equivalencia de cocientes usa exactamente ese transporte.
3. `IsDiagRect` admite matrices rectangulares. `diagEntry` completa con cero las columnas sin fila diagonal: no se pierden generadores libres cuando `n>m`.
4. La imagen de la matriz diagonal es el producto de ideales `(d_j)`; `Int.quotientSpanEquivZMod` maneja signo, cero y unidades. El uso de `natAbs` es correcto.
5. `freeRank` cuenta todos los ceros; `torsionInvariants` elimina `±1` y conserva los módulos de los otros factores. Las equivalencias de `Torsion.lean` reindexan una lista sin duplicados, no alteran el grupo.
6. `UUinv=I` y `VVinv=I` bastan porque son matrices cuadradas sobre ℤ: determinantes multiplicativos implican que el determinante es unidad. No hace falta calcular determinantes grandes dentro del kernel.

**Distinción necesaria:** `Certificate.check` prueba diagonalización, no una forma de Smith canónica. `diag(2,3)` pasa y describe correctamente `Z/2 × Z/3`; `[2,3]` no es una lista de factores invariantes en cadena. `checkSmith` añade divisibilidad; el modo `strict` de comandos añade además no negatividad. La documentación de confianza ya reconoce esto; conviene mantener esa precisión en cualquier tabla.

Prueba nueva [core_edges.lean](probes/core_edges.lean), [log](evidence/core_edges.log): un certificado `0×3` da rango libre 3; uno `3×0` rango 0; una diagonal `[-1,-2,3]` en `3×4` pasa `check`, falla `checkSmith`, tiene rango 1 y factores `[2,3]`.

## Formato disperso y presentaciones

`Sparse/Defs.lean` asigna a una columna la **suma** de coeficientes repetidos. `WF` exige longitud, rango, orden estricto y coeficientes no nulos. `Soundness.lean:321–383` enlaza los cuatro productos dispersos con los densos y luego con `Certificate.sound`; no sustituye comprobaciones por una evaluación nativa confiada.

La separación `UA=T`, `TV=D` es una optimización correcta: `T` también tiene forma validada y las dos igualdades implican `UAV=D`. El árbol Braun reduce accesos a filas; su semántica está probada contra `getD`. La cola de `addRowF` en combustible cero conserva la interpretación aditiva, aunque ya no prometa representación canónica; no se encontró un hueco de soundness por ese caso.

Los probes rechazan duplicados, columnas desordenadas, fuera de rango y ceros explícitos. También verifican que la interpretación suma duplicados. `toMat` denso completa con cero; por ello la ausencia de `WF` en una API de bajo nivel no prueba que una lista tenga la forma anunciada. Las instancias y comandos añaden esas obligaciones.

`Presentation.lean` y `PresentedLattice.lean` prueban que normalizar, quitar ceros y quitar duplicados preserva el retículo. `PresentedGroup m n rows` permite técnicamente `m ≠ rows.length`, o columnas fuera de rango: el teorema genérico habla de la matriz truncada definida, no de todas las filas de una lista arbitraria. `BCModel` fija `m=rows.length`, y los puentes tienen las hipótesis adecuadas. Mejorar ergonomía con un constructor de presentación bien formada sería útil, sin cambiar los enunciados protegidos.

## Certificados modulares

Revisados `Modular/{Action,Perm,Reduction,Chain,Norton,NortonMat,NortonChain}.lean` y las instancias de irreducibilidad para p=2 y p=3.

- `Action`: `RP=XR` preserva el retículo. Se comprueban ambas acciones inversas al construir un automorfismo. La composición sigue convención de vectores fila y por ello invierte el orden de composición de aplicaciones; está expresado en el enunciado.
- `Reduction`: `RQ=0`, `SQ=I`, `I−QS=ZR` dan núcleo exactamente igual al espacio de relaciones y una aplicación sobreyectiva. Es una prueba efectiva del cociente sobre el cuerpo. El enlace abstracto con un tensor producto no está formalizado; el encabezado lo advierte.
- `Chain`: la triangularidad superior por bloques implica invariancia, y una inversa derecha de `T` garantiza las dimensiones anunciadas. Una cadena invariante sola no prueba semisimplicidad ni escisión.
- `Norton`: la línea del núcleo y la generación por órbitas en el módulo y su dual fuerzan irreducibilidad. La restricción a un subespacio estable inyectiva es sobreyectiva por dimensión finita; eso justifica el paso clave a `range a`.
- `NortonMat`: el elemento de prueba es un programa en el álgebra generada, no una matriz arbitraria. Las identidades de `C,C'` certifican los núcleos; las inversas de las matrices de spin certifican generación. Índices de programa ausentes retornan cero, que permanece en el álgebra: no crean una prueba falsa por referencias inválidas.
- `NortonChain` permite una matriz `T` no invertible en el lema genérico de maximalidad: el enunciado sigue siendo correcto, aunque los dos extremos podrían coincidir. Las instancias tienen inversas/dimensiones independientes; hay que usar ambas piezas para llamarlo una serie de composición estricta.

**Límite real:** Lean comprueba las matrices de acción, reducción, factores y entrelazadores concretos. No identifica de forma general el `R` generado por Python con una definición abstracta de `B_n(F_p^r)`, ni demuestra aquí que las matrices originales generen todo GL. No llamar a las identidades de matrices una clasificación formal completa de todos esos módulos.

No cambiaría estos enunciados durante una optimización. Priorizaría mejorar entradas, cobertura de auditoría y dependencias de importación, conservando el checker y sus lemas de soundness.
