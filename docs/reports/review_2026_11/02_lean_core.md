# 02 — Núcleo Lean: teoría y verificador

Archivos leídos completos por el revisor principal: `SNFCert/Core.lean`, `SNFCert/Torsion.lean`,
`SNFCert/Checker.lean`, `SNFCert/Sparse/Defs.lean`, `SNFCert/Sparse/Soundness.lean` (commit `96bc293`).
Método: lectura de los enunciados y de las definiciones de las que dependen, buscando (a) hipótesis que se puedan
satisfacer de forma vacía, (b) casos frontera (`m = 0`, `n = 0`, `m ≠ n`, entradas negativas, ceros, unidades),
(c) diferencias entre lo que el enunciado dice y lo que el README/TRUST anuncian. No se ejecutó ningún experimento
nuevo de Lean para esta parte; el CI de `01_baseline.md` confirma que todo compila con los tres axiomas estándar.

## Veredicto
**Correcto.** No encontré ningún enunciado falso, vacío o distinto de lo anunciado en el núcleo. Las observaciones
de abajo son informativas o de gravedad baja.

## Qué dice cada pieza y por qué es correcta

| pieza | enunciado (en palabras) | comentario |
|---|---|---|
| `rowSpan A`, `Coker A` | `ℤⁿ / (subgrupo generado por las filas de A)` | es la convención de filas (generadores = columnas, relaciones = filas), la misma que usa Julia. |
| `IsDiagRect D`, `diagEntry D` | `D i j = 0` si `i ≠ j` (como naturales); `diagEntry D j = D j j` si `j < m`, y `0` si `j ≥ m` | el caso `n > m` añade columnas libres (entrada `0` ⇒ factor `ℤ/0 = ℤ`); el caso `m > n` añade filas nulas, que no cambian el conúcleo. Correcto. |
| **Teorema 1** (`cokerEquivPiZMod`) | si `U·A·V = D`, `U`, `V` unimodulares y `D` diagonal rectangular, entonces `Coker A ≃+ Π_j ℤ/(diagEntry D j)` | `ZMod` usa `natAbs`, así que el signo de `dᵢ` no importa; `ZMod 0 = ℤ` y `ZMod 1 = 0` hacen que la fórmula sea correcta sin casos especiales. |
| **Teorema 2** (`cokerEquivFreeTorsion`) | lo anterior reagrupado como `ℤ^freeRank × Π ℤ/dᵢ` sobre los `dᵢ ∉ {0, ±1}` | `freeRank` cuenta los ceros (incluidas las columnas `j ≥ m`), `torsionInvariants` filtra `natAbs ≥ 2`. Correcto. |
| `Certificate.check` / `sound` | comprobación booleana de `U·A·V = D`, `U·Uinv = 1`, `V·Vinv = 1`, forma, y `D` diagonal ⇒ Teorema 2 para `toMat A` | basta la inversa **a derecha** entera: `Matrix.isUnit_det_of_right_inverse`. No se evalúa ningún determinante. |
| `SparseCertificate.check` / `sound` | lo mismo con filas dispersas `List (ℕ × ℤ)`; `D` se **construye** con `diagS m d`, de modo que es diagonal por construcción | `check_toCertificate` reduce el caso disperso al denso mediante `toMat_mulS` (que necesita `WF` del factor izquierdo: columnas dentro de rango), `toMat_idS`, `isDiagRect_toMat_diagS`. |
| `sound_of_invariants` | si además `freeRank = 0` y `torsionInvariants = L`, entonces `Coker ≃+ Π ℤ/Lᵢ` | las dos hipótesis extra se descargan por `decide +kernel` sobre la lista `d`; no hay forma de «elegir» `L`. |

### ¿Puede un certificado falso pasar?
* Matriz equivocada: el teorema habla de `toMat m n c.A`, es decir, de la `A` del certificado. Que esa `A` sea la
  matriz de relaciones de `BC_n(G)` **no** lo decide esta capa (lo deciden `#bc_cert`/`BCModel` y `bridge_general`).
* Forma equivocada: `checkShape` exige `WF` de las seis matrices con las dimensiones correctas y
  `d.length = min m n`. Una fila de más o una columna fuera de rango hace `check = false`.
* Entradas repetidas en una fila dispersa: la semántica de `toMat` es «la **suma** de los valores guardados en la
  columna `j`» (`SparseMat.toMat_apply`), y `WF` exige además columnas estrictamente crecientes, de modo que en un
  certificado aceptado cada columna aparece a lo sumo una vez. No hay ambigüedad explotable.
* `U` o `V` no invertibles: se exige `U·Uinv = 1` y `V·Vinv = 1` sobre ℤ.

## Observaciones

| ID | gravedad | dónde | qué |
|---|---|---|---|
| L1 | informativa | `Sparse/Soundness.lean` (`check`) | `check` **no** exige la cadena de divisibilidad `d₁ ∣ d₂ ∣ …`. El teorema sigue siendo verdadero (el conúcleo es `Π ℤ/dᵢ` para la diagonal que sea), pero la lista de torsión que imprime un comando es «la diagonal del certificado», no necesariamente los factores invariantes canónicos. Dos certificados válidos de la misma matriz pueden dar listas distintas e isomorfas (p. ej. `[6]` y `[2, 3]`). `Checker.lean` tiene `checkSmith`/`IsChain` aparte. **Corrección (11 nov):** esto ya está resuelto y documentado: `#snf_cert … strict` comprueba la cadena y `TRUST.md:81–82, 94` lo explica; la recomendación que había aquí sobraba (ver `10_comparacion_codex.md`). |
| L2 | informativa | `Core.lean` | Los enunciados son `Nonempty (… ≃+ …)` o equivalencias construidas con `Classical`; no se exporta un isomorfismo calculable. Es lo esperado para un certificado de clase de isomorfismo, y explica por qué aparece `Classical.choice`. |
| L3 | baja | `Checker.lean` / `Sparse/Soundness.lean` | Hay dos verificadores (denso y disperso) con dos familias de teoremas (`Instances*` y `Sparse*`). Los densos están congelados por la regla 2 de `CLAUDE.md`; aun así, los resultados densos de S₃/S₄/C₂×S₃ se podrían derivar del disperso (`toCertificate`) para no mantener dos pruebas. No es un problema de corrección. |
| L4 | baja | `Core.lean` frente a `Roadmap/` | Los teoremas del núcleo se enuncian con `≃+` (grupos aditivos) y los de R7 con `≃ₗ[ℤ]`; `rowSpan` ya es un `Submodule ℤ`, así que la diferencia es solo de presentación (`.toAddEquiv`). Enunciar todo como `≃ₗ[ℤ]` sería más uniforme, pero toca enunciados congelados: no antes de la entrega. |

## Lo que no revisé aquí
* Las pruebas línea a línea de `Sparse/Soundness.lean` (≈ 400 líneas): el núcleo de Lean las acepta, y lo que
  importa para la confianza son los enunciados, que sí leí.
* Los comandos (`#snf_cert`, `#bc_cert`, `#bc_auto`): ver `04_commands_trust.md`.
