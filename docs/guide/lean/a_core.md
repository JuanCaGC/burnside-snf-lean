# Familia (a) — Teoría central: `Core`, `Torsion`, `Checker`

> Guía en español; identificadores, rutas y código en inglés. Todos los números `archivo:línea` se leyeron en el código
> de la rama `claude/fervent-edison-6xfg1x` (sobre `master` = `8321a1f`). Lo que no pude comprobar está marcado `NO VERIFICADO`.
> Volver al mapa general: [README.md](README.md).

Estos tres archivos son **el corazón matemático** del proyecto y los que debes poder reconstruir en la pizarra.
Todo lo demás (instancias, `BC/*`, `Roadmap/*`) solo los *usa*. Dependencias: `Core` ← `Torsion` ← `Checker`
(`Torsion.lean:1` importa `SNFCert.Core`; `Checker.lean:1` importa `SNFCert.Torsion`).

Convención que hay que tener siempre presente (`Core.lean:5-8`): las **filas** de `A : Matrix (Fin m) (Fin n) ℤ` son las
relaciones entre `n` generadores; el grupo es `Coker A = ℤⁿ / rowSpan A`. No hay transposición en Lean
(en Julia/OSCAR el mismo grupo es `coker(Aᵀ)`).

---

## `SNFCert/Core.lean` (164 líneas) — Teorema 1

### Qué define
| declaración | línea | significado |
|---|---|---|
| `rowSpan A` | `Core.lean:26` | `LinearMap.range A.vecMulLinear` = combinaciones enteras de las filas de `A`, subgrupo de `ℤⁿ` |
| `Coker A` | `Core.lean:30` | `(Fin n → ℤ) ⧸ rowSpan A`: el grupo con `n` generadores y una relación por fila |
| `IsDiagRect D` | `Core.lean:35` | `∀ i j, i.val = j.val ∨ D i j = 0` (diagonal "rectangular"; escrito con `∨` para ser decidible) |
| `diagEntry D j` | `Core.lean:44` | `D j j` si `j < m`, y `0` si no (generadores sin fila son libres) |
| `freeRank d` | `Core.lean:48` | nº de índices con `d j = 0` |
| `torsionInvariants d` | `Core.lean:51` | lista de los `|d j|` con `|d j| > 1`, en orden de índice |

### Teoremas principales (nombres exactos)
* `SNFCert.cokerEquivPiZMod` (`Core.lean:142`, `noncomputable def`) y `SNFCert.coker_equiv_pi_zmod` (`Core.lean:157`, la versión `Nonempty`):
  si `U * A * V = D`, `IsUnit U.det`, `IsUnit V.det`, `IsDiagRect D`, entonces `Coker A ≃+ Π j, ZMod (diagEntry D j).natAbs`.
  **Esta es la declaración que CLAUDE.md prohíbe cambiar** (regla 2).
* Lemas de apoyo: `rowSpan_mul_left` (`:57`), `rowSpan_mul_right` (`:69`), `vecMulEquiv` (`:80`), `vecMul_diag` (`:94`), `rowSpan_diag` (`:112`).

### Idea de la prueba (5 líneas)
1. Multiplicar por la izquierda por `U` unimodular no cambia el span de filas (`rowSpan_mul_left`, usa `Matrix.nonsing_inv_mul`).
2. `rowSpan (B*Q) = (rowSpan B).map (x ↦ x ᵥ* Q)` (`rowSpan_mul_right`).
3. `x ↦ x ᵥ* V` es un automorfismo lineal de `ℤⁿ` porque `V` es unimodular (`vecMulEquiv`, inversa `V⁻¹`); así que
   `Submodule.Quotient.equiv` transporta `Coker A` a `ℤⁿ / (rowSpan A).map V`, y ese submódulo es `rowSpan D` (`hmap`, líneas 143-148; el `trans` final, 149-155).
4. Para `D` diagonal rectangular, `(x ᵥ* D)_j = x_j · d_j` (o `0` pasada la última fila), luego `rowSpan D = Π_j (d_j)` (`vecMul_diag`, `rowSpan_diag`;
   **aquí está el único sitio donde importa `m ≠ n`**).
5. `Submodule.quotientPi` + `Int.quotientSpanEquivZMod` dan `Π_j ZMod |d_j|` (con `ZMod 0 = ℤ`).

### `REVIEW:` que debes verificar tú personalmente
No hay docstrings `REVIEW:` en `Core.lean`, pero **los enunciados son tuyos** (CLAUDE.md). Revisa especialmente:
* que `rowSpan` use **filas** (`vecMulLinear`), y que `Coker` sea el cociente de `Fin n → ℤ` (no `Fin m → ℤ`);
* que `IsDiagRect` no exige nada sobre las entradas diagonales (puede ser `0`, `1`, negativa);
* que `diagEntry` rellena con `0` cuando `n > m` (generadores libres) — el test `c02` de `NegativeTests` lo ejercita.

### Qué NO debe creer un lector
* Que `Coker A` sea `BC_n(G)`: este archivo no dice nada de eso (lo declara `Core.lean:13-15`).
* Que `torsionInvariants` sean los **factores invariantes** de Smith: lo son solo si `D` cumple la cadena de divisibilidad
  (p. ej. `diag(2,3)` da `[2,3]`, no `[6]`); `check` **no** exige la cadena (hallazgo C5-F5, `docs/reports/C5_audit.md`). `checkSmith` sí la comprueba.

---

## `SNFCert/Torsion.lean` (163 líneas) — Teorema 2

### Qué hace
Solo **contabilidad de índices** (el propio archivo lo dice en `Torsion.lean:3-8`): separar `Π_j ZMod |d_j|` en parte libre y parte de torsión.

### Declaraciones clave
| declaración | línea | papel |
|---|---|---|
| `addPiCongrLeft'` | `Torsion.lean:19` | reindexar un producto dependiente |
| `addPiSubtypeProd` | `:24` | partir `Π i, P i` por un predicado (`d j = 0` o no) |
| `addPiDropTrivial` | `:30` | quitar los factores triviales (`ZMod 1`) |
| `zmodZeroEquiv` | `:47` | `ZMod 0 ≃+ ℤ` |
| `filterEquiv`, `filterEquiv_val` | `:54`, `:71` | `{j // P j} ≃ Fin (cardinal del filtro)` |
| `freePart`, `torsionPartIdx`, `torsionPartFin` | `:85`, `:91`, `:123` | las dos mitades, reindexadas |
| `torsionInvariants_length`, `torsionInvariants_get` | `:107`, `:116` | conectan la lista `torsionInvariants` con los índices |
| `piZModEquivFreeTorsion` | `:134` | `Π j, ZMod |d j| ≃+ (Fin freeRank → ℤ) × Π i, ZMod (torsionInvariants.get i)` |
| **`cokerEquivFreeTorsion`** | `Torsion.lean:145` | **Teorema 2** (def) |
| **`coker_equiv_free_prod_torsion`** | `Torsion.lean:154` | **Teorema 2** (`Nonempty`; no cambiar el enunciado) |

### Idea de la prueba
`cokerEquivFreeTorsion = (cokerEquivPiZMod …).trans (piZModEquivFreeTorsion …)` (`Torsion.lean:152`): composición del Teorema 1 con la
reindexación. Los ceros dan factores `ℤ` (`ZMod 0 = ℤ`), los `|d|=1` se descartan, el resto se reindexa por `Fin (torsionInvariants d).length`.

### Qué revisar / no creer
* Revisar el enunciado de `Torsion.lean:154-161`: grupo `(Fin (freeRank …) → ℤ) × Π i, ZMod (torsionInvariants …).get i`.
* No creer que el orden de `torsionInvariants` signifique algo canónico: es orden de índice.

---

## `SNFCert/Checker.lean` (97 líneas) — comprobador denso y solidez

### Declaraciones clave
| declaración | línea | significado |
|---|---|---|
| `toMat m n L` | `Checker.lean:22` | **glue confiable**: entrada `(i,j)` = `L[i][j]`, `0` si está fuera de rango (`(L.getD i []).getD j 0`) |
| `WF m n L : Bool` | `:26` | `L` tiene exactamente `m` filas de longitud `n` |
| `toMat_apply` | `:30` | spec de `toMat` (la entrada existente es `L[i][j]`) |
| `WF.getElem` | `:36` | con `WF`, toda entrada existe |
| `structure Certificate m n` | `:48` | `A U V D Uinv Vinv` como `Matrix` |
| **`Certificate.check`** | `:57` | `decide (U*A*V=D) && decide (U*Uinv=1) && decide (V*Vinv=1) && decide (IsDiagRect D)` |
| `IsChain`, `Certificate.checkSmith` | `:62`, `:68` | cadena de divisibilidad; chequeo extra (no necesario para solidez) |
| `Certificate.check_spec` | `:77` | `check = true` ⟹ `IsUnit U.det ∧ IsUnit V.det ∧ U*A*V = D ∧ IsDiagRect D` |
| `Certificate.cokerEquiv` | `:84` | el isomorfismo explícito |
| **`Certificate.sound`** | `:91` | `check = true → Nonempty (Coker A ≃+ ℤ^freeRank × Π ℤ/…)` |

### Idea de la prueba
`check_spec` desempaqueta el `Bool` con `decide_eq_true_eq`; la unimodularidad sale de la **inversa por la derecha**
`U * Uinv = 1` con `Matrix.isUnit_det_of_right_inverse` (Mathlib). Se usa inversa y no `Matrix.det` porque `det` es una suma de Leibniz
(no evaluable ni a 7×7: ver `NOTES.md`, "Design findings"). Luego `sound` aplica el Teorema 2.

### Qué debes verificar tú
* `Certificate.check` hace *exactamente* esas cuatro comprobaciones (C5 lo demostró: `NegativeTests.check_eq_true_iff`, `NegativeTests.lean:58`).
* `toMat` es la interpretación de los datos: **entradas fuera de rango se vuelven `0` en silencio** (`Checker.lean:22-23`). Eso es lo que
  hace necesario `WF` (probado para los datos reales en `S3_wf`, `S4_wf`, `C2S3_wf`).

### Qué NO debe creer un lector
* Que `toMat_apply` / `WF.getElem` se usen en otros teoremas: C5-F3 observó que no se usan (solo documentan).
* Que la solidez demuestre algo sobre *de dónde viene* `A`.

---

## Resumen de confianza de la familia (a)
Confiable: núcleo de Lean + Mathlib, **los enunciados** de `coker_equiv_pi_zmod`, `coker_equiv_free_prod_torsion`, `Certificate.check`,
`Certificate.sound`, y la definición de `toMat`. No confiable (y no hace falta): cualquier productor de datos.
Axiomas: `propext, Classical.choice, Quot.sound` (`Axioms.lean:13-18`; ver [trust_map.md](trust_map.md)).
