# 08 — Rendimiento, escalabilidad y estructura del lado Lean (revisor E)

Fecha: 2026-11-11. Rama revisada: `codex/review-statements-2026-11-11` (commit `b1e9e05`).
Revisor: E (rendimiento / escalabilidad / estructura). No se ejecutó Lean ni `lake` (regla de la revisión).

## 1. Resumen

- No encontré ningún hallazgo crítico ni alto: nada de lo revisado compromete la corrección ni impide
  construir el proyecto. Todos los hallazgos son de coste (tiempo, memoria, mantenimiento).
- El coste del build por defecto (≈ 235 s de reloj / 721 CPU-s / 3,95 GB privados en la caja de 4 núcleos, R1;
  190 s en el Mac, informe Dp) está dominado por **el cálculo de `BC_2` desde la definición dentro del kernel**
  (A₅: 791 CPU-s; S₄ y C₂×S₃: se calculan dos veces, por la ruta antigua `Stage/*` y la nueva `StageF/*`),
  no por la comprobación de certificados SNF, que es barata (S₆ 591×259: 11,6 s de kernel).
- El segundo coste es **elaborar y serializar literales grandes**: los `.olean` de datos pesan 80–110× su fuente
  (`BCModelA5` 45,5 MB, `StageF/A5/CoverLits` 31,4 MB) y para S₆ elaborar los datos (41 s) cuesta más que
  comprobarlos (11,6 s).
- El límite real de escala del comprobador disperso no es el tamaño de `A` sino **la densidad de `U`, `V`**:
  D₃₁ (240×240, U/V densos) cuesta 51 s de kernel y ≈ 6 GB privados, frente a S₆ (591×259, U disperso) 11,6 s.
- Las tres mejoras que recomiendo antes del 2 de diciembre son de riesgo bajo y no tocan enunciados:
  (1) quitar `import Mathlib` de los módulos de datos generados, (2) dejar de calcular S₄/C₂×S₃ dos veces
  (sacar `StageF.S4`/`StageF.C2xS3` y `Modular.All` del objetivo por defecto), (3) sustituir `List.getD` por un
  árbol de Braun en `coverPtr`. Detalle y ranking en la sección 5.
- El objetivo de 6 GB para A₅ no se cumple (R9: `Base` 9,28 GB, `SubStep` ≈ 7,7 GB privados); las dos causas
  están localizadas (un `tab_eq` en una pieza y una ordenación por inserción en un único teorema).

## 2. Qué revisé y cómo

- Lectura completa de: `lakefile.toml`, `SNFCert.lean`, `SNFCert/Sparse/Defs.lean`, `SNFCert/Sparse/Soundness.lean`,
  `SNFCert/BC/Fast.lean`, `SNFCert/Cert/Cmd.lean` (líneas 1–200), `scripts/ci.sh`; lectura por muestreo de los
  módulos generados `SNFCert/BC/StageF/A5/*`, `SNFCert/BC/Stage/S4Parts/*`, `SNFCert/Data/**`.
- Informes ya registrados (los cito como fuente de cada medida, no las reproduje):
  `docs/reports/R1_lean_perf.md` (nube, 4 núcleos, 15 GB), `docs/reports/R9_a5_fast.md` (Mac 24 GB, con swap: fiables
  los CPU-s, no el reloj), `docs/reports/C1_fast_checker.md` (nube), informes C7, L3/L4 y Dp;
  `/Users/juancagc/Groups/bc/REPORT.md` (solo lectura).
- Inventario con un script Python propio (fuera del repo, en el scratchpad `E/inv.py`): tamaños de fuente, líneas,
  `.olean`/`.ilean` en `.lake/build`, heurística de cabecera para "generado".
- Tiempos de CI: registro `ci_review.log` de la ejecución completa de hoy (árbol caliente, Mac 24 GB / 10 núcleos).
- Confianza: uso "reproducido" solo para lo que medí yo (tamaños, recuentos, grafo de imports); "leído" para lo que
  se deduce del código o de una medida registrada por otro; "sospecha" para estimaciones.

### Inventario (pregunta 1)

Totales (reproducido): 264 ficheros `.lean` versionados, 5,45 MB, 86 828 líneas. Generados: 126 ficheros,
4,47 MB, 67 135 líneas (77 % de las líneas, 82 % de los bytes). Escritos a mano: 138 ficheros, 0,98 MB,
19 693 líneas. `.olean` totales 252,7 MB, `.ilean` 10,7 MB; `.lake/build` 1,5 GB; `.lake/packages` 7,2 GB.
Datos: `certs/` 5,6 MB (`s6_n2.txt` 2,2 MB, `dp/` 1,6 MB, `bc_model_s4_n2.txt` 1,4 MB), `data/` 716 KB,
`.git` 16 MB.

| directorio | ficheros | fuente | `.olean` | naturaleza del coste |
|---|---:|---:|---:|---|
| `SNFCert/BC/StageF` (A5, S4, C2xS3) | 64 | 1,98 MB / 29 872 líneas | 92,8 MB | kernel (`decide +kernel`) + literales |
| `SNFCert/Data/Sparse` | 11 | 1,05 MB / 20 576 líneas | 80,9 MB | elaboración + serialización de literales |
| `SNFCert/BC/Stage` (ruta antigua) | 8 | 0,50 MB | 18,3 MB | kernel + literales |
| `SNFCert/Roadmap` | 29 | 415 KB / 8 448 líneas | 15,2 MB | pruebas ordinarias (elaborador) |
| `SNFCert/Data` (denso) | 3 | 100 KB | 15,0 MB | literales |
| `SNFCert/BC` (a mano) | 24 | 192 KB | — | pruebas ordinarias |
| `experiments/hexprobe`, `experiments/R8` | 37 | 706 KB | no se compilan | — |

Módulos más pesados (tiempos: fuente indicada; tamaños: reproducido):

| módulo | fuente | `.olean` | tiempo registrado | memoria registrada | tipo de coste |
|---|---:|---:|---|---|---|
| `StageF/A5/SubStep` | — | — | 150 CPU-s (R9) | ≈ 7,7 GB priv. (R9) | kernel: ordenación por inserción en un teorema |
| `StageF/A5/B0..B6` (7 módulos) | 87–90 KB c/u | — | 197,9 CPU-s en total (R9) | — | kernel: 209 teoremas de trozo |
| `StageF/A5/CovP0..2` | — | — | 118 CPU-s (R9) | — | kernel: `coverPtr` (E1) |
| `StageF/A5/Base` | — | 5,0 MB | 45 s; 36,8 CPU-s sobre el suelo (R9) | 9,28 GB priv. (R9) | kernel: `tab_eq` con `Perm (Fin 5)` |
| `StageF/A5/CoverLits` | 284 KB | 31,4 MB | — | — | literales |
| `Data/Sparse/BCModelA5` | 573 KB | 45,5 MB | — | — | literales |
| `Data/Sparse/S6` | 210 KB | 14,6 MB | 41 s (R1) | — | literales (elaboración > kernel) |
| `Stage/S4Parts/Lits` | 353 KB | 13,2 MB | 62 s, de ellos 36 s escribir `.ilean` (R1) | — | literales |
| `Stage.S4` (partes) | — | — | 136 s reloj, 283 CPU-s (R1) | 3,76 GB priv. (R1) | kernel |
| `SparseInstances` | — | — | 36,5 s (R1) | — | kernel |
| `Data.C2S3` / `Data.Snf` | — | 8,3 / 5,8 MB | 22,4 / 18,5 s (R1) | — | literales densos |

Suelo por módulo: importar Mathlib cuesta ≈ 8–10 CPU-s y ≈ 5,5–7 GB de RSS que son páginas mapeadas del `.olean`
de Mathlib (compartidas, no privadas; análisis de R1, que considero correcto).

## 3. Hallazgos

| ID | severidad | dónde | resumen | confianza |
|---|---|---|---|---|
| E1 | media | `SNFCert/BC/Fast.lean` (`coverPtr`) | búsqueda por puntero con `List.getD`: cuadrática; 94 CPU-s en A₅, inviable en S₅ | leído |
| E2 | media | `SNFCert.lean`, `SNFCert/BC/Stage/*`, `SNFCert/BC/StageF/{S4,C2xS3}/*` | S₄ y C₂×S₃ se calculan dos veces en el build por defecto (≈ 385 CPU-s que no alimentan ningún teorema final) | leído (imports), medida de R9 |
| E3 | media | `SNFCert/Data/**`, `SNFCert/Lib/Data/BCModelC3.lean`, exportadores | los módulos de datos generados hacen `import Mathlib` sin usarlo | leído |
| E4 | media | `SNFCert/BC/StageF/A5/Base.lean` (`tab_eq`), `SubStep.lean` | dos teoremas de una pieza impiden el objetivo de 6 GB (9,28 y ≈ 7,7 GB privados) | leído (R9) |
| E5 | media | `SNFCert/Sparse/Defs.lean` (`vecMulS`, `addRow`) | producto fila×matriz como plegado derecho de mezclas: O(k·L) por fila; explica el ≈ p⁵ de D_p | leído |
| E6 | media | `SNFCert/Data/Sparse/*`, `StageF/*/CoverLits`, `SubLits` | literales `List (List (Nat × Int))`: `.olean` 80–110× la fuente; elaborar cuesta más que comprobar | reproducido (tamaños), leído (tiempos) |
| E7 | baja | `scripts/ci.sh` | la puerta de axiomas re-elabora `Axioms.lean` (64 s) ya construido; la prueba de reconstrucción por datos tarda 186 s | leído (log) |
| E8 | baja | `SNFCert/Cert/Cmd.lean` | `snfCert.verbose` duplica el trabajo de kernel; `target` se evalúa entrada a entrada | leído |
| E9 | baja | `SNFCert.lean`, `SNFCert/Modular`, `Spike`, `Toy`, `experiments/` | material de investigación en el objetivo por defecto y ≈ 0,7 MB de fuentes que no se compilan | reproducido (inventario) |
| E10 | baja | `SNFCert/BC/Fast.lean` (`relCM`/`colOf`) | `idxOf` lineal sobre todos los símbolos en cada entrada de (C) | leído |
| E11 | baja | `SNFCert/Checker.lean` vs `SNFCert/Sparse/*` | dos comprobadores; el disperso se reduce al denso (correcto), pero los datos densos siguen en el build | leído |

### E1 — `coverPtr` recorre la lista final con `List.getD` (media)

- **Dónde:** `SNFCert/BC/Fast.lean`, definición `coverPtr` (y su uso en `GroupOK`); teoremas `gok_g` en
  `SNFCert/BC/StageF/A5/CovP0.lean`…`CovP2.lean`.
- **Qué y por qué:** para probar que cada fila bruta de (C) aparece en la lista final sin duplicados, cada fila lleva
  un puntero `p` y se comprueba `R.getD p [] == r`. `R` es una `List`, así que cada acceso camina `p` celdas en el
  kernel. Para A₅ son ≈ 12 727 filas brutas × puntero medio ≈ 1 470 ≈ 18,7 M pasos de lista solo en el acceso
  (la comparación de la fila es pequeña). El coste es (filas brutas) × (filas finales): crece ≈ ×40 de A₅ a S₅
  (84 840 × 15 040 / 2).
- **Evidencia:** R9: `CovP*` = 118 CPU-s, 94 sobre el suelo de imports, de 791 CPU-s de A₅. Código:
  ```lean
  def coverPtr (R : List SparseRow) : List SparseRow → List ℕ → Bool
    | [], [] => true
    | r :: rs, p :: ps => !r.isEmpty && (R.getD p [] == r) && coverPtr R rs ps
    | _, _ => false
  ```
- **Cómo arreglarlo:** construir una vez un árbol de Braun con `R` (el proyecto ya tiene `RowTree`, `ofList`, `get`
  y el lema `RowTree.get_ofList` en `SNFCert/Sparse/Defs.lean`; hace falta la versión para `SparseRow` o hacerlo
  polimórfico) y usar `tree.get p`. El lema de corrección de `coverPtr` solo usa "`R.getD p [] = r` y `r ≠ []`
  implica `r ∈ R`", que se conserva vía `get_ofList`. ≈ 20–40 líneas más regenerar nada (los punteros no cambian).
  Ganancia esperada: de ≈ 94 CPU-s a pocos segundos (log₂ 2939 ≈ 12 pasos por acceso en vez de ≈ 1 470).
- **Confianza:** leído. El reparto exacto acceso/comparación dentro de los 94 CPU-s no está medido; ver experimento X2.

### E2 — S₄ y C₂×S₃ se calculan dos veces (media)

- **Dónde:** `SNFCert.lean` (imports de `SNFCert.BC.StageF.S4.Glue` y `SNFCert.BC.StageF.C2xS3.Glue`);
  `SNFCert/BC/Stage/S4.lean`, `Stage/S4Parts/*`, `Stage/C2xS3.lean` (ruta antigua); `SNFCert/BC/BC2S4.lean`,
  `BC2C2S3.lean`, `NegativeTestsC10.lean` (consumidores de la ruta antigua).
- **Qué y por qué:** los teoremas finales de S₄ y C₂×S₃ dependen de la ruta antigua `Stage/*`. La ruta rápida
  `StageF/S4` (21 módulos) y `StageF/C2xS3` (17 módulos) también está en el objetivo por defecto, pero su
  `rows_mem` solo lo consumen la raíz y `SNFCert/Axioms.lean`. Se paga por tanto el cálculo dos veces y, además, se
  paga la versión lenta para el teorema que importa.
- **Evidencia:** R9: `StageF/S4` 220 CPU-s y `StageF/C2xS3` 165 CPU-s en total (incluido el suelo de imports);
  S₄ antiguo 192,7 CPU-s sobre el suelo frente a 52,7 con la ruta rápida v2. Grafo de imports: búsqueda de
  `StageF.S4`/`StageF.C2xS3` en todo `SNFCert/` (ver sección de verificación al final de este hallazgo).
- **Cómo arreglarlo (dos opciones):**
  (a) barata: quitar esos dos imports de la raíz y de `Axioms.lean`, dejando `StageF.S4`/`C2xS3` en una librería no
  por defecto (como `SNFCertResearch`); ahorra ≈ 385 CPU-s del build por defecto, cero riesgo matemático;
  (b) mejor: portar `BC2S4`/`BC2C2S3` a `StageF` (igual que `BC2A5`) y retirar `Stage/*` (0,50 MB de fuente,
  18,3 MB de `.olean`, ≈ 280 CPU-s de S₄ antiguo). Requiere que `NegativeTestsC10` deje de usar la ruta antigua.
- **Confianza:** leído.

### E3 — `import Mathlib` innecesario en los datos generados (media)

- **Dónde:** los 14 ficheros de `SNFCert/Data/**` y `SNFCert/Lib/Data/BCModelC3.lean`; origen en
  `scripts/export_snf*.py` (línea de cabecera).
- **Qué y por qué:** estos módulos solo definen literales `Nat`, `List (List (Nat × Int))` con
  `Int.ofNat k` / `Int.negSucc k` y `set_option maxHeartbeats 0`. Nada de eso necesita Mathlib. Cada módulo paga
  el suelo de import (≈ 8–10 CPU-s, R1) y mapea ≈ 5,5–7 GB de `.olean` de Mathlib. Además impide compilarlos en
  paralelo con poca memoria en la caja de 4 núcleos.
- **Evidencia:** cabeceras de los ficheros (ver verificación en 3.bis). Suelo de import: R1.
- **Cómo arreglarlo:** el exportador emite el fichero sin `import` (solo `Init`, implícito) o con el import mínimo
  que necesite la notación usada. Los módulos consumidores ya importan Mathlib por su cuenta o deben añadirlo.
  Ganancia esperada: ≈ 15 módulos × 8–10 CPU-s ≈ 120–150 CPU-s de build frío y varios GB de RSS simultáneo menos.
  Riesgo: que algún fichero use notación de Mathlib (`ℤ`, `ℕ`) o que un consumidor dependa del import transitivo;
  ambos fallan en compilación, nunca en silencio. Ver experimento X1.
- **Confianza:** leído; la ganancia es una estimación a partir del suelo de R1, no una medida.

### E4 — Dos teoremas de una pieza impiden el objetivo de 6 GB en A₅ (media)

- **Dónde:** `SNFCert/BC/StageF/A5/Base.lean` (`tab_eq : a5E.tab = T`, probado con
  `GTab.ext' (by decide +kernel) (by decide +kernel)`) y `SNFCert/BC/StageF/A5/SubStep.lean` (`step1..3`).
- **Qué y por qué:** `tab_eq` evalúa en el kernel 60×60 productos de `Equiv.Perm (Fin 5)` de Mathlib más un `idxOf`
  por producto, en un único término: 9,28 GB privados (R9). `SubStep` ordena por inserción la lista de subgrupos en
  un único teorema: 150 CPU-s y ≈ 7,7 GB. El coste del kernel crece con el tamaño de un único teorema (R1, O1:
  una pieza es 2× más lenta y 5–6 GB frente a 1,8 GB por etapas). Es además el tramo más largo del camino crítico
  (`Base` 45 → `SubLits` 40 → `SubP` 25 → `SubStep` 150 → `SymThm` 22 → `Glue` → `BC2A5`, ≈ 290 s).
- **Evidencia:** R9, tabla de A₅ ("6 GB target NOT met").
- **Cómo arreglarlo:** (i) `SubStep`: no ejecutar la ordenación; dar la lista ordenada como literal y comprobar
  "está ordenada y es permutación de la entrada" (o `mem ↔ mem` con punteros, como ya hace `coverPtr`), lineal en
  vez de cuadrático; (ii) `tab_eq`: partir por filas falló ya (`tab_stage`, > 10 CPU-min en el ensamblado, R9),
  así que la alternativa es no pasar por `Perm (Fin 5)`: empaquetar cada permutación en un `Nat` (5 dígitos base 5)
  y probar una vez, genéricamente, que la composición empaquetada coincide con la de `Perm`.
- **Confianza:** leído. No es un defecto de corrección; solo importa si se quiere construir en una máquina de 8 GB.

### E5 — `vecMulS` es cuadrático en filas densas (media)

- **Dónde:** `SNFCert/Sparse/Defs.lean`, `vecMulS`, `addRow`/`addRowF`, `mulS`.
- **Qué y por qué:** una fila con k entradas se multiplica plegando por la derecha k mezclas ordenadas:
  `addRow (smulRow x (Y.get l)) (vecMulS Y r)`. Cada mezcla recorre el acumulado completo (longitud hasta L), así
  que el coste por fila es O(k·L) en vez de O(L·log k) con mezcla equilibrada. Además `addRow` calcula el
  combustible `r.length + s.length` en cada llamada (otra pasada por ambas listas) y `mulS` reconstruye
  `RowTree.ofList Y` en cada producto. Con U disperso (S₆, 0,8 %) no importa; con U, V densos (D_p) domina.
- **Evidencia:** informe Dp: tiempo de kernel ≈ p⁵; D₃₁ 240×240 = 51,4 s y 11,7 GB RSS (≈ 5,7 GB de base) frente a
  S₆ 591×259 = 11,6 s (C1). Para una matriz n×n densa: n filas × k=n × L=n = n³ por producto con el plegado, más
  factor de tamaño de enteros.
- **Cómo arreglarlo:** mezcla equilibrada (dividir la fila en mitades, recursión con combustible) o acumulador
  denso por fila; la corrección de `mulS` frente al producto de matrices se demuestra una vez (hoy el lema está en
  `Soundness.lean`). Coste: 1–2 días por las pruebas. Ganancia: factor ≈ k/log k en filas densas (≈ 30× en D₃₁,
  teórico). Alternativa sin tocar el comprobador: pedir a Julia transformaciones `U`, `V` más dispersas
  (los D_p son la única familia densa).
- **Confianza:** leído; el factor es teórico, no medido.

### E6 — El coste de los literales supera al de la comprobación (media)

- **Dónde:** `SNFCert/Data/Sparse/*.lean`, `SNFCert/BC/StageF/*/CoverLits.lean`, `SubLits.lean`,
  `SNFCert/BC/Stage/S4Parts/Lits.lean`.
- **Qué y por qué:** cada entrada `(j, Int.ofNat k)` es un árbol de aplicaciones (`Prod.mk`, `List.cons`,
  `OfNat`…) que el elaborador construye, el kernel tipa y el `.olean` serializa. Resultado: 45,5 MB de `.olean`
  para 573 KB de fuente (`BCModelA5`), 31,4 MB para 284 KB (`CoverLits`). Para S₆ la elaboración de los datos
  (41 s, R1) es 3,5× la comprobación (11,6 s, C1); en S₄ `Lits`, 36 de 62 s son escribir el `.ilean` (R1).
- **Evidencia:** tamaños reproducidos con el inventario; tiempos de R1 y C1.
- **Cómo arreglarlo:** (a) `#snf_cert` ya evita el elaborador construyendo `Expr` directamente desde texto; usarlo
  para S₆/A₅ en vez de módulos de datos elimina el `.olean` de datos (queda el término dentro del teorema);
  (b) codificar los testigos no confiables (`U`, `V`, `Uinv`, `Vinv`, `T`, máscaras, punteros) como **un literal
  `Nat` por matriz** y decodificar en el kernel con `/` y `%` (aceleradas por GMP). No hace falta ninguna prueba
  sobre el decodificador: el comprobador verifica lo decodificado. Solo `A` debe seguir ligado al objetivo.
  `BC/Fast.lean` ya usa esta técnica para la tabla del grupo (`packN`, `mulP`).
- **Confianza:** reproducido (tamaños); la ganancia de (b) no está medida (experimento X3).

### 3.bis Verificación de los tres hallazgos principales contra el código

Ver la sección final "Verificación": E2 y E3 quedan confirmados por lectura del grafo de imports y de las
cabeceras; E1 queda confirmado en cuanto al código y al tipo, pero el reparto del coste dentro de `CovP*` solo
tiene un indicio indirecto (escala S₄ → A₅) y depende del experimento X2.

## 4. Lo que está bien

- **Diseño del comprobador disperso.** `T = U·A` se suministra y se comparte entre `checkUA` y `checkTV`; la
  corrección (`SparseCertificate.sound`) se reduce al comprobador denso y no exige que las filas estén ordenadas
  (un testigo mal formado solo puede hacer fallar el `check`, nunca probar algo falso). Revisado en
  `Sparse/Soundness.lean`.
- **Unimodularidad por inversa entera** (`U·Uinv = 1`) en lugar de `Matrix.det`: decisión correcta y barata.
- **Cuatro `decide +kernel` separados y ensamblados** (`check_of_parts`) en vez de uno: medido 5× mejor (CLAUDE.md).
- **Etapas con argumentos cerrados.** En `StageF/*` cada teorema de etapa toma literales, de modo que ninguna etapa
  recalcula las anteriores; no encontré recomputación oculta entre módulos.
- **Empaquetado de la tabla en `Nat`** (`packN`/`mulP` con `PackOK`) y cierres por máscara de bits (`closureB`):
  aprovechan exactamente lo que el kernel acelera (aritmética `Nat` con GMP).
- **Análisis de memoria de R1** (RSS frente a memoria privada; páginas de Mathlib mapeadas): correcto y útil.
- **Estructura de `lakefile.toml`:** librerías por capas, un único objetivo por defecto, dependencias de ficheros de
  datos declaradas con `needs`; la puerta de capas del CI pasa.
- **CI:** las 11 puertas pasan hoy (registro `ci_review.log`).
- **Resultados negativos documentados** (`tab_stage` por filas, `insAll`): ahorran repetir el intento.

## 5. Opciones de mejora / optimización

Puntuación = (ganancia × probabilidad) / esfuerzo, cualitativa. "Base" es la medida en la que se apoya la ganancia.

| # | propuesta | ganancia esperada (base) | coste | riesgo | ¿antes del 2 dic? |
|---|---|---|---|---|---|
| O1 | Quitar `import Mathlib` de los datos generados (E3) | ≈ 120–150 CPU-s de build frío, menos RSS simultáneo (suelo 8–10 s/módulo, R1) | 1–2 h: una línea del exportador + regenerar + arreglar imports de consumidores | bajo; fallos visibles al compilar | **Sí (1)** |
| O2 | Sacar `StageF.S4`, `StageF.C2xS3` y `Modular.All` del objetivo por defecto (E2a, E9) | ≈ 385 CPU-s (R9: 220 + 165) + lo de `Modular` | 1 h: imports de raíz/`Axioms` + `lakefile.toml` | bajo; hay que mantener la auditoría de axiomas de lo que quede | **Sí (2)** |
| O3 | `coverPtr` con árbol de Braun (E1) | hasta ≈ 90 CPU-s en A₅ (R9: 94 sobre el suelo); condición necesaria para S₅ | medio día: ≈ 20–40 líneas + un lema; los datos no cambian | bajo-medio: toca un lema de `Fast.lean` (no un enunciado protegido) | **Sí (3)**, si X2 confirma el reparto |
| O4 | Portar `BC2S4`/`BC2C2S3` a `StageF` y borrar `Stage/*` (E2b) | ≈ 280 CPU-s más (R1: 283 CPU-s de `Stage.S4`) y 18 MB de `.olean` | 1 día | medio: toca teoremas finales cerca de la entrega | después del curso (o solo si O2 ya está hecho y sobra tiempo) |
| O5 | `SubStep` sin ordenar: comprobar orden + permutación (E4) | ≈ 140 CPU-s y baja el pico de ≈ 7,7 GB (R9) | 1–2 días (pruebas nuevas) | medio | después del curso |
| O6 | Testigos empaquetados en `Nat` (E6b) | elimina la mayor parte de 80 MB de `.olean` y de la elaboración (S₆: 41 s, R1) | 2–3 días (exportador + decodificador) | medio: no medido; el decodificador en kernel puede costar lo ahorrado | después del curso; primero X3 |
| O7 | Mezcla equilibrada en `vecMulS` (E5) | ≈ 10–30× en D_p (teórico, base D₃₁ 51 s) | 1–2 días (reprobar corrección de `mulS`) | medio | después del curso |
| O8 | (C) solo para generadores | ≈ |G|/(nº generadores) menos filas brutas (A₅: 60 → 2) | alto: hay que **probar** que las relaciones de conjugación para generadores implican las de todo `g` (cierre bajo composición) o cambiar la definición, que es del estudiante | alto | después del curso |
| O9 | Representantes de órbitas / clases de conjugación `[H,Y]` | reduce símbolos 209 → nº de clases | alto: exige probar que el cociente por (C) coincide; cambia qué se certifica | alto | después del curso |
| O10 | Test de Light para asociatividad (`IsGroupTab`) | de |G|³ a |G|²·(nº gen.); desbloquea `#bc_cert` más allá de orden ≈ 48 (L3/L4: 48 → 27–31 s, 120 muere a 13,2 GB) | 2–3 días, diseñado y no implementado | medio | después del curso |
| O11 | Quitar la re-elaboración de `Axioms.lean` en CI (E7) | 64 s por ejecución de CI | 30 min | bajo, pero es una puerta de confianza: mejor no tocarla antes de la entrega | después |
| O12 | `colOf` con árbol / índice precomputado (E10) | parte de los 198 CPU-s de `B0..B6` (no desglosado) | 1 día | medio | después |

No merece la pena:

- **`Array`/`ByteArray` en el kernel.** Hasta donde sé, el kernel de Lean 4 no acelera `Array` ni `ByteArray`:
  `Array` es una estructura sobre `List` y `Array.get` se despliega estructuralmente; solo los literales `Nat`
  (suma, resta, producto, división, módulo, mcd, comparación, operaciones de bits, potencia, `log2`) y `String`
  literal tienen soporte especial. Confianza: bastante alta, no verificada en el código fuente de v4.35.0.
- **`native_decide` / `Lean.ofReduceBool`.** Prohibido por la regla 1: añade el axioma `Lean.ofReduceBool`
  (y la confianza en el compilador) a `#print axioms`, que debe listar solo `propext`, `Classical.choice`,
  `Quot.sound`.
- **Numerales en vez de `Int.ofNat`/`Int.negSucc`**: ya medido, −7 % (peor).
- **`tab_stage` por filas e `insAll`**: resultados negativos ya registrados en R9.
- **Partir más los ficheros**: con ≈ 8–10 s de suelo por módulo, más de ≈ 7 trozos por etapa ya no compensa
  en 4 núcleos.
- **Separar signo y magnitud / codificación solo-`Nat` de las entradas del comprobador**: C1 no encontró nunca la
  aritmética `Int` en el perfil; `Int.add`/`Int.mul` sobre literales se reducen a operaciones `Nat` aceleradas tras
  un `match` barato. Ganancia esperada < 20 %.
- **`A·V = Uinv·D` en lugar de `U·A·V = D`**: evita `T` pero necesita `Uinv·D` (trivial) y `A·V`; con `V` muy
  disperso (A₅: 597 nnz) `T·V` ya cuesta 0,1 s (C1, S₆). Ganancia despreciable.

### Perspectiva de escala (pregunta 5)

| caso | tamaño de `A` | kernel del certificado | fuente |
|---|---|---|---|
| S₃ | 26×11 (modelo) | < 1 s | C1 |
| S₄ | 54×32 | 0,4 s | C1 |
| C₂×S₃ | 59×42 | 0,8 s | C1 |
| S₅ | 142×68 | 1,6 s | C1 |
| S₆ | 591×259 | 11,6 s (U·A 2,7; U·Uinv 4,6) | C1 |
| A₅ (modelo completo) | 2939×209 | `BC2A5` 44,7 s de reloj | R9 |
| D₂₃ / D₂₉ / D₃₁ | 132² / 210² / 240² | 12,9 / 35,1 / 51,4 s | informe Dp |

- **Comprobación de certificados:** el punto S₅→S₆ da ≈ ×7 de tiempo para ≈ ×16 de área. Para `BC_2(S₇)` no
  encontré el tamaño de la matriz en `/Users/juancagc/Groups/bc/REPORT.md` (sí el resultado,
  `(ℤ/2)^57 × (ℤ/4)^12 × (ℤ/8)^2 × ℤ/3`, es decir ≥ 72 invariantes no triviales, y que Julia tarda < 1 s).
  Extrapolando el factor ≈ 4 por paso en cada dimensión (142×68 → 591×259), S₇ sería del orden de
  2 500 × 1 000: **estimación, no dato**. Con U igual de disperso, 1–3 min de kernel y un `.olean` de datos de
  60–100 MB; es factible hoy **como certificado de matriz**, y lo que lo limitaría es E6 (literales), no el kernel.
- **Modelo desde la definición:** A₅ (orden 60, 209 símbolos, 2 939 filas) cuesta 791 CPU-s y 9,3 GB. S₅ (749
  símbolos, 15 040 filas, 84 840 filas brutas, R1) es ≈ ×7 en filas brutas y ×3,6 en símbolos: con el código
  actual, `coverPtr` (E1) pasa a ≈ 40× y `colOf` (E10) a ≈ 25×; inviable sin O3 + O12, y con ellas del orden de
  1–2 CPU-h (sospecha). S₆/S₇ desde la definición quedan fuera de alcance sin O8/O9.
- **Mejor optimización única:** para el build de hoy, O2 (no calcular dos veces). Para escalar el modelo, O3.
  Para escalar certificados, O6.

## 6. Experimentos para el revisor principal

Todos fuera del árbol del proyecto o en un fichero temporal; ninguno modifica ficheros existentes.

**X1 — datos sin Mathlib (valida E3/O1).**
```
grep -v '^import Mathlib' "SNFCert/Data/Sparse/S6.lean" > /tmp/S6NoMathlib.lean
python3 scripts/timeit.py 600 /tmp/S6NoMathlib.lean
python3 scripts/timeit.py 600 SNFCert/Data/Sparse/S6.lean
```
Resultado esperado: el primero compila sin errores y tarda ≈ 8–10 s menos que el segundo (≈ 41 s en R1), con RSS
máximo varios GB menor. Si falla por notación (`ℤ`, `ℕ`) o por un `open`, el error indica exactamente qué import
mínimo hace falta; en ese caso E3 baja a "baja".

**X2 — coste de `List.getD` frente a árbol (valida E1/O3).** Fichero `/tmp/GetDProbe.lean`:
```lean
import Mathlib
def L : List Nat := List.range 3000
def ptrs : List Nat := (List.range 12000).map (· % 3000)
theorem getD_probe : (ptrs.all fun p => L.getD p 0 == p) = true := by decide +kernel
```
`python3 scripts/timeit.py 600 /tmp/GetDProbe.lean`. Resultado esperado: decenas de segundos sobre el suelo de
import (≈ 18 M pasos de lista, mismo orden que A₅). Si tarda < 5 s, el coste de `CovP*` no está en `getD` sino en
la comparación de filas, y O3 no merece la pena: E1 pasaría a "baja". (No pude compilar este fichero; si `decide`
se queja de la instancia, usar `by rfl` no: usar `of_decide_eq_true (by decide +kernel)` o enunciar con `= true`
como está.)

**X3 — decodificar un testigo empaquetado (valida E6b/O6).** Fichero `/tmp/PackProbe.lean`:
```lean
import Mathlib
def unpack (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => (n % b) :: unpack b k (n / b)
def N : Nat := (List.range 20000).foldl (fun acc i => acc * 65536 + (i % 65536)) 0
theorem unpack_probe : (unpack 65536 20000 N).length = 20000 := by decide +kernel
```
Resultado esperado: pocos segundos. Aviso: `n / b` repetido sobre un `Nat` de 320 000 bits es cuadrático en el
tamaño del literal (20 000 divisiones de un número grande); si tarda mucho, la variante correcta es dividir en
bloques (un literal por fila) o decodificar por mitades. Ese es precisamente el dato que falta para decidir O6.

**X4 — medir el reparto en `B0..B6` (E10).** Compilar `SNFCert/BC/StageF/A5/B0.lean` con
`set_option profiler true` no desglosa el kernel; alternativa: comparar el tiempo de `B0` con el de una copia en
la que solo quede un teorema de trozo. Resultado esperado: tiempo ≈ suelo + (total − suelo)/30, lo que confirma
que el coste es por trozo y no por literales.

## 7. Lo que no revisé

- No ejecuté Lean: ninguna medida de tiempo o memoria de este informe es mía; todas proceden de R1, R9, C1, C7,
  L3/L4, el informe Dp o `ci_review.log`. Los informes R9 y Dp se midieron en un Mac con swap; solo los CPU-s son
  fiables.
- No leí a fondo `SNFCert/Lib/BCGeneric.lean`, `BCCert.lean`, `BCAuto.lean` (límite de `#bc_cert` ≈ orden 12): lo
  que digo sobre O10 viene de los informes L3/L4.
- No leí `SNFCert/Checker.lean` línea a línea para E11, ni `SNFCert/Roadmap/*` ni `SNFCert/Modular/*`.
- No verifiqué en el código fuente de Lean v4.35.0 la lista exacta de operaciones aceleradas por el kernel.
- No encontré el tamaño de la matriz de `BC_2(S₇)`; la cifra de la sección 5 es una extrapolación.
- No revisé los scripts Julia ni los exportadores Python más allá de la cabecera que emiten.
- No comprobé qué scripts de `scripts/` están sin uso (`bench_sparse.py`, `profile_build.py`, `memprof.py`,
  `memtime.py`): pendiente.
- Los límites documentados (símbolos con H=1, n=0, tabla del grupo desde fichero, S₅/S₆ solo como matrices,
  `Q_p` frente a `BC₂(D_p)`) no se tratan como hallazgos.

## Verificación

Segunda pasada (solo `grep`/lectura, sin Lean) sobre las tres propuestas "antes del 2 de diciembre".

**O1 / E3 — confirmado por lectura.**
- Los 15 módulos (`SNFCert/Data/{BCModelS3,C2S3,Snf}.lean`, los 11 de `SNFCert/Data/Sparse/`, y
  `SNFCert/Lib/Data/BCModelC3.lean`) tienen `import Mathlib` en la línea 2 y ningún otro `import`/`open`.
- Ninguno contiene `ℤ`, `ℕ`, `Matrix` ni `Fin` (0 apariciones en cada uno). `Data/Sparse/S6.lean` solo tiene
  `set_option maxHeartbeats 0`, un `namespace` y nueve `def` de tipo `Nat`, `List (List (Nat × Int))` o `List Int`;
  `Data/Snf.lean` usa `List (List Int)`. Todo eso existe en el núcleo de Lean sin Mathlib.
- La línea sale de `scripts/export_snf.py:96`, `scripts/export_snf_sparse.py:118` y `scripts/r4_psi_s3.py:126`.
- Todos los consumidores (`SparseInstances`, `SparseSmall`, `Instances`, `InstancesC2S3`, `BC2A5`, `BC2S3`, `BC2S4`,
  `BC2C2S3`, `Cert/TestS5`, `TestS6`, `TestSmall`, `TestTarget`, `Lib/Examples`, `Roadmap/PsiS3`) importan además otro
  módulo del proyecto que ya trae Mathlib, así que no dependen del import transitivo del fichero de datos.
- Dato adicional a favor: los propios exportadores comentan que bajo `import Mathlib` cada literal `-1` costaba
  ≈ 0,1 s de búsqueda de instancias (S₆ > 10 min) y por eso se escribe `Int.negSucc`; sin Mathlib ese problema
  tampoco existiría.
- No encontré en `docs/reports/` ni en `NOTES.md` que esto se haya intentado ya.
- Sin verificar: que el fichero compile realmente sin el import (X1) y la ganancia real.

**O2 / E2 — confirmado por lectura.**
- `SNFCert.BC.StageF.S4.Glue` y `SNFCert.BC.StageF.C2xS3.Glue` solo se importan en `SNFCert.lean:59-60` y
  `SNFCert/Axioms.lean:8-9`; su único uso es `#print axioms ...rows_mem` en `SNFCert/Axioms.lean:69-70`.
- La ruta antigua `SNFCert.BC.Stage.{S4,C2xS3}` la importan `SNFCert/BC/BC2S4.lean:1`, `SNFCert/BC/BC2C2S3.lean:1`,
  `SNFCert/NegativeTestsC10.lean:5-6` y la raíz (`SNFCert.lean:24,26`).
- `SNFCert.Modular.All` lo importan solo `SNFCert.lean:56` y `SNFCert/NegativeTestsC10.lean:4`. Corrección a lo
  dicho en O2: sacar `Modular.All` del objetivo por defecto exige tocar también `NegativeTestsC10`, que sí forma
  parte de las pruebas negativas; por eso recomiendo limitar O2 antes del 2 de diciembre a los dos `StageF`
  (cuatro líneas: dos en la raíz y dos más las dos de `#print axioms` en `Axioms.lean`) y dejar `Modular` como está.
- Contrapartida a decidir por el estudiante: se pierde del build por defecto la evidencia de que la ruta rápida
  reproduce S₄ y C₂×S₃ (es una comprobación cruzada útil del generador `StageGenF`). Alternativa que la conserva:
  dejarlos en una librería aparte que el CI construya en una puerta propia.

**O3 / E1 — confirmado en parte.**
- `SparseRow` es `abbrev SparseRow := List (ℕ × ℤ)` (`SNFCert/Presentation.lean:23`), el mismo tipo que `SRow`
  del comprobador disperso; por tanto `RowTree`, `RowTree.ofList`, `RowTree.get` y `RowTree.get_ofList`
  (`SNFCert/Sparse/Defs.lean:87-113`) sirven tal cual, sin generalizar nada. Pega: `Sparse/Defs.lean` está en la
  librería `SNFCertCore` y `BC/Fast.lean` en `SNFCertBC`; hay que comprobar que la capa permite ese import (la
  puerta de capas del CI lo dirá).
- `coverPtr_sound` (`SNFCert/BC/Fast.lean:254-272`) solo usa `R.getD p [] = x` con `x ≠ []` para concluir `x ∈ R`;
  con `get_ofList` la prueba nueva es una reescritura de esa.
- Los teoremas afectados son 27 (`gok0`… en `CovP0..2`, 9 por módulo), cada uno
  `GroupOK rowsL grp out mask ptr = true`. Cada uno calcula además `normNE grp.flatten` y `selMask`, así que los
  94 CPU-s no son solo `getD`. Indicio de que `getD` domina: en S₄ (542 filas) `CovP*` cuesta 2,5 s y en A₅
  (2 939 filas) 94 s (R9), ×38 para ×5,4 de filas, compatible con un término cuadrático (5,4² ≈ 29) y no con uno
  lineal. No está medido directamente: X2 lo decide.
- El propio docstring de `Fast.lean` (línea 226) ya declara el coste "lineal en filas × longitud del puntero";
  el autor lo conocía, no es un descuido.
- Los literales (`ptr`, `mask`, `out`) no cambian: no hay que regenerar `CoverLits`.

Corrección de una errata de la sección 3: en E1, "≈ 20–40 líneas más regenerar nada" debe leerse
"≈ 20–40 líneas, sin regenerar datos".
