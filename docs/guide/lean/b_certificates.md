# Familia (b) — Certificados y checkers: `Sparse/*`, `SparseSmall`, `SparseInstances`, `Instances`, `InstancesC2S3`, `Data/*`

> Guía en español; identificadores y código en inglés. `archivo:línea` leído en la rama `claude/fervent-edison-6xfg1x`. Ver el mapa en [README.md](README.md).

**Qué hace esta familia.** Toma una matriz `A` (relaciones) con certificado `U A V = D` producido *fuera* de Lean (Julia/OSCAR →
`scripts/export_snf*.py` → `SNFCert/Data/*.lean`) y hace que el **kernel** lo compruebe con `decide +kernel`; luego aplica
`Certificate.sound` / `SparseCertificate.sound` (familia (a)) para leer el grupo.

```
certs/*.txt (Julia, no confiable) → scripts/export_snf*.py (no confiable) → SNFCert/Data/**.lean (datos generados)
   → Sparse.SparseCertificate.check = true  (decide +kernel, 5 conjuntos separados)
   → Sparse.SparseCertificate.sound → "Coker (toMat … A) ≃+ …"
   (S3, S4, C2xS3: además Sparse.check_of_dense → Certificate.check (denso) → S3_group, S4_group, C2S3_group)
```

---

## 1. `SNFCert/Sparse/Defs.lean` (137 líneas) — definiciones del checker disperso

| declaración | línea | qué es |
|---|---|---|
| `SRow := List (ℕ × ℤ)`, `SparseMat := List SRow` | `Defs.lean:28`, `:31` | fila dispersa = pares `(columna, valor)` |
| `SRow.val r j` | `:36` | **suma** de los valores guardados en la columna `j` |
| **`SparseMat.toMat m n X`** | `:42` (docstring `REVIEW:` en `:38`) | significado de los datos: entrada `(i,j)` = `(X.getD i []).val j` |
| `SparseMat.toMat_apply` | `:46` | spec (es `rfl`) |
| `SRow.wf`, `SparseMat.WF` | `:53`, `:58` | `Bool`: `m` filas, columnas estrictamente crecientes `< n`, valores `≠ 0` |
| `addRowF`, `addRow` | `:65`, `:76` | mezcla ordenada de dos filas (con *fuel* para que sea recursión estructural) |
| `smulRow` | `:79` | escalar por fila |
| `RowTree`, `altSplit`, `RowTree.ofList`, `RowTree.get` | `:90`-`:109` | árbol de Braun para acceso en `O(log)` a las filas de `Y` (en el kernel recorrer una lista es caro) |
| `vecMulS`, **`mulS X Y`** | `:115`, `:120` | producto disperso fila por fila |
| `idS`, `diagFrom`, `diagS` | `:123`, `:127`, `:134` | identidad y diagonal dispersas |

**Todo es recursión estructural** (sin `partial`, sin `Array`, sin recursión bien fundada): requisito para que `decide +kernel` evalúe rápido.

**`REVIEW:` a verificar tú:** `SparseMat.toMat` (`Defs.lean:38-42`). Es el *glue* confiable: la matriz que Lean "ve" es la suma de los
valores almacenados por columna; con `WF` hay a lo sumo un par por columna.

## 2. `SNFCert/Sparse/Soundness.lean` (406 líneas)

| declaración | línea | papel |
|---|---|---|
| `SRow.val_addRowF`, `val_addRow` | `:40`, `:63` | **la mezcla preserva el significado**, para cualquier fuel y sin suponer orden |
| `RowTree.get_ofList` | `:119` | el árbol da lo mismo que `Y.getD l []` |
| `SRow.val_vecMulS`, `sum_regroup` | `:123`, `:132` | `vecMulS` = combinación lineal de filas |
| **`toMat_mulS`** | `:157` | `toMat m n (mulS X Y) = toMat m k X * toMat k n Y` si las columnas de `X` son `< k` |
| `SparseMat.WF_col_lt`, `toMat_apply_of_mem`, `toMat_apply_of_not_mem` | `:235`, `:240`, `:246` | consecuencias de `WF` |
| `toMat_idS`, `isDiagRect_toMat_diagS` | `:252`, `:285` | `idS` ↦ identidad; `diagS` ↦ `IsDiagRect` |
| **`structure SparseCertificate m n`** (`REVIEW:` en `:303`) | `:308` | campos `A U V Uinv Vinv T d` (con `T = U*A`) |
| `checkShape`, `checkUA`, `checkTV`, `checkUUinv`, `checkVVinv` | `:325`, `:331`, `:333`, `:335`, `:337` | los cinco conjuntos del chequeo |
| **`SparseCertificate.check`** | `:340` | su conjunción |
| `toCertificate` | `:344` | la lectura densa (`Certificate`) |
| **`check_toCertificate`** | `:353` | `check = true → toCertificate.check = true` |
| **`SparseCertificate.sound`** | `:375` | mismo enunciado que `Certificate.sound`, para `toMat … c.A` y `toMat … c.D` |
| `check_of_parts` | `:383` | ensamblar `check` desde los cinco `Bool` (cada uno es un `decide +kernel` separado) |
| **`sound_of_invariants`** | `:390` | si `freeRank = 0` y `torsionInvariants = L`, `Coker ≃+ Π i : Fin L.length, ZMod (L.get i)` |

**Idea de la prueba (4 líneas).** (1) La mezcla de filas y el producto disperso preservan `SRow.val` (inducción sobre fuel/lista).
(2) Por tanto `toMat (mulS X Y) = toMat X * toMat Y` (`toMat_mulS`). (3) Cada `checkXX` dice igualdad *de listas* de las matrices dispersas,
luego igualdad de matrices; `check_toCertificate` ensambla las cuatro ecuaciones del `Certificate.check` denso. (4) `sound` = `Certificate.sound`.

**Qué NO debe creer un lector.** `WF` NO se usa en la prueba salvo `WF_col_lt` (columnas `< n` de `U`, `T`, `V`); el resto de `WF` (orden estricto,
valores no nulos, `d.length = min m n`) son comprobaciones extra, útiles para comparar listas pero no necesarias para la solidez (`docs/reports/C1_fast_checker.md` §5.4).
Tampoco que `T` esté en el enunciado final: `T` es solo un intermedio.

## 3. `SNFCert/Sparse/Bridge.lean` (60 líneas) — del disperso al `Certificate` denso (tarea R1)

* `SparseMat.toDense m n X` (`Bridge.lean:26`), `toMat_toDense` (`:30`, sin hipótesis sobre `X`).
* **`check_of_dense`** (`:39`): si el certificado disperso pasa `check` y sus vistas densas son las listas `A U V D Ui Vi`, el `Certificate` denso construido con
  `toMat` de esas listas pasa `Certificate.check`.
* `Certificate.check_parts` (`:54`): las cuatro conjunciones de `check` extraídas.

Función: reemplazar los `decide +kernel` densos (158 s / 251 s, 11-12 GB) por el chequeo disperso más una igualdad de listas
(R1: `Instances` 115 s → ≈16 s; `InstancesC2S3` 177 s → ≈19 s, `docs/reports/R1_lean_perf.md` §0 punto 3). **No cambia ningún enunciado.**

## 4. `SNFCert/SparseSmall.lean` (117 líneas) y `SNFCert/SparseInstances.lean` (245 líneas)

Para cada grupo `X` hay un patrón idéntico: `def Xscert : SparseCertificate m n` ← `Data.Sparse.X.*`; cinco teoremas `X_shape`, `X_UA`, `X_TV`, `X_UUinv`, `X_VVinv`
(`by decide +kernel`); `X_sparse_check` (por `check_of_parts`); `X_sparse_invariants` (`freeRank = 0 ∧ torsionInvariants = …`, `decide +kernel`);
`X_sparse_group` (por `sound_of_invariants`).

| grupo | tamaño `m × n` | grupo resultante | archivo | `X_sparse_group` |
|---|---|---|---|---|
| S₃ | 10×7 | ℤ/2 | `SparseSmall.lean` | `:47` |
| S₄ | 54×32 | (ℤ/2)³ | `SparseSmall.lean` | `:79` |
| C₂×S₃ | 59×42 | (ℤ/2)⁵×ℤ/4 | `SparseSmall.lean` | `:111` |
| A₅ | 45×26 | (ℤ/2)³ | `SparseInstances.lean` | `:58` |
| D₅ | 26×16 | (ℤ/2)² | `SparseInstances.lean` | (sección D5) |
| D₇ | 50×29 | (ℤ/2)²×ℤ/4 | `SparseInstances.lean` | (sección D7) |
| S₅ | 142×68 | (ℤ/2)⁶×ℤ/4 | `SparseInstances.lean` | (sección S5) |
| S₆ | 591×259 | (ℤ/2)³¹×(ℤ/4)³×ℤ/8 | `SparseInstances.lean` | `:186` |

(Tamaños y grupos tomados de los encabezados de sección del código.)

Además en `SparseInstances.lean`:
* `S3_sparse_eq_dense` (`:192`), `S4_sparse_eq_dense` (`:199`), `C2xS3_sparse_eq_dense` (`:206`): el dato disperso es *exactamente* el dato denso antiguo (`Data.S3`, …).
* **Pruebas negativas**: `bumpFirst` (`:215`), `S4cert_corrupt` y variantes, `S4cert_corruptWF_check` (`:241`), `S6cert_corrupt_check` (`:242`): un certificado corrupto
  da `check = false` (`decide +kernel`).

**Qué revisar tú.** (i) Que cada enunciado `X_sparse_group` diga lo que crees (`Coker (toMat m n Data.Sparse.X.A) ≃+ Π i : Fin L.length, ZMod (L.get i)`);
(ii) que `L` (p. ej. `[2,2,2,2,2,4]`) sea el grupo que anuncia el paper para ese `(G,n)` — **eso no lo demuestra Lean** (ver §Qué NO creer).

## 5. `SNFCert/Instances.lean` (208 líneas) y `SNFCert/InstancesC2S3.lean` (125 líneas) — instancias densas ("legacy")

* `S3_wf`, `S4_wf` (`Instances.lean:24,28`), `C2S3_wf` (`InstancesC2S3.lean:27`): `WF` de las seis matrices con las formas esperadas.
* ~64 `example … := by rfl` (entradas de `A`, `U`, `V`, `D`) contra `certs/snf_certificates.txt` (`Instances.lean:32-96`).
* `S3cert`, `S4cert : Certificate m n` (`toMat` de las listas), `C2S3cert` (`InstancesC2S3.lean:65`).
* `S3_dense_eq` (`:119`), `S4_dense_eq` (`:141`), `C2S3_dense_eq` (`InstancesC2S3.lean:75`): vista densa del dato disperso = dato denso.
* **`S3_check`** (`:130`), **`S4_check`** (`:152`), **`C2S3_check`** (`InstancesC2S3.lean:86`): se prueban *desde* los certificados dispersos (R1) vía `Sparse.check_of_dense`.
* `S3_checkSmith`, `S4_checkSmith` (`:163,167`), `C2S3_checkSmith` (`:97`): además satisfacen la cadena de divisibilidad.
* **`S3_group`** (`Instances.lean:183`), **`S4_group`** (`:197`), **`C2S3_group`** (`InstancesC2S3.lean:108`): los tres teoremas históricos. **CLAUDE.md prohíbe cambiar sus enunciados.**
* `InstancesC2S3.lean:23`: `addPiSplitLast`, un equivalente auxiliar para descomponer `Fin (n+1)`.

## 6. `SNFCert/Data/*` — datos GENERADOS (no editar a mano)

| archivo | contenido | generador |
|---|---|---|
| `Data/Snf.lean` | listas densas de S₃, S₄ (`Data.S3.*`, `Data.S4.*`) | `scripts/export_snf.py --ctor` desde `certs/snf_certificates.txt` |
| `Data/C2S3.lean` | densas C₂×S₃ (`Data.C2xS3.*`) | `scripts/export_snf.py` desde `certs/c2s3_certificate.txt` |
| `Data/BCModelS3.lean` | densas del modelo `BCModel 2 s3E` (26×11) | `scripts/export_snf.py` desde `certs/bc_model_s3_n2.txt` |
| `Data/Sparse/{S3,S4}.lean` | dispersas, derivadas de `Snf.lean` | `scripts/export_snf_sparse.py` |
| `Data/Sparse/{A5,D5,D7,S5,S6,C2xS3}.lean` | dispersas | `scripts/export_snf_sparse.py` desde `certs/{a5,d5,d7,s5,s6}_n2.txt`, `c2s3_certificate.txt` |
| `Data/Sparse/BCModelS4.lean`, `BCModelC2xS3.lean` | datos dispersos de los certificados del modelo `BC` (S₄: 542×107; C₂×S₃: 163×68) | `scripts/regen_bc_sparse.sh` |

Cabeceras `-- GENERATED by … -- do not edit.` verificadas en la sesión original en los 10 archivos entonces presentes de `Data/Sparse/` y en `Data/{Snf,C2S3,BCModelS3}.lean`. Todos llevan
`set_option maxHeartbeats 0` (listas enormes). **Estos archivos son datos no confiables**: si un número fuera erróneo, `decide +kernel` fallaría; nunca
produciría un teorema falso (C1 §5.1).

## 7. Qué NO debe creer un lector (resumen de la familia)
1. **No se demuestra que `A` sea la matriz de relaciones de `BC_n(G)`.** Las instancias `S*_group` solo hablan de `Coker (toMat … Data.….A)`; el vínculo viene de
   Julia (README/NOTES lo repiten). Para S₃, S₄, C₂×S₃ ese vínculo se cierra en la familia (c) con `BCModel` (otra matriz, la del modelo de Lean) y en la familia (d) con
   `Thm52Cross` (isomorfismo de grupos entre ambas, sin identificar las matrices).
2. A₅, D₅ y D₇ también están ligados a `BCModel`: `thm52_A5_iso_BCModel`, `thm52_D5_iso_BCModel`, `thm52_D7_iso_BCModel` en `SNFCert/Thm52CrossMore.lean`. Son dos cálculos con el mismo grupo resultante; D₅/D₇ usan tablas leídas de `data/crossmore/`, cuya identificación con los grupos deseados queda al lector. Para S₅ y S₆ solo hay **certificados de la matriz de Julia**, sin enlace a `BCModel`.
3. `toMat`/`SparseMat.toMat` son glue confiable: con datos mal formados trunca/rellena en silencio (ver `NegativeTests` §4).
4. Los tiempos: `S6` ≈ 12 s en el kernel (C1), pero elaborar el archivo de datos `Data/Sparse/S6.lean` cuesta ≈ 36-41 s (R1).

## 8. Auditorías que tocaron esta familia
* **C5** (`docs/reports/C5_audit.md`): sin fallos de solidez; F1 "no hay enlace Lean entre `A` y `BC_n(G)`"; F2 el origen de S₃/S₄ (resuelto: `certs/snf_certificates.txt` ya está en el repo);
  F3 literales de forma repetidos a mano; F5 cadena de divisibilidad no exigida por `check`.
* **C1** (`docs/reports/C1_fast_checker.md` §5): lista exacta de lo confiable del checker disperso.
* **R1** (`docs/reports/R1_lean_perf.md`): mapa de tiempos; `Instances` y `InstancesC2S3` ya no necesitan serializarse.
