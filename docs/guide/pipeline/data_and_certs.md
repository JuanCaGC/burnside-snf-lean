# Datos y certificados: qué hay, en qué formato, cómo se regenera

> **Estado vigente (12 nov 2026):** la hoja canónica es [`docs/STATUS.md`](../../STATUS.md). Este archivo se escribió antes (5–6 nov) y conserva filas históricas; si dice otra cosa, vale STATUS.

Esta guía cubre cada fichero de datos del repositorio: `certs/`, `data/`, los módulos Lean **generados**
(`SNFCert/Data/`, `SNFCert/Modular/Data/`, `SNFCert/BC/Stage/`) y los ficheros de evidencia de `docs/reports/*_data/` y
`*_evidence/`. Para cada uno: contenido, tamaño, cómo se regenera y **qué comprobé**.

Tamaños y número de líneas: medidos con `wc -c` / `wc -l` en el worktree (2026-11-04).

---

## 0. Formato de un certificado `certs/*.txt`

Un certificado es texto plano con una **línea de título** y después **bloques** de una matriz entera. Ejemplo real,
las primeras líneas de `certs/snf_certificates.txt` (el bloque `S_3`):

```text
S_3 n=2; all 2 [H,Y] blocks        ← título: nombre del grupo, n, número de bloques [H,Y]
A (10 x 7)                         ← cabecera del bloque: nombre, tamaño filas × columnas
-1 1 0 0 0 0 0                     ← una fila por línea, entradas separadas por espacios
0 1 0 0 0 0 0
…
U (10 x 10)
…
V (7 x 7)
…
D (10 x 7)
```

Significado de cada bloque (con `m = filas de A`, `n = columnas de A`):

| Bloque | Tamaño | Significado | Propiedad que debe cumplir |
|---|---|---|---|
| `A` | `m × n` | Matriz de relaciones. **Cada fila es una relación** del grupo `ℤⁿ / rowspan(A)`. Es la matriz que el kernel de Lean recibe. | — (es el dato de entrada) |
| `U` | `m × m` | Matriz unimodular por la izquierda (opera sobre las relaciones). | `det U = ±1` (comprobado vía `Uinv`) |
| `V` | `n × n` | Matriz unimodular por la derecha (cambio de base de los generadores). | `det V = ±1` (comprobado vía `Vinv`) |
| `D` | `m × n` | Diagonal rectangular, forma de Smith: `d₀ \| d₁ \| …`. Los `dᵢ = 0` dan factores `ℤ` libres; los `\|dᵢ\| > 1` dan `ℤ/dᵢ`. | `U·A·V = D`, `D` diagonal, cadena de divisibilidad |
| `Uinv` | `m × m` | Inversa **entera** de `U`. Se añade para que Lean compruebe `U·Uinv = 1` (el determinante de Mathlib no se puede evaluar). | `U·Uinv = I` |
| `Vinv` | `n × n` | Inversa entera de `V`. | `V·Vinv = I` |

**Qué significa "todos los `[H,Y]`"**: `BC_n(G)` es suma directa de un sumando por cada clase de conjugación de pares
`[H,Y]` (Teorema 5.2). El título dice cuántos bloques hay (`all 12 [H,Y] blocks`). Cada bloque es una relación de un
sumando; el certificado final es la matriz de todos ellos apilada (`A` tiene la suma de las filas).

**Qué NO es un certificado**: no contiene el grupo, ni la definición, ni la prueba. Solo dice "esta `A` tiene esta forma
de Smith". La relación entre `A` y `BC_n(G)` la tienen que defender los scripts y las definiciones `REVIEW:`
(ver `README.md` §4).

---

## 1. `certs/` (certificados y registros de la cadena Julia)

| Fichero | Bytes / líneas | Título | Bloques (dimensiones de `A`) | Origen | Regeneración | Comprobado |
|---|---|---|---|---|---|---|
| `snf_certificates.txt` | 15 673 / 241 | `S_3 n=2; all 2 [H,Y] blocks` y `S_4 n=2; all 11 [H,Y] blocks` | `A`,`U`,`V`,`D` por cada grupo: S₃ `A 10×7`, S₄ `A 54×32`. **Sin** `Uinv`/`Vinv` | Es el fichero **fuente** de `SNFCert/Data/Snf.lean`. Se añadió al repo en el commit `d315382` (mensaje: «Add the original S3/S4 certificate file…»). **NO VERIFICADO** qué script lo produjo: ningún script del repo lo escribe | No hay comando de regeneración (es un fichero fuente) | **SÍ**: `export_snf.py --ctor` sobre él regenera `Snf.lean` byte a byte; `snf_py.py --from-cert` lee `A 10×7`, torsión `[2]` |
| `a5_n2.txt` | 15 842 / 239 | `A5 n=2; all 5 [H,Y] blocks` | `A 45×26`, `U 45×45`, `V 26×26`, `D`, `Uinv`, `Vinv` | `gen_cert.jl A5 2 …` (vía `gen_more_certs.sh`) | `julia --project=/Users/juancagc/Groups/bc scripts/gen_cert.jl A5 2 certs/a5_n2.txt "(Z/2)^3"` | **SÍ** (indirecto): `export_snf_sparse.py` regenera `SNFCert/Data/Sparse/A5.lean` byte a byte |
| `d5_n2.txt` | 5 612 / 143 | `D5 n=2; all 2 [H,Y] blocks` | `A 26×16` + inversas | `gen_cert.jl D5 2 …` | `julia … scripts/gen_cert.jl D5 2 certs/d5_n2.txt` | **SÍ** (indirecto): `Sparse/D5.lean` idéntico |
| `d7_n2.txt` | 19 602 / 265 | `D7 n=2; all 2 [H,Y] blocks` | `A 50×29` + inversas | `gen_cert.jl D7 2 …` | `julia … scripts/gen_cert.jl D7 2 certs/d7_n2.txt` | **SÍ** (indirecto): `Sparse/D7.lean` idéntico |
| `s5_n2.txt` | 138 599 / 711 | `S5 n=2; all 16 [H,Y] blocks` | `A 142×68` + inversas | `gen_cert.jl S5 2 …` | `julia … scripts/gen_cert.jl S5 2 certs/s5_n2.txt "(Z/2)^6 × Z/4"` | **SÍ** (indirecto): `Sparse/S5.lean` idéntico |
| `s6_n2.txt` | 2 281 683 / 2 889 | `S6 n=2; all 70 [H,Y] blocks` | `A 591×259` + inversas | `gen_cert.jl S6 2 …` (el caso más caro) | `julia … scripts/gen_cert.jl S6 2 certs/s6_n2.txt "(Z/2)^31 × (Z/4)^3 × Z/8"` (NO PROBADO; tarda más que S₅) | **SÍ** (indirecto): `Sparse/S6.lean` regenerado byte a byte desde este fichero |
| `c2s3_certificate.txt` | 31 298 / 327 | `C2xS3 n=2; all 12 [H,Y] blocks` | `A 59×42`, `U 59×59`, `V 42×42`, `D`, `Uinv`, `Vinv` | Según `NOTES.md`, lo produjo `scripts/gen_c2s3_cert.jl` (log en `c2s3_run.log`). **NO VERIFICADO** cómo se añadieron `Uinv`/`Vinv`: la versión actual de ese script **no** los escribe | `julia --project=/Users/juancagc/Groups/bc scripts/gen_c2s3_cert.jl OUT.txt` regenera **A, U, V, D** | **SÍ**: las 223 primeras líneas (`A`,`U`,`V`,`D`) de la regeneración son **idénticas**; el committed tiene además `Uinv`/`Vinv` (líneas 224–327) |
| `c2s3_run.log` | 428 / 6 | — | — | log de la ejecución de Julia que generó `c2s3_certificate.txt` | — | — (contiene el `certificate group = (Z/2)^5 × Z/4; match: true`) |
| `bc_model_s3_n2.txt` | 4 553 / 133 | `BCModelS3 n=2; produced by scripts/snf_py.py (untrusted; Lean re-checks)` | `A 26×11`, `U 26×26`, `V 11×11`, `D`, `Uinv`, `Vinv` | **Lean**: `SNFCert/BC/Dump.lean` imprime la matriz del modelo `BCModel 2 s3E` → `snf_py.py` | `bash scripts/regen_bc_data.sh S3 2 BCModelS3` (necesita `lake env lean`; NO PROBADO) | **SÍ** (indirecto): `export_snf.py` regenera `SNFCert/Data/BCModelS3.lean` byte a byte. La matriz de Lean no se reproduce aquí (NO PROBADO) |
| `bc_model_c2xs3_n2.txt` | 169 947 / 795 | `BCModelC2xS3 n=2; produced by scripts/snf_py.py …` | `A 163×68`, `U 163×163`, `V 68×68`, `D`, `Uinv`, `Vinv` | Lean (`Dump.lean`) → `snf_py.py` | `bash scripts/regen_bc_sparse.sh C2xS3 2 BCModelC2xS3` (NO PROBADO) | **SÍ** (indirecto): `export_snf_sparse.py` regenera `Sparse/BCModelC2xS3.lean` byte a byte |
| `bc_model_s4_n2.txt` | 1 454 745 / 2 389 | `BCModelS4 n=2; produced by scripts/snf_py.py …` | `A 542×107`, `U 542×542`, `V 107×107`, `D`, `Uinv`, `Vinv` | Lean (`Dump.lean`) → `snf_py.py` | `bash scripts/regen_bc_sparse.sh S4 2 BCModelS4` (NO PROBADO) | **SÍ** (indirecto): `Sparse/BCModelS4.lean` regenerado byte a byte |
| `gen_more.log` | 1 460 / 29 | — | — | salida de `gen_more_certs.sh` (S₅, A₅, D₅, D₇, S₆) | — | contenido leído; no regenerado |

Observación sobre `bc_model_*`: la cabecera dice `produced by scripts/snf_py.py (untrusted; Lean re-checks)`. La parte
que empieza en la matriz de Lean (`Dump.lean`) **no** la he reproducido, así que lo que sí está verificado es la cadena
`bc_model_*.txt` → `Data/*.lean` (y no `Dump.lean` → `bc_model_*.txt`).

---

## 2. `certs/oracle/` (oráculo: símbolos de la definición directa, generados por Julia)

Formato: líneas `#` de cabecera (grupo, `|G|`, exponente `D`, número de símbolos), y después **una línea por símbolo**:

```text
# direct-definition symbols of BC_2(S3) from ~/Groups/bc bc_direct enumeration
# degree=3 |G|=6 exponent D=6 symbols=11
# line: H=<perm,...> | Y=<perm,...> | B=<table,...>  (perms: image lists; table: values mod D on H in listed order)
H=1 2 3,1 3 2 | Y=1 2 3,1 3 2 | B=0 3
```

Cada símbolo es `(H, Y, β)`: `H` y `Y` como listas de permutaciones (listas de imágenes 1-based), `β` como tabla de valores
del carácter módulo `D` sobre los elementos de `H` en ese orden.

| Fichero | Bytes / líneas | Símbolos | Origen | Regeneración | Comprobado |
|---|---|---|---|---|---|
| `direct_symbols_S3_n2.txt` | 754 / 14 | 11 | `export_direct_symbols.jl S3 2` | `julia --project=/Users/juancagc/Groups/bc scripts/export_direct_symbols.jl S3 2 OUT.txt` | **SÍ**: regenerado **byte a byte** (37 s) |
| `direct_symbols_S3_n3.txt` | 1 148 / 21 | 18 | `export_direct_symbols.jl S3 3` (no lo ejecuté) | igual con `S3 3` | NO PROBADO |
| `direct_symbols_S4_n2.txt` | 7 873 / 110 | 107 | `export_direct_symbols.jl S4 2` | igual | NO PROBADO (la cifra 107 coincide con `count_symbols.py S4 2`) |
| `direct_symbols_C2xS3_n2.txt` | 7 796 / 71 | 68 | `export_direct_symbols.jl C2xS3 2` | igual | NO PROBADO |
| `direct_symbols_C3_n2.txt` | 513 / 8 | 5 | `export_direct_symbols.jl C3 2` | igual | NO PROBADO |

El oráculo se compara con los símbolos que enumera Lean con `scripts/compare_symbols.py` (ver `scripts.md`).

---

## 3. `data/` (tablas Python de R3 y certificados R6)

### 3.1 `data/bc_table.csv` y `data/group_invariants.csv`

* **`bc_table.csv`**: 64 798 bytes, 1 129 filas de datos + cabecera. **256 grupos** distintos; **1 003 filas `status=ok`
  y 126 `not_reached`**. Columnas: `group, family, order, n, free_rank, torsion_invariants, torsion_primary, value,
  n_classes, n_classes_nonzero, seconds, status`. Ejemplo: `C61,cyclic,61,2,156,155,5^1 31^1,Z/5 x Z/31 x Z^156,…,ok`.
* **`group_invariants.csv`**: 15 595 bytes, 256 filas. Columnas: `group, family, order, abelian, exponent,
  max_element_order, max_abelian_order, maximal_abelian_orders, vanishing_bound, n_classes, class_seconds, total_seconds`.
* **Significado de `status`**: `ok` = calculado por `bc52.py`. `not_reached` = no se calculó (presupuesto, tiempo o
  memoria). **No es un cero**: el propio README de R3 lo dice (`docs/reports/R3_explore.md`).
* **Regeneración**: `python3 scripts/bc_table.py` (todo) o `bc_pass2.py` (reintenta los `not_reached`). **En macOS no
  funciona** tal cual: el inicializador de los workers fija `RLIMIT_AS` y falla (ver `scripts.md` §3). Lo que sí verifiqué:
  `bc52.py` reproduce los valores de `S3`, `S4`, `C2xS3` que aparecen en la tabla (`audit_bc_py.py table`).
* **Quién lo consume**: `bc_explore.py` (secciones de conjeturas). **Ninguna** prueba de Lean lo importa.

### 3.2 `data/modcert/` (certificados R6, Python)

26 ficheros de texto. Los de certificado se producen con `make_data.py`; `CHECK_LOG.txt` y `MAKE_LOG.txt` son registros
históricos (tiempos y resultados de una ejecución anterior).

| Patrón | Qué es | Formato (según la cabecera del productor) | Cuántos |
|---|---|---|---|
| `certA_p<p>_r<r>_n<n>.txt` | **Certificado A**: la acción de `GL_r(F_p)` sobre los símbolos preserva la red de relaciones. Para cada generador `g` (y `g⁻¹`): `X_g` con `R·P_g = X_g·R`, `X_g` = permutación de filas. | `certA p r n` / `entries K` / `gen <r·r entradas>` / `X <N> …` (una línea `k i₁ c₁ i₂ c₂ …` por fila) | 7 |
| `certB_p<p>_r<r>_n<n>_l<l>.txt` | **Certificado B**: serie de composición de `M ⊗ F_l` con certificados de Norton en cada factor. Incluye `T` (base adaptada), `sizes`, programas y vectores. | `certB p r n l` / `gens K` / `dim d` / `sizes k s₁ … sₖ` / `T` / bloques de factores (`prog`, `v`, `w`) | 8 |
| `certSt_p<p>_r<r>_n<n>_l<l>.txt` | **Certificado de Steinberg**: isomorfismo `Φ` de `M ⊗ F_l` a `St_l ⊗ det^j` y un vector `u` cuya órbita por el Sylow `U` genera. | `certSt p r n l j` / `gens K` / `dim d` / `Phi` (d×d) / `u` | 5 |
| `chars_p3.txt` | Salida de `scripts/modcert/chars.py` (caracteres de `B_2(F_3²) ⊗ ℚ`) | texto libre | 1 |
| `trace_distinguish_p3.txt` | Salida de `trace_distinguish.py` (tres casos `(p,r,n,l)`) | texto libre | 1 |
| `validation_large_p.txt` | Tres líneas `p=17 N=… (Z/204)^8 × Z^4424 (1.2s)`, `p=19`, `p=23` (cálculo de `B_2(F_p)` para primos grandes). **NO VERIFICADO** qué script lo imprimió | texto libre | 1 |
| `evidence_table.txt` | Tabla de evidencia de `evidence.py` (`p, r, n`, `N`, `M`, divisibilidad, sumandos libres) | una línea de diccionario por caso | 1 |
| `CHECK_LOG.txt` | Resultado de `check_all.py` de una ejecución: `OK <fichero> <tiempo> {…}` | texto | 1 |
| `MAKE_LOG.txt` | Registro de `make_data.py` (`A (p,r,n) t`, `B (…) [dims] t`, `St …`) | texto | 1 |

**Verificación**: `python3 -m scripts.modcert.make_data` regenera los 20 certificados **byte a byte** (8 s) y
`python3 -m scripts.modcert.check_all` los re-verifica (`all certificates verified`, 20 s).

---

## 4. Módulos Lean **generados** (no editar a mano)

Todos empiezan con `-- GENERATED by …` o `/-! GENERATED by …`. Si se editan a mano, la siguiente regeneración los
pisa y `git diff` lo mostrará.

### 4.1 `SNFCert/Data/` (certificados densos)

| Fichero | Bytes / líneas | Generado por | Comando | Importado por | Comprobado |
|---|---|---|---|---|---|
| `Snf.lean` | 40 503 / 381 | `export_snf.py --ctor certs/snf_certificates.txt` | `python3 scripts/export_snf.py --ctor certs/snf_certificates.txt SNFCert/Data/Snf.lean` | `Instances.lean`, `SparseInstances.lean` | **SÍ**: byte a byte |
| `C2S3.lean` | 51 846 / 347 | `export_snf.py --ctor certs/c2s3_certificate.txt` | `python3 scripts/export_snf.py --ctor certs/c2s3_certificate.txt SNFCert/Data/C2S3.lean` | `InstancesC2S3.lean`, `SparseInstances.lean` | **SÍ**: byte a byte |
| `BCModelS3.lean` | 7 777 / 153 | `export_snf.py certs/bc_model_s3_n2.txt` (sin `--ctor`) | `python3 scripts/export_snf.py certs/bc_model_s3_n2.txt SNFCert/Data/BCModelS3.lean` | `BC/BC2S3.lean` | **SÍ**: byte a byte |

Nota: `Snf.lean` y `C2S3.lean` usan `Int.negSucc k` (por `--ctor`), y `BCModelS3.lean` usa `-k`. Ambos formatos son
válidos para Lean; el parser de `audit_reparse.py` **solo** lee el segundo (ver `scripts.md`).

### 4.2 `SNFCert/Data/Sparse/` (certificados dispersos, C1/C7)

Diez ficheros: `A5, D5, D7, S3, S4, S5, S6, C2xS3, BCModelC2xS3, BCModelS4`. Formato: `def A U V Uinv Vinv T :
List (List (Nat × Int))`, cada fila una lista de `(columna, valor)` con columnas crecientes y valores no nulos; `T = U·A`;
`d` diagonal de `D`. Generados por `export_snf_sparse.py`.

| Fichero | Origen (cabecera) | Comprobado |
|---|---|---|
| `A5`, `D5`, `D7`, `S5`, `S6`, `C2xS3`, `BCModelC2xS3`, `BCModelS4` | `certs/*.txt` | **SÍ**: regenerados **byte a byte** desde `certs/` |
| `S3`, `S4` | cabecera dice `from Snf.lean` (histórico); con `certs/snf_certificates.txt` sale `from snf_certificates.txt` | **SÍ**: contenido idéntico salvo la **primera línea** (cabecera). Regenerar **desde** `SNFCert/Data/Snf.lean` **falla** (ver `scripts.md`) |

### 4.3 `SNFCert/Modular/Data/` (instancias R6)

| Fichero | Bytes / líneas | Significado (cabecera) | Importado por la raíz | Comprobado |
|---|---|---|---|---|
| `P2R2N2L2.lean` | 4 837 / 123 | `B_2(F_2²) = coker R`: 3 símbolos, 3 relaciones; `M ⊗ F_2` dimensión 2 | sí (`Modular/All.lean`) | **SÍ**: `export_lean.py 2 2 2 2` regenera byte a byte |
| `P3R2N2L3.lean` | 13 080 / 157 | `B_2(F_3²) = coker R`: 24 símbolos, 24 relaciones; `M ⊗ F_3` dimensión 7 | sí | **SÍ**: `export_lean.py 3 2 2 3` regenera byte a byte |
| `P2R3N3L2.lean` | 21 453 / 115 | `B_3(F_2³) = coker R`: 28 símbolos, 84 relaciones; `M ⊗ F_2` dimensión 8 | **no**: `All.lean` no lo importa | **SÍ, con matiz**: `export_lean.py 2 3 3 2` (por defecto) añade 42 líneas de Certificado A que el fichero committed **no** tiene; el fichero committed se regenera **byte a byte** con `--no-certA` |

### 4.4 `SNFCert/BC/Stage/` y `SNFCert/BC/GroupsS4C2S3.lean` (C7/R1, generados)

* `SNFCert/BC/Stage/*.lean` y `SNFCert/BC/Stage/S4Parts/*.lean`: literales y teoremas `computation = literal` para el
  modelo de `S₄` y `C₂×S₃`. Generados por el generador en Lean `SNFCert/BC/StageGen.lean` (`regen_stage.sh`). Cabecera
  `-- GENERATED by SNFCert/BC/StageGen.lean (…)`. **NO PROBADO** (necesita `lake env lean --run`).
* `SNFCert/BC/GroupsS4C2S3.lean`: listas de elementos de `S₄` y `C₂×S₃`. Generado por `gen_group_enums.py`.
  **SÍ**: regenerado byte a byte (`git status` limpio).

---

## 5. `docs/reports/*_data/` y `*_evidence/` (salidas guardadas)

Son salidas de comandos, no datos de entrada. Ninguna se usa en Lean. Resumen de lo que hay:

### 5.1 `docs/reports/R1_data/` (R1: rendimiento de Lean)

| Fichero | Contenido | Estado |
|---|---|---|
| `build_profile_clean.tsv` | Tabla `module wall_s peak_rss_gb rc` de un `lake build` por módulo (`profile_build.py`). Ej.: `SNFCert.Core 12.0 7.04 0`. | Datos, legible |
| `build_profile_clean_part2.tsv`, `build_profile_after*.tsv` | Lo mismo para otros tramos o para la versión después de los cambios de R1 | Datos |
| `axioms_after_step2.txt`, `…step3.txt`, `…step6.txt` | Salida de `#print axioms` de los teoremas principales tras cada paso de R1. Todos dicen `[propext, Classical.choice, Quot.sound]`. | Datos |
| `S4_stage_profile*.txt`, `C2xS3_stage_profile_by_phase.txt`, `S4_stage_profile_inline.txt` | Perfiles de la etapa `S4`/`C2xS3` (tiempo y memoria por fase, generados durante R1). Script exacto: **NO VERIFICADO** | Datos (el de C2xS3 pesa 934 KB) |
| `symbol_counts.txt` | Salida de `count_symbols.py` para varios grupos (empieza con `$ python3 scripts/count_symbols.py S3 2`) | Datos (**SÍ** reproducido: `S4 n=2 … #symbols=107`) |
| `logs/*.log` (**48 ficheros**) | Pensados como registros de `lake build` por módulo | **Todos tienen 0 bytes** (`find … -empty` = 48). El registro está vacío en el repositorio: no hay nada que leer en ellos. Verificado. |

Nota sobre `build_profile_clean.tsv`: los picos de memoria vienen de `memprof.py`, que **solo funciona en Linux**
(`/proc`); las cifras son de la máquina de la nube.

### 5.2 `docs/reports/R2_evidence/` (R2: revisión de la librería Julia)

| Fichero | Contenido |
|---|---|
| `bench_he7.txt` | Tiempos de `bc()` para He₇ n=3 (baseline 54,4 s; parche v4 2,97 s), con el mismo resultado |
| `bench_patch_levels.txt` | Comparativa de niveles de parche (v1…v6) |
| `compare_all_baseline_vs_v6.txt` | Comparación total/sumando por sumando de la línea base y v6 (`compare_all.jl`) |
| `gap_timed_S7_S8.txt`, `gap_timed_S9.txt` | Tiempos de la parte GAP (`run_timed.sh`) |
| `he11_run_killed.txt` | `[memtime] rc=-9 wall=115.4s peakRSS=6.47 GB`: la ejecución de He₁₁ terminó con `rc=-9` (SIGKILL, a los 115 s, con 6,47 GB de pico; la causa exacta no está en el fichero) |
| `maxcoef_elimination.txt` | Mayor coeficiente observado en la eliminación (`maxcoef.jl`) |
| `oscar_install_failure.txt` | Registro del intento de instalar OSCAR en la nube (falló) |
| `phase_profile_baseline.txt` | Perfil de fases de `bc()` (línea base) |
| `validate_nooscar_baseline.txt` | Salida de `validate_nooscar.jl`: `[ OK ]  BC_2(S3)  Z/2 …` |

Estos ficheros son **medidas de la nube (Linux)** y del shim sin Oscar; no son comparables con los tiempos del Mac del
estudiante (lo dice `docs/patches/julia/README.md`).

### 5.3 `docs/reports/R1_data/logs` y `experiments/hexprobe/logs`

`experiments/hexprobe/logs/` tiene 24 ficheros (C3): `audit.txt`, `axioms.txt`, `check_*.log`, `smith_*.log`, etc. Son
registros de la sonda de `hex`; no los revisé uno a uno (NO VERIFICADO su contenido).

---

## 6. Resumen de comprobaciones de igualdad (generado = fuente)

Todas se hicieron en el worktree y sin escribir fuera de él. "Byte a byte" = `cmp` o `git status` limpio.

| Comprobación | Comando | Resultado |
|---|---|---|
| Dense `Snf.lean` | `python3 scripts/export_snf.py --ctor certs/snf_certificates.txt X.lean` + `cmp` | **igual** |
| Dense `C2S3.lean` | `… --ctor certs/c2s3_certificate.txt` + `cmp` | **igual** |
| Dense `BCModelS3.lean` | `… certs/bc_model_s3_n2.txt` (sin `--ctor`) + `cmp` | **igual** |
| Sparse (8 de 10) | `python3 scripts/export_snf_sparse.py OUT certs/…` + `cmp` | **igual** |
| Sparse `S3`, `S4` | idem, entrada `snf_certificates.txt` | **igual salvo la cabecera** |
| Sparse desde `Snf.lean` | `export_snf_sparse.py OUT SNFCert/Data/Snf.lean` | **FALLA** (`Int.negSucc`) |
| Modular `P2R2N2L2`, `P3R2N2L3` | `python3 -m scripts.modcert.export_lean P R N L` + `git status` | **igual** |
| Modular `P2R3N3L2` | idem | **distinto** por defecto; **igual** con `--no-certA` |
| `data/modcert/*` (20 certificados) | `python3 -m scripts.modcert.make_data` + `git status` | **igual** |
| `GroupsS4C2S3.lean` | `python3 scripts/gen_group_enums.py` + `git status` | **igual** |
| Oráculo S₃ n=2 | `export_direct_symbols.jl S3 2` + `cmp` | **igual** |
| `certs/c2s3_certificate.txt` (A,U,V,D) | `gen_c2s3_cert.jl` + `diff` | **igual** en A,U,V,D; faltan `Uinv`/`Vinv` en la regeneración |
| `certs/snf_certificates.txt` (bloques S₃ A,U,V,D, líneas 2–42) | `gen_cert.jl S3 2` + `cmp` | **igual** |
| Stage `SNFCert/BC/Stage/*.lean`, `Sparse/BCModelS4` desde Lean | — | NO PROBADO (necesita Lean) |
