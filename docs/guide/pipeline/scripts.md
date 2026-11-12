# Scripts del repositorio

> **Estado vigente (12 nov 2026):** la hoja canónica es [`docs/STATUS.md`](../../STATUS.md). Este archivo se escribió antes (5–6 nov) y conserva filas históricas; si dice otra cosa, vale STATUS.
> Script posterior a esta guía: `scripts/bc_direct_indep.py` (oráculo independiente de la definición directa que corre en el CI, gate «tercer oráculo»); `audit_bc_py.py` es la implementación independiente de la auditoría C8.

Tabla de **todos** los scripts que están en el repositorio (`scripts/`, `scripts/modcert/`, `scripts/r2/`, y los de
`experiments/`). Para cada uno: qué hace, con qué lenguaje, qué lee y qué escribe, el comando exacto, cuánto tarda, si
necesita Julia/OSCAR/GAP, qué tarea lo creó, si **Lean depende de su salida**, y qué comprobé yo.

Leyenda de la columna **Verificado**:

* **SÍ** = lo ejecuté en este Mac; la salida que cito está en la fila o en `reproduce.md`.
* **SÍ (con fallo)** = lo ejecuté y **falla** en este Mac; el fallo está descrito.
* **NO PROBADO** = no lo ejecuté. Motivo indicado: coste (builds de Lean, minutos de Julia), necesita un proyecto Lean
  compilado en este worktree (no lo hay: el worktree no tiene `.lake/`), o falta una herramienta (`gap`, `timeout`, `/proc`).

Entorno en el que probé (2026-11-04): macOS (Darwin 25.6.0, arm64), Python 3.14.7 (`/opt/homebrew/bin/python3`),
Julia 1.12.4 (`~/.juliaup`), con OSCAR y GAP_jll instalados en `~/.julia/packages`; **no hay** binario `gap` en el PATH; `lake`/`lean`
v4.35.0 en `~/.elan`. El Mac estaba compartido con otras sesiones (varios procesos `lean` y `lake build` activos), así que
no ejecuté ningún build de Lean. Todos los comandos se ejecutaron desde la raíz del worktree (`docs/guide/…` no
modifica nada del repositorio; los únicos ficheros que se regeneraron se restauraron con `git checkout`).

Leyenda de **Lean depende**:

* **Sí (directo)**: su salida es importada por un módulo de `SNFCert/`.
* **Sí (indirecto)**: su salida pasa por otro script antes de llegar a Lean.
* **No**: comprobación, medición, auditoría o documentación; ningún módulo Lean la importa.

---

## 1. Certificados Julia → texto → Lean (`scripts/` de primer nivel)

| Script | Lang | Propósito | Entrada → salida | Comando | Tiempo | Julia/OSCAR/GAP | Creado en | Lean depende | Verificado |
|---|---|---|---|---|---|---|---|---|---|
| `gen_cert.jl` | Julia | Genera un certificado SNF para `BC_n(G)` con el código del estudiante (`include` de `~/Groups/bc/BurnsideC.jl`, solo lectura) y lo escribe en formato `certs/*.txt` (con `Uinv`, `Vinv`). Afirma `U*A*V=D`, forma de Smith y el grupo contra el valor del paper si se pasa. | `~/Groups/bc` → fichero `OUT` (p. ej. `certs/s5_n2.txt`) | `julia --project=/Users/juancagc/Groups/bc scripts/gen_cert.jl S3 2 OUT.txt` | 44 s para S₃ n=2 (incluye carga de OSCAR); S₆ n=2 mucho más (ver `certs/gen_more.log`) | **Sí** (Julia + OSCAR) | pre-PR (`80ad49e`, entró vía PR #1) | Sí (indirecto) | **SÍ**: S₃ n=2 → bloques `A`, `U`, `V`, `D` (líneas 2–42) idénticos byte a byte a los de `certs/snf_certificates.txt`; el grupo `Z/2` coincide. Los `Uinv`/`Vinv` que añade no están en ese fichero |
| `gen_c2s3_cert.jl` | Julia | Versión del anterior fijada a C₂×S₃ (la primera ejecución); incluye copias de `presentation` y `checks` de `bc/verify_certificates.jl`. | `~/Groups/bc` → `certs/c2s3_certificate.txt` (escribe solo `A,U,V,D`) | `julia --project=/Users/juancagc/Groups/bc scripts/gen_c2s3_cert.jl OUT.txt` | 54 s | **Sí** | pre-PR (`80ad49e`) | Sí (indirecto) | **SÍ**: los bloques `A,U,V,D` (223 líneas) son idénticos a los de `certs/c2s3_certificate.txt`; el fichero committed tiene además `Uinv`/`Vinv` (de `gen_cert.jl`). Log: `certs/c2s3_run.log` |
| `gen_more_certs.sh` | sh | Lote de `gen_cert.jl` para S₅, A₅, D₅, D₇, S₆ (escribe **directamente** en `certs/`). | `certs/` (sobrescribe) | `bash scripts/gen_more_certs.sh` | minutos (S₆ es el más caro) | **Sí** | pre-PR (`d1bcf30`) | Sí (indirecto) | NO PROBADO (sobrescribiría `certs/`; ejecutar `gen_cert.jl` caso a caso a una carpeta temporal) |
| `direct_stats.jl` | Julia | Imprime número de símbolos y relaciones de la definición directa `bc_direct` para grupos pequeños (C3, C4, S3, D5, S4, C2×S3). Solo imprime. | `~/Groups/bc` → stdout | `julia --project=/Users/juancagc/Groups/bc scripts/direct_stats.jl` | desconocido (no medido) | **Sí** | pre-PR (`d1bcf30`) | No | NO PROBADO |
| `export_direct_symbols.jl` | Julia | **Oráculo**: exporta los símbolos `(H,Y,β)` de `bc_direct` en forma canónica (permutaciones como listas de imágenes, caracteres como exponentes de ζ_D). | `~/Groups/bc` → `certs/oracle/direct_symbols_*.txt` | `julia --project=/Users/juancagc/Groups/bc scripts/export_direct_symbols.jl S3 2 OUT.txt` | 37 s (S₃ n=2) | **Sí** | pre-PR (`d1bcf30`) | No (lo usa `compare_symbols.py`) | **SÍ**: S₃ n=2 regenerado = `certs/oracle/direct_symbols_S3_n2.txt` **byte a byte** |
| `theta_check.jl` | Julia | Prueba del término Θ₂ de la fórmula (4.2): compara `bc_direct` con `bc` (Teorema 5.2) en C₃×C₃, C₂×C₄, C₂×C₂, C₂×C₆ para n=2,3 (hallazgo F1 de C8). | `~/Groups/bc` → stdout | `julia --project=/Users/juancagc/Groups/bc scripts/theta_check.jl` | 54 s | **Sí** | `746dd77` (seguimiento de C8; entró vía merge de R5) | No | **SÍ**: 8 de 8 casos `AGREE` (p. ej. `C2xC4 n=2 … (Z/2)^7 × Z^6 … AGREE`), código 0 |
| `export_snf.py` | Python 3 | **Exportador de producción**: `certs/*.txt` (bloques `A U V D [Uinv Vinv]`) → módulo Lean con listas `List (List Int)`. Añade `Uinv`/`Vinv` con fracciones exactas si faltan. Comprueba formas y `U·A·V=D` en Python (no es prueba). Con `--ctor` escribe `Int.negSucc k` en vez de `-k`. | `certs/X.txt` → `SNFCert/Data/X.lean` | `python3 scripts/export_snf.py [--ctor] certs/X.txt SNFCert/Data/X.lean` | < 1 s | No | Fase 0 (`d206737`) | **Sí (directo)** | **SÍ**: `--ctor` regenera `SNFCert/Data/Snf.lean` y `C2S3.lean` **byte a byte**; sin `--ctor`, `BCModelS3.lean` idéntico |
| `export_snf_sparse.py` | Python 3 | **Exportador disperso** (C1): listas de `(columna, valor)` por fila; calcula `T = U·A`; nombre del módulo = nombre del bloque o del fichero. Reutiliza el parser de `export_snf.py`. Entrada `.txt` **o** un `.lean` denso antiguo. | `certs/*.txt` (y/o `SNFCert/Data/*.lean`) → `OUTDIR/<Nombre>.lean` | `python3 scripts/export_snf_sparse.py SNFCert/Data/Sparse certs/a5_n2.txt …` | < 1 s por fichero | No | C1 (PR #3) | **Sí (directo)** | **SÍ (con fallo)**: con `certs/*.txt` regenera **byte a byte** A5, D5, D7, S5, S6, C2xS3, BCModelC2xS3, BCModelS4; S3 y S4 coinciden salvo la cabecera (`from snf_certificates.txt` vs `from Snf.lean`). **Falla** si la entrada es `SNFCert/Data/Snf.lean` (`ValueError: invalid literal for int() … 'Int.negSucc'`), porque ya no sabe leer `Int.negSucc` |
| `snf_py.py` | Python 3 | **Producción de SNF en Python** (no confiable): dada una matriz (salida de `Dump.lean` o un bloque `A` de `certs/`), escribe un fichero de certificado con `U`, `V`, `D`, `Uinv`, `Vinv` y cadena de divisibilidad. Comprueba `U·A·V=D` en Python. | `matrix.txt` **o** `certs/X.txt --from-cert` → `certs/bc_model_*.txt` | `python3 scripts/snf_py.py --from-cert certs/snf_certificates.txt OUT.txt --name S3check --nn 2` | < 1 s (S₃) | No | C2 (PR #2) | **Sí (indirecto)** | **SÍ** con `--from-cert` (imprime `A is 10x7; free rank 0, torsion invariants [2]`). Modo "matriz de Lean": NO PROBADO (necesita `Dump.lean`) |
| `regen_bc_data.sh` | bash | Pipeline del modelo Lean de S₃: `Dump.lean` (Lean) → `snf_py.py` → `certs/bc_model_<g>_n<n>.txt` → `export_snf.py` → `SNFCert/Data/<Nombre>.lean`. | Lean → `certs/` → `SNFCert/Data/` | `bash scripts/regen_bc_data.sh S3 2 BCModelS3` | necesita un build de Lean (minutos) | No (Julia), **sí Lean** | C2 (PR #2) | Sí (directo) | NO PROBADO (necesita `lake env lean --run SNFCert/BC/Dump.lean` en un proyecto compilado) |
| `regen_bc_sparse.sh` | bash | Igual que el anterior pero exporta a **formato disperso** `SNFCert/Data/Sparse/<Nombre>.lean`. | Lean → `certs/` → `SNFCert/Data/Sparse/` | `bash scripts/regen_bc_sparse.sh C2xS3 2 BCModelC2xS3` | minutos | No (Julia), **sí Lean** | C7 (PR #6) | Sí (directo) | NO PROBADO (idem) |
| `gen_group_enums.py` | Python 3 | Genera `SNFCert/BC/GroupsS4C2S3.lean`: listas completas de elementos de S₄ y C₂×S₃ (orden por lista de imágenes, la del oráculo). Lean vuelve a comprobar integridad y homomorfismo. No tiene argumentos: la ruta de salida está fija. | (nada) → `SNFCert/BC/GroupsS4C2S3.lean` (sobrescribe) | `python3 scripts/gen_group_enums.py` (desde la raíz) | < 1 s | No | C2 (`bbd3c7d`, PR #2) | **Sí (directo)** | **SÍ**: regenera el fichero **byte a byte** (`git status` limpio) |
| `count_symbols.py` | Python 3 | Cuenta, desde la definición directa, símbolos, filas (C), (V), (B2) y subgrupos: mide el coste de la prueba por etapas. | `GRUPO N` → stdout | `python3 scripts/count_symbols.py S4 2` | < 1 s | No | R1 (PR #14) | No | **SÍ**: S₄ n=2 → `107` símbolos, `2568` filas crudas, `442` filas (C) distintas, `≤ 542` filas tras `dropTrivialRows` (coincide con el docstring) |
| `compare_symbols.py` | Python 3 | Prueba diferencial: compara los símbolos que enumera Lean con el oráculo de Julia (multiconjunto, con cabeceras `#`). Código de salida 0 si son iguales. | `LEAN_OUT ORACLE [N]` → stdout, código de salida | `python3 scripts/compare_symbols.py SALIDA_LEAN certs/oracle/direct_symbols_S3_n2.txt 11` | < 1 s | No | C2 (PR #2) | No | **SÍ**: `OK Lean=11 oracle=11` con el oráculo regenerado; **y** da código 1 al comparar S₃ n=2 con S₃ n=3 (prueba de que detecta diferencias) |
| `run_symbol_tests.sh` | bash | Ejecuta `Dump.lean … symbols` para S₃ n=2,3, C₃, S₄, C₂×S₃ y llama a `compare_symbols.py` con el oráculo. | Lean → `compare_symbols.py` | `bash scripts/run_symbol_tests.sh` | minutos (Lean) | No, **sí Lean** | C2 (PR #2) | No | NO PROBADO (necesita Lean) |
| `check_cokernels.sh` | bash | Cokernel del modelo Lean (`Dump.lean … matrix`) frente a los valores anotados de Julia (`free=… tors=[…]`). | Lean → `snf_py.py` → stdout | `bash scripts/check_cokernels.sh` | minutos (Lean) | No, **sí Lean** | C2 (PR #2) | No | NO PROBADO (necesita Lean) |
| `cloud_bootstrap.sh` | bash | Preparación idempotente de un contenedor Linux: instala `elan`, `lake exe cache get`, `lake build SNFCert.Core`. Pensado para las sesiones en la nube. | red → `~/.elan`, caché de Mathlib | `bash scripts/cloud_bootstrap.sh` | minutos (descarga) | No | pre-PR (`d1bcf30`) | No | NO PROBADO (en este Mac ya hay toolchain; y es el paso de Linux) |
| `timeit.py` | Python 3 | Cronometra `lake env lean FICHERO` por fichero con tiempo límite (sustituto de `timeout`, que **no existe en macOS**). | ficheros `.lean` → stdout | `python3 scripts/timeit.py 600 SNFCert/X.lean` | depende del fichero | No | Fase 0 (`d206737`) | No | NO PROBADO (requiere el proyecto Lean compilado en este worktree; no lo hay) |
| `memtime.py` | Python 3 | Ejecuta un comando con límite de tiempo y da tiempo y pico de memoria de los hijos (`RUSAGE_CHILDREN`). | comando → stderr | `python3 scripts/memtime.py 600 lake env lean FICHERO` | — | No | C7 (PR #6) | No | **SÍ, con fallo de unidades**: en macOS `ru_maxrss` viene en **bytes**, pero el script lo divide por 1024² y lo etiqueta «GB». Para `python3 -c "print(1)"` imprime `peakRSS=14.39 GB`; el valor real es ≈ 14 MB (15 335 424 bytes en el mismo intérprete). En Linux (KB) sí es correcto |
| `memprof.py` | Python 3 | Muestrea `/proc` cada 0,2 s para el árbol de procesos: RSS, anónimo y de fichero (Mathlib `.olean`). | comando → stderr | `python3 scripts/memprof.py 600 lake build …` | — | No | R1 (PR #14) | No | **SÍ (con fallo)**: en macOS `FileNotFoundError: '/proc'`. Solo funciona en Linux |
| `profile_build.py` | Python 3 | Compila módulo a módulo (`lake build <Módulo>`) en orden topológico y anota tiempo y RSS por módulo. `--clean` borra `.lake/build` del proyecto. | proyecto → `OUT.tsv` | `python3 scripts/profile_build.py OUT.tsv [--clean] [Módulo…]` | **horas** en el proyecto completo | No, **sí Lean** | R1 (PR #14) | No | NO PROBADO (un build completo es caro y el Mac es compartido) |
| `audit_reparse.py` | Python 3 | **Auditoría C5**: re-parsea los `SNFCert/Data/*.lean` con un parser independiente, comprueba formas, `U·A·V=D`, `U·Uinv=I`, `V·Vinv=I`, diagonalidad y compara con `certs/*.txt`. | `SNFCert/Data/*.lean` (+ `--cert NOMBRE=certs/X.txt`) → stdout | `python3 scripts/audit_reparse.py --cert C2xS3=certs/c2s3_certificate.txt` | < 1 s | No | C5 (PR #1) | No | **SÍ (con fallo)**: procesa `BCModelS3.lean` (OK) y **falla** con `ValueError … 'Int.negSucc'` en los ficheros generados con `--ctor`. Hay que arreglar el parser antes de usarlo como auditoría |
| `check_tex_names.py` | Python 3 | Comprueba que cada `\lean{SNFCert.…}` de `paper/writeup.tex` existe como declaración (heurística por texto, sin Lean). | `paper/writeup.tex` → stdout, código 1 si falta algún nombre | `python3 -I scripts/check_tex_names.py paper/writeup.tex` | < 1 s | No | C6 (PR #7) | No | **SÍ**: código 0 |
| `test_bc52.py` | Python 3 | Suite de tests de `bc52.py`: álgebra entera frente a `audit_bc_py.py`; valores de `BC_n(G)` del repo de Julia (`validation_output.txt`, `REPORT.md`); con `--audit`, Teorema 5.2 frente a la definición directa en grupos de orden ≤ 24. | (nada) → stdout | `python3 scripts/test_bc52.py --all` | 43 s | No | R3 (PR #13) | No | **SÍ**: `185 checks, 0 failures, 43s`, código 0 |

---

## 2. Modelo `BC_n(G)` y auditoría (C2, C7, C8, C9)

| Script | Lang | Propósito | Entrada → salida | Comando | Tiempo | Julia/OSCAR/GAP | Creado en | Lean depende | Verificado |
|---|---|---|---|---|---|---|---|---|---|
| `audit_bc_py.py` | Python 3 | **Tercera implementación independiente** de la definición directa de `BC_n(G)` (solo biblioteca estándar, fuerza bruta). Subcomandos: `symbols`, `coker`, `hnf`, `table`, `sensitivity`, `groupfacts`, `theta`, `thetacond`, `mutants`, `cyclic`, … | `GRUPO N` → stdout | `python3 -I scripts/audit_bc_py.py table` (y `groupfacts`, `theta`, …) | `groupfacts`/`table`: < 1 s; el lote completo `run_c8_audit.sh py`: 14 s | No | C8 (PR #5) | No | **SÍ**: `groupfacts`, `table` (S₄ n=2: 107 símbolos, `(Z/2)^3`; C₂×S₃ n=2: `(Z/2)^5 × Z/4`), `cyclic` (C₃…C₁₃). Ver `docs/guide/pipeline/reproduce.md` §4 |
| `run_c8_audit.sh` | bash | Ejecuta la auditoría C8: parte Python (`groupfacts table sensitivity sensitivity-extra theta thetacond mutants cyclic`) y parte Lean (`lake build SNFCert.BC.AuditC8 …`, opcional). | `py`, `lean` o `all` → stdout | `bash scripts/run_c8_audit.sh py` | py: 14 s; lean: ~10 min (según el propio script) | No | C8 (PR #5) | No | **SÍ (parte py)**: código 0, 14 s. Parte `lean`: NO PROBADO |
| `audit_compare_lean.py` | Python 3 | Compara el modelo Lean (`SNFCert/BC/Dump.lean` / `AuditC8Main.lean`) con `audit_bc_py.py`: símbolos, HNF de la red de relaciones y cokernels. | `LEAN[=PY]:n …` → stdout | `python3 scripts/audit_compare_lean.py S3:2 C3:2 S4:2 C2xS3:2` | minutos (llama a Lean) | No | C8 (PR #5) | No | NO PROBADO (necesita `lake build` de `SNFCert.BC.AuditC8`) |

---

## 3. Teorema 5.2 en Python y tablas (R3)

| Script | Lang | Propósito | Entrada → salida | Comando | Tiempo | Julia/OSCAR/GAP | Creado en | Lean depende | Verificado |
|---|---|---|---|---|---|---|---|---|---|
| `bc52.py` | Python 3 | Calcula `BC_n(G) = ⊕ B_n(H)/C_(H,Y)` (Teorema 5.2) con aritmética entera exacta. Grupos por tabla de multiplicación. | `GRUPO N [N…]` → stdout | `python3 scripts/bc52.py S4 2` | < 0,1 s (S₄) | No | R3 (PR #13) | No | **SÍ**: `S4: \|G\|=24, 11 classes [H,Y]` y `BC_2(S4) = (Z/2)^3` |
| `bc_groups.py` | Python 3 | Biblioteca de grupos finitos (tablas de multiplicación): `C<n>`, `D<n>`, `Dic<n>`, `S<n>`, `A<n>`, productos, cocientes… | (biblioteca) | importado por `bc52.py`, `bc_table.py`, `test_bc52.py` | — | No | R3 (PR #13) | No | SÍ (indirectamente, vía `test_bc52.py --all`) |
| `bc_table.py` | Python 3 | Calcula `BC_n(G)` para ~255 grupos en paralelo y escribe `data/bc_table.csv` y `data/group_invariants.csv`. Un estado distinto de `ok` significa «no alcanzado», **nunca cero**. | grupos → `--out`, `--inv` | `python3 scripts/bc_table.py --only S3 --jobs 1 --out X.csv --inv Y.csv` | minutos (todo el conjunto: NO PROBADO) | No | R3 (PR #13) | No | **SÍ (con fallo)**: en macOS el worker falla al fijar `RLIMIT_AS` (`ValueError: current limit exceeds maximum limit`, línea 99: `resource.setrlimit`) y `multiprocessing` **no termina**: 193 errores y bloqueo tras 212 s (hubo que matarlo). No se puede usar en macOS sin cambiar el script |
| `bc_pass2.py` | Python 3 | Segunda pasada: reintenta los pares `not_reached` de `bc_table.py` con más presupuesto y fusiona filas. | `data/bc_table.csv` → `data/bc_table.csv` | `python3 scripts/bc_pass2.py --jobs 3` | horas (según `--minutes`) | No | R3 (PR #13) | No | NO PROBADO. Usa `bc_table.init_worker` como inicializador del `Pool` (línea 90): por el código, fallará igual que `bc_table.py` en macOS (inferencia, no ejecutado) |
| `bc_explore.py` | Python 3 | Tests de conjeturas/patrones sobre `data/bc_table.csv`: secciones `cd`, `conj42`, `vanishing`, `dihedral`, `cyclic`, `abelian`. Imprime markdown (el informe R3 cita esa salida). | `data/bc_table.csv` → stdout | `python3 scripts/bc_explore.py cd` | < 1 s (sección `cd`) | No | R3 (PR #13) | No | **SÍ** (sección `cd`): `cdQ-complete: 155`, sin contraejemplos. Resto de secciones NO PROBADO |

---

## 4. Teorema 5.2 vs. definición directa: comprobaciones R4

| Script | Lang | Propósito | Entrada → salida | Comando | Tiempo | Julia/OSCAR/GAP | Creado en | Lean depende | Verificado |
|---|---|---|---|---|---|---|---|---|---|
| `r4_check_mobius.py` | Python 3 | Fuerza bruta de la Lema 2.1 y Corolario 2.2 (función de Möbius del retículo de subgrupos) sobre grupos abelianos pequeños. | (nada) → stdout | `python3 -I scripts/r4_check_mobius.py` | < 1 s | No | R4 (PR #9) | No | **SÍ**: `all checks passed` |
| `r4_extra_vanishing.py` | Python 3 | ¿Es (4.3) consecuencia de (C), (V), (B2)? Añade (4.3) como filas y compara redes. | `GRUPO:N …` → stdout | `python3 -I scripts/r4_extra_vanishing.py S3:2` | < 1 s | No | R4 (PR #9) | No | **SÍ**: S₃ n=2 `lattice unchanged by (4.3): True`, coker `Z/2`; «(4.3) is a consequence … in ALL tested cases» |
| `r4_psi_check.py` | Python 3 | Comprueba en la presentación del modelo: Ψ∘Φ = Φ∘Ψ = Id, Ψ(R_BC) ⊆ R_BC′, Φ(R_BC′) ⊆ R_BC, para grupos pequeños. `--mutant` introduce fallos a propósito. | (casos por defecto) → stdout | `python3 -I scripts/r4_psi_check.py` | 2 s | No | R4 (PR #9) | No | **SÍ**: `ALL OK` (C₂×S₃, C₃×C₃, C₂×C₄ con n=3) |
| `r4_psi_s3.py` | Python 3 | Isomorfismo explícito entre el modelo Lean de S₃ (`certs/bc_model_s3_n2.txt`, 26×11) y el Teorema 5.2 (`certs/snf_certificates.txt`, bloque S₃, 10×7). Verifica en Python `A1·Q = P1·A2`, `A2·R = P2·A1`, `R·Q = 1 + M·A2`, `Q·R = 1 + N·A1`. `--lean` escribe `SNFCert/Roadmap/PsiS3Data.lean`. | `certs/…` → stdout (y `--lean` → Lean) | `python3 -I scripts/r4_psi_s3.py` (con `--lean`: NO PROBADO) | < 1 s | No | R4 (PR #9) | Sí (directo) con `--lean` | **SÍ** sin `--lean`: `verified in Python: A1 Q = P1 A2, …`. Con `--lean`: NO PROBADO (sobrescribiría `PsiS3Data.lean`) |

---

## 5. Módulos `GL_r(F_p)` (R6): `scripts/modcert/`

Librería y producción. Los **tests** y `check_all` son la prueba práctica; el enunciado está en `bn.py`.

| Script | Lang | Propósito | Entrada → salida | Comando | Tiempo | Julia/OSCAR/GAP | Creado en | Lean depende | Verificado |
|---|---|---|---|---|---|---|---|---|---|
| `__init__.py` | Python | Paquete; documenta el reparto de confianza (`bn.py` = enunciado; `intlin.py` = auxiliar). | — | — | — | No | R6 (PR #11) | — | — |
| `bn.py` | Python | **El enunciado de R6**: símbolos, matriz de relaciones `R` de `B_n(F_p^r)` y la acción de `GL_r(F_p)`. Revisado a mano (`REVIEW:`). | biblioteca | importado | — | No | R6 (PR #11) | Indirecto (define lo que certifican los datos) | SÍ (indirecto: 31 tests) |
| `fplin.py` | Python | Álgebra lineal exacta sobre `F_l` y `ℚ` (RREF, productos). Parte **confiable** del checker: mantenerla pequeña. | biblioteca | importado | — | No | R6 (PR #11) | No | SÍ (indirecto) |
| `intlin.py` | Python | Cokernel entero exacto (eliminación + Smith) para comparar `bn.py` con los números de Julia (`REPORT.md`). Auxiliar no confiable. | biblioteca | importado | — | No | R6 (PR #11) | No | SÍ (indirecto: `test_validate_bn`) |
| `modules.py` | Python | Módulo `M ⊗ F_l` (o `⊗ ℚ`) a partir de `R`; representaciones `ρ_g`. | biblioteca | importado | — | No | R6 (PR #11) | No | SÍ (indirecto) |
| `norton.py` | Python | Criterio de irreducibilidad de Norton y su certificado (lado checker). | biblioteca | importado | — | No | R6 (PR #11) | No | SÍ (indirecto: `check_all`) |
| `slp.py` | Python | Programas en línea recta para elementos del álgebra (para `a` de Norton). | biblioteca | importado | — | No | R6 (PR #11) | No | SÍ (indirecto) |
| `produce.py` | Python | **Productor no confiable**: búsqueda tipo MeatAxe de series de composición y certificados de Norton sobre `F_l`. | biblioteca | importado por `cert_b.py`, `make_data.py` | — | No | R6 (PR #11) | No | SÍ (indirecto: el checker re-verifica la salida) |
| `steinberg.py` | Python | Módulo de Steinberg de `GL_r(F_p)` sobre `F_l` desde su definición (flags). | biblioteca | importado por `cert_st.py` | — | No | R6 (PR #11) | No | SÍ (indirecto: `test_cert_b_st_chars`) |
| `cert_a.py` | Python | Certificado A: la acción de `GL_r(F_p)` preserva la red de relaciones (`R·P_g = X_g·R`, `X_g` = permutación). Formato de texto en la cabecera. | biblioteca + formato | importado | — | No | R6 (PR #11) | No (su salida se exporta con `export_lean.py`) | SÍ (indirecto: `test_cert_a`) |
| `cert_b.py` | Python | Certificado B: serie de composición de `M ⊗ F_l` con certificados de Norton en cada factor. | biblioteca + formato | importado | — | No | R6 (PR #11) | No | SÍ (indirecto: `test_cert_b_st_chars`, `check_all`) |
| `cert_st.py` | Python | Certificado de Steinberg (`p = l = 2` y en principio cualquier `p = l`), con torsión por `det^j`. | biblioteca + formato | importado | — | No | R6 (PR #11) | No | SÍ (indirecto) |
| `chars.py` | Python | Certificado de caracteres para `B_2(F_3^2) ⊗ ℚ` como `GL_2(F_3)`-módulo, exacto en racionales. | `python3 -m scripts.modcert.chars` → stdout | `python3 -m scripts.modcert.chars` | < 1 s | No | R6 (PR #11) | No | **SÍ**: la salida es idéntica a `data/modcert/chars_p3.txt` |
| `check_all.py` | Python | **Verificador de todo `data/modcert/`** desde cero (lee solo los ficheros y `bn.py`). | `data/modcert/*.txt` → stdout | `python3 -m scripts.modcert.check_all` | 20 s | No | R6 (PR #11) | No | **SÍ**: `all certificates verified`, código 0 |
| `make_data.py` | Python | **Productor** de `data/modcert/*.txt` (certificados A, B, St para varios `(p,r,n,l)`); escribe `CHECK_LOG`/`MAKE_LOG`. | → `data/modcert/` | `python3 -m scripts.modcert.make_data` | 8 s | No | R6 (PR #11) | No | **SÍ**: regenera los 20 certificados (`certA_*`, `certB_*`, `certSt_*`) de `data/modcert/` **byte a byte** (`git status` limpio). No reescribe `MAKE_LOG.txt`/`CHECK_LOG.txt` (esos logs son históricos) |
| `evidence.py` | Python | Tabla de evidencia (exploración): estructura `ℤ` de `B_n(F_p^r)`, `d = dim B/pB`, divisibilidad por `p^{r(r-1)/2}`, sumandos libres sobre el Sylow `U`. | → stdout (`data/modcert/evidence_table.txt`) | `python3 -m scripts.modcert.evidence` | desconocido | No | R6 (PR #11) | No | NO PROBADO (exploratorio, varios casos grandes) |
| `trace_distinguish.py` | Python | Prueba por trazas de que `M ⊗ F_l` no es isomorfo a `St`. Admite `P R N L` como argumentos. | `P R N L` → stdout | `python3 -m scripts.modcert.trace_distinguish 3 2 3 3` (y `3 3 4 3`, `2 3 3 2`) | < 1 s por caso | No | R6 (PR #11) | No | **SÍ**, con el caso correcto: las tres ejecuciones juntas reproducen `data/modcert/trace_distinguish_p3.txt` byte a byte. **Aviso**: `3 2 2 3` falla con `IndexError` (no es un caso válido de ese script) |
| `export_lean.py` | Python | **Exportador a Lean** de las instancias `SNFCert/Modular/Data/P<p>R<r>N<n>L<l>.lean`: Certificado A (`decide +kernel`), cadena (B) y reducción. `--no-certA` omite la parte A. | `P R N L [--no-certA]` → `SNFCert/Modular/Data/…lean` | `python3 -m scripts.modcert.export_lean 2 2 2 2` | < 1 s | No | R6 (PR #11) | **Sí (directo)** | **SÍ**: `2 2 2 2` y `3 2 2 3` (por defecto) regeneran los ficheros **byte a byte**; `2 3 3 2` solo coincide con `--no-certA` (el fichero committed no tiene la parte A). Ver `reproduce.md` §3 |
| `tests/test_cert_a.py` | Python (unittest) | Tests de Certificado A. | → stdout | `python3 -m unittest scripts.modcert.tests.test_cert_a` | < 5 s | No | R6 (PR #11) | No | **SÍ** (parte de los 31 tests) |
| `tests/test_cert_b_st_chars.py` | Python (unittest) | Tests de Certificado B, Steinberg y caracteres. | → stdout | `python3 -m unittest scripts.modcert.tests.test_cert_b_st_chars` | ~15 s | No | R6 (PR #11) | No | **SÍ** (parte de los 31 tests) |
| `tests/test_validate_bn.py` | Python (unittest) | → stdout | Valida `bn.py` contra valores **fijados en el propio test**, con comentarios `# REPORT:` que citan `vendor/groups/bc/REPORT.md` (Julia, commit `055d1b5`). No abre ningún fichero (comprobado con `grep open(`), así que no depende de `vendor/`, que no está en el repo. | `python3 -m unittest scripts.modcert.tests.test_validate_bn` | < 5 s | No | R6 (PR #11) | No | **SÍ** (parte de los 31 tests) |

---

## 6. Harness Julia sin OSCAR y parches (R2): `scripts/r2/`

Estos scripts **no** se pueden ejecutar tal cual en este Mac: usan rutas `/home/user/burnside-snf-lean/…` de la nube y el
binario `gap`, que no está en el PATH. Se documentan para entender de dónde salen las medidas de R2.

| Script | Lang | Propósito | Entrada → salida | Comando | Tiempo | Julia/OSCAR/GAP | Creado en | Lean depende | Verificado |
|---|---|---|---|---|---|---|---|---|---|
| `shim_nooscar.jl` | Julia | Carga `BurnsideC.jl` **sin Oscar**: sustituye `using Oscar` por un stub (Smith denso propio). | biblioteca | `include(...)` desde los demás | — | No (sustituye a Oscar) | R2 (PR #12) | No | NO PROBADO (el propio R2 documenta que OSCAR no se instaló en la nube) |
| `dump_bcstructure.g` | GAP | Volcado de `BCStructure(G)` a texto que lee el shim (usa el `bc_structure.g` del estudiante). | GAP → fichero | `gap -q -b dump_bcstructure.g` (vía `run_dump.sh`) | — | **GAP** | R2 (PR #12) | No | NO PROBADO (no hay `gap`) |
| `run_dump.sh` | bash | Envoltorio de `dump_bcstructure.g` (variables `BC_DIR`, `NMIN`, `NMAX`). | `GRUPO OUT` → fichero | `bash scripts/r2/run_dump.sh "SymmetricGroup(4)" OUT.txt` | — | **GAP** | R2 (PR #12) | No | NO PROBADO (no hay `gap`; además `BC_DIR` por defecto apunta a `/home/user/…`) |
| `make_dumps.sh` | bash | Genera todos los volcados de GAP (S₃…S₉, A₅, A₆, C₂×S₃, D₄…). | → directorio | `bash scripts/r2/make_dumps.sh OUTDIR` | minutos | **GAP** | R2 (PR #12) | No | NO PROBADO |
| `bcs_timed.g` | GAP | Copia de `BCStructure` con cronómetros alrededor de cada llamada GAP (para atribuir tiempo). | GAP | `gap` vía `run_timed.sh` | — | **GAP** | R2 (PR #12) | No | NO PROBADO |
| `run_timed.sh` | bash | Ejecuta `bcs_timed.g` para un grupo y rango de `n`. | GAP | `bash scripts/r2/run_timed.sh "SymmetricGroup(7)" 1 99` | — | **GAP** | R2 (PR #12) | No | NO PROBADO |
| `smoke_nooscar.jl` | Julia | Prueba de humo de `bc` sobre un volcado. | volcado → stdout | `julia scripts/r2/smoke_nooscar.jl DUMP NAME n` | — | No (sin Oscar) | R2 (PR #12) | No | NO PROBADO (ruta `/home/user`) |
| `validate_nooscar.jl` | Julia | Subconjunto de `bc/validate.jl` `quick()` que solo necesita `bc`. | `DUMPDIR [BurnsideC.jl]` → stdout | `julia scripts/r2/validate_nooscar.jl DUMPDIR` | — | No | R2 (PR #12) | No | NO PROBADO (necesita volcados GAP) |
| `compare_all.jl` | Julia | Comparación exhaustiva línea a línea: baseline (`055d1b5`) contra un parche, totales y cada sumando. | → stdout | `julia scripts/r2/compare_all.jl patched.jl "S6:1,2,3"` | — | No | R2 (PR #12) | No | NO PROBADO (resultado citado en `docs/reports/R2_evidence/compare_all_baseline_vs_v6.txt`) |
| `compare_pruned.jl` | Julia | Comprueba el parche 0006 (poda por rango de `n`). | → stdout | `julia scripts/r2/compare_pruned.jl` | — | No | R2 (PR #12) | No | NO PROBADO (ruta `/tmp/claude-0/…`) |
| `bench_bc.jl` | Julia | Benchmark en caliente de varias variantes de `bc()`. | → stdout | `julia scripts/r2/bench_bc.jl DUMPDIR "name:n" file.jl` | — | No | R2 (PR #12) | No | NO PROBADO |
| `run_one.jl` | Julia | Una ejecución en frío de `bc()` (para medir RSS). | → stdout | `julia scripts/r2/run_one.jl X.jl DUMP NAME n` | — | No | R2 (PR #12) | No | NO PROBADO |
| `phase_profile.jl` | Julia | Dónde se va el tiempo de Julia por clase `(d, grupo de permutaciones)`. | → stdout | `julia scripts/r2/phase_profile.jl DUMP NAME n` | — | No | R2 (PR #12) | No | NO PROBADO |
| `prof_bc.jl` | Julia | Perfil estadístico de `bc()` con el paquete `Profile`. | → stdout | `julia scripts/r2/prof_bc.jl DUMP NAME n BurnsideC.jl` | — | No | R2 (PR #12) | No | NO PROBADO |
| `maxcoef.jl` | Julia | ¿Puede desbordar `Int` la eliminación por pivotes unitarios? Mide el mayor coeficiente. | → stdout | `julia scripts/r2/maxcoef.jl DUMPDIR instrumentado.jl "S8:2,3,4"` | — | No | R2 (PR #12) | No | NO PROBADO |
| `cert_rows.jl` | Julia | Cuenta filas de la presentación A si (C) se genera por clausura o por generadores. | → stdout | `julia scripts/r2/cert_rows.jl` | — | No | R2 (PR #12) | No | NO PROBADO |
| `he7_probe.jl` | Julia | Sonda de la clase He₇ (grupo de Heisenberg de orden 343). | DUMP → stdout | `julia scripts/r2/he7_probe.jl DUMP` | — | No | R2 (PR #12) | No | NO PROBADO |
| `he11_probe.jl` | Julia | Sonda de la clase de orden 11² (la que el R2 dejó morir por memoria). | DUMP → stdout | `julia scripts/r2/he11_probe.jl` | — | No | R2 (PR #12) | No | NO PROBADO (`docs/reports/R2_evidence/he11_run_killed.txt`) |
| `test_generates_equiv.jl` | Julia | Compara `generates_all` (BFS) con `generates_fast` (parche 0003). | → stdout | `julia scripts/r2/test_generates_equiv.jl` | — | No | R2 (PR #12) | No | NO PROBADO (ruta a un fichero parcheado inexistente en el repo) |

---

## 7. Experimentos (no son parte del pipeline principal)

Los experimentos están en `experiments/` y no los importa el root de Lean (salvo lo que se dice). Sus resultados están en
los informes de `docs/reports/`. Para la mayoría, **NO PROBADO**: son exploraciones de un solo uso.

### 7.1 `experiments/R5/` (R5, PR #10): matemáticas y cálculo exploratorio

Ficheros Python (31). Los `.out`, `.md`, `.txt` son salidas guardadas. El script no tiene cabecera homogénea; la
descripción viene de su docstring o, si no la tiene, de la rama. Todos: Python 3, sin Julia. **NO PROBADO** salvo lo indicado.

| Script | Propósito (según su docstring o contexto) |
|---|---|
| `bn.py` | `B_n(ℤ/m)/A` por eliminación + Smith (biblioteca estándar). Duplicado conceptual de `scripts/modcert/bn.py`. |
| `babel.py` | `B_n(H)` para `H = ∏ ℤ/m_i`, cociente opcional por automorfismos. |
| `beta_table.py` | Tabla de `B_n(H)` para `H` abeliano pequeño; `β(H) = max{n : B_n(H) ≠ 0}`. |
| `make_beta_table.py` | Reúne los `beta_*.out` en `beta_table.md`. |
| `borel_reduction.py` | Multiplicidad de `Ind_B^G(χ₁,χ₂)` en `B_2(F_p²)`: reducción de Borel/unipotente. |
| `borel_vs_pw.py` | Compara la reducción de Borel con la de Peter–Weyl: toma el código de `borel_reduction.py` hasta la línea `p = int(sys.argv[1])` y lo ejecuta con `p = 7`. |
| `S_vs_b.py` | Mismo mecanismo que `borel_vs_pw.py` (ejecuta la parte de `borel_reduction.py` previa a `p = int(sys.argv[1])`, con `p = 7`). Su salida guardada es `S_vs_b_a.out`. |
| `chars.py` | Dimensión del autoespacio `χ` de `Hom(B_2(ℤ/p), ℂ)` sobre `F_l`. |
| `derive.py` | Busca una derivación entera de mínima norma L1 en `B_2(ℤ/p)` (ILP). |
| `dp_struct.py` | Estructura de `B_2(ℤ/p)/(−1)`: ¿la torsión la generan los `x_a`? |
| `dp_torsion.py` | Hipótesis sobre la torsión de `B_2(ℤ/p)/(−1)`. |
| `dp_xa.py` | Busca `k(a)` con `x_a = k(a)·x_1` en `B_2(ℤ/p)/(−1)`. |
| `fp2.py` | Cálculo auxiliar sobre `F_p²` (usa `babel.B`). |
| `glchar.py` | Carácter de `GL_n(F_p)` sobre `B_n(F_p^n) ⊗ ℚ`, independiente del código Julia. |
| `glident.py` | Identifica constituyentes de `GL_n(F_p)`-módulos con Steinberg y series principales. |
| `glmult.py` | Multiplicidades de constituyentes de `B_2(F_p²) ⊗ ℂ` (Peter–Weyl). |
| `glmult_debug.py` | Depuración de `glmult.py` (usa numpy). |
| `glmult_scan.py` | Barrido de `glmult.py` (ejecuta su parte de cálculo). |
| `mord.py` | Estructura integral de los coinvariantes `U` de `B_2(F_p²)` (`M_ord`, `M_sw`). |
| `mord2.py`, `mord3.py`, `mord4.py`, `mord5.py` | Variantes cortas de `mord.py`: empiezan fijando `sys.argv = ['x']` y guardando el original; sin cabecera propia (leer el código para el cálculo exacto). |
| `ord_s.py` | Órdenes de elementos (usa `bn.py`). Corto, sin cabecera. |
| `rank_m.py` | Rango de la matriz `M` (usa `bn.py`). Corto, sin cabecera. |
| `units_quot.py` | Cocientes por unidades (usa `bn.py`). Corto, sin cabecera. |
| `xa_in_B2.py` | Dónde vive `x_a` en `B_2` (usa `bn.py`). Corto, sin cabecera. |
| `b3_check.py`, `b4_check.py`, `b3_vs_b2.py` | Comprobaciones de `B_3`, `B_4` frente a `B_2` (usan `bn.py`). Sin cabecera. |

Shell: `experiments/R5/cd_small_groups.sh` (ejecuta `cd_small_groups.out`). **NO PROBADO.**

### 7.2 `experiments/hexprobe/` (C3, PR #4): sonda de las librerías `hex`

Proyecto Lean **aislado** (su propio `lakefile.lean`, `lake-manifest.json`). No lo importa el root. Scripts:

| Script | Lang | Propósito | Comando | Verificado |
|---|---|---|---|---|
| `scripts/audit_closure.py` | Python | Auditoría grep del cierre de importación de `HexSmithTheory` (subconjunto vendido de hex-dev). Salida a `logs/audit.txt`. | `python3 experiments/hexprobe/scripts/audit_closure.py > experiments/hexprobe/logs/audit.txt` | NO PROBADO |
| `scripts/gen_hexdata.py` | Python | **Productor no confiable**: convierte nuestros certificados en datos `Hex.Matrix.SmithWitness`. | `python3 experiments/hexprobe/scripts/gen_hexdata.py` | NO PROBADO |
| `scripts/run_checks.sh` | bash | Cronometra `checkSmithList` (kernel) sobre los certificados de Julia. | `bash experiments/hexprobe/scripts/run_checks.sh S3 S4` | NO PROBADO (necesita `lake build` del proyecto aislado) |
| `scripts/run_smith.sh` | bash | Cronometra `by smith` (productor + kernel) vía `lake build`. | `bash experiments/hexprobe/scripts/run_smith.sh S3` | NO PROBADO |

Los `compare/our_C2xS3.lean` y `compare/our_S4.lean` son Lean (no scripts). Resultados: `docs/reports/C3_hex_probe.md`.

### 7.3 `experiments/R1/`, `experiments/R4/` (Lean, no scripts)

`experiments/R1/DedupBench.lean`, `MulBench.lean` (benchmarks Lean de R1) y `experiments/R4/RoadmapSkeleton.lean`
(esqueleto de R4). Son Lean sin scripts asociados. NO PROBADO.

---

## 8. Scripts de otros lenguajes que no están en las tablas anteriores

* `scripts/__pycache__/` (ignorado en teoría por `.gitignore`), pero **5 ficheros `.pyc` están versionados** por error
  en `scripts/__pycache__/` (2) y `experiments/R5/__pycache__/` (3). Ver `reproduce.md` §6.
* `SNFCert/BC/StageGen.lean` es un **generador escrito en Lean** (se ejecuta con `lake env lean --run`; lo llama
  `regen_stage.sh`). Su salida son los `SNFCert/BC/Stage/*.lean`. NO PROBADO.
* `SNFCert/BC/Dump.lean` es un programa Lean (`lake env lean --run SNFCert/BC/Dump.lean GRUPO N matrix|symbols`).
  Lo llaman `regen_bc_data.sh`, `check_cokernels.sh`, `run_symbol_tests.sh`. NO PROBADO.
