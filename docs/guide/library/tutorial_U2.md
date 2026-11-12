# Tutorial U2 — «Tengo un grupo, quiero `BC_n(G)`»

Historia de usuario U2 de `docs/design/library.md` §2, implementada en la fase F4. Escrito con ayuda de IA (Claude); todo lo medido
sale de los informes `docs/reports/F4_bc_cert_auto.md` y `L2L5_julia_oracle.md`. **Lo que no se ha probado está marcado.**

Resumen: das un grupo finito como **tabla de Cayley** (archivo `GROUP 1`) y un `n`; Lean te entrega un teorema

```lean
theorem BC2_S3 : Nonempty (BCModel 2 (FinGroupTable.enum BC2_S3.table BC2_S3.isGroup) ≃+ (Fin 0 → ℤ) × Π i : Fin [2].length, ZMod ([2].get i))
```

es decir, el resultado **probado desde el modelo** de la tabla. Para llamarlo `BC₂(S₃) ≃ ℤ/2` debes revisar que la tabla sea la de S₃ y que las definiciones correspondan al artículo: arXiv v1 (dic. 2021), `H ≠ 1`, `n ≥ 1`; `n = 0` y el sector trivial de 2024 quedan fuera de alcance. No se confía en Julia, OSCAR ni Python para la corrección del certificado; la identificación de la tabla con el grupo deseado sigue siendo humana.

## 0. Instalación mínima

```bash
export PATH="$HOME/.elan/bin:$PATH"
bash scripts/cloud_bootstrap.sh        # elan + caché de Mathlib + build de prueba
lake build SNFCert.Lib.BCAuto          # los comandos #bc_cert y #bc_auto
```
Para el modo oráculo hace falta **o** Julia con OSCAR **o** Python 3 (`scripts/snf_py.py`, sin dependencias). Para solo *verificar* (modo `check`,
CI) no hace falta ninguno de los dos.

## 1. El grupo: archivo `GROUP 1`

Formato en `docs/spec/formats.md`. Ejemplo mínimo (`C₃`, `tests/golden/C3.group`):

```
GROUP 1
order 3
table
0 1 2
1 2 0
2 0 1
label C3
```
La entrada (i,j) es el índice de `i*j`; **el elemento 0 es la identidad**. Las secciones opcionales `permutations`/`generators` se leen y se
comprueban pero **no entran en el enunciado** (el modelo Lean impone la relación (C) para *todos* los elementos). El orden de las filas es el
orden de los elementos; otro orden da otra tabla (otra matriz; ver «Límites»).

Cómo obtener el archivo con Julia/OSCAR (no confiable; Lean vuelve a decidir los axiomas):

```bash
julia --project=$HOME/Groups/bc scripts/julia/export_group.jl S3 mi_grupo.group      # S<k>, A<k>, C<k>, D<p> (orden 2p), C2xS3, gens:...
```
(En una máquina con juliaup en sandbox, ver `docs/reports/L2L5_julia_oracle.md`: usa el binario directo y `JULIA_DEPOT_PATH`.) También puedes
escribir la tabla a mano o con GAP/Sage.

## 2. Camino A — modo oráculo: `#bc_auto`

```lean
import SNFCert.Lib.BCAuto

#bc_auto group "tests/golden/S3.group" n 2 as BC2_S3
#print axioms BC2_S3          -- propext, Classical.choice, Quot.sound
```
Qué hace (en este orden):

1. lee el grupo y comprueba la tabla con mensajes legibles (no confiable);
2. **calcula en Lean la matriz de relaciones del modelo** (`GTab.relationRows`, 26×11 para S₃) — *no* la de `bc_direct` de Julia (24×11) ni la del
   Teorema 5.2 (10×7): el teorema es sobre `BCModel`, y su matriz es esta;
3. busca en la caché (`.lake/snfcert-cache/`, clave = texto de la matriz) o ejecuta un productor SNF: `scripts/julia/snf_oracle.jl` (OSCAR
   `snf_with_transform`) y, si falla, `scripts/snf_py.py`. El productor escribe en **archivos temporales** del directorio de caché; el texto verificado solo
   se publica **después** de que el paso 4 lo haya aceptado, mediante archivos nuevos y dos operaciones `rename` (no una transacción conjunta; ver «Caché» abajo);
4. el **kernel** comprueba: axiomas de grupo de la tabla; que `A` es igual a `denseRows (relationRows n)` calculado por el propio modelo; `U·A = T`,
   `T·V = D`, `U·Uinv = 1`, `V·Vinv = 1`; y que el rango libre y la lista de torsión del enunciado salen de `D`.

Se declaran tres constantes: `BC2_S3.table` (la tabla del archivo), `BC2_S3.isGroup` (los axiomas, decididos por el kernel) y `BC2_S3` (el teorema).
Mensaje: `#bc_auto: BC2_S3 : BC_2(S3) ≃+ ℤ^0 × Π ℤ/dᵢ with d = [2]; A is 26×11 (oracle certificate, cache MISS, produced by julia in 13823 ms → …)`.

Opciones (todas `set_option snfCert.… ` o variables de entorno):

| opción | por defecto | efecto |
|---|---|---|
| `snfCert.oracle` / `via julia`/`via python` | `auto` (Julia y, si falla, Python con aviso) | productor |
| `snfCert.julia`, `snfCert.juliaProject`, `snfCert.python` | `$SNFCERT_JULIA` o `julia`; `$SNFCERT_JULIA_PROJECT`; `python3` | ejecutables |
| `snfCert.cacheDir` | `.lake/snfcert-cache` | caché |
| `snfCert.oracleTimeoutSec` | `600` | tiempo máximo (s) de cada proceso productor; `0` = sin límite. Al vencer se mata el grupo de procesos (SIGTERM y, tras 2 s, SIGKILL) y el productor cuenta como fallido (en modo `auto` se prueba Python) |
| `check` / `snfCert.offline` | no | **nunca lanza un programa externo**: solo caché (para CI) |
| `snfCert.precheck`, `snfCert.precheck.model` | `true` | comprobaciones de elaborador para dar errores legibles (con `false` solo juzga el kernel) |
| `snfCert.verbose` | `false` | tiempos de cada fase |

Para JULIA en macOS: Lake exporta `DYLD_LIBRARY_PATH` con las bibliotecas de Lean, cuyo LLVM choca con el de Julia; el comando lo **quita solo del proceso
hijo de Julia**.

### Modo CI: `check`

```lean
set_option snfCert.cacheDir "tests/golden/cache"
#bc_auto group "tests/golden/S3.group" n 2 check as BC2_S3     -- falla si no hay certificado en la caché; no ejecuta nada
```
La caché se versiona (`tests/golden/cache/`: `<etiqueta>_n<n>_<hash>.in` = la matriz de entrada, comparada byte a byte en cada acierto, y `.cert`).
El certificado cacheado se vuelve a verificar con el kernel cada vez.

**Caché (A2).** Un certificado recién producido *no* entra en la caché hasta que pasa las mismas comprobaciones que un acierto de caché (lectura, pre-chequeo y kernel).
Si falla —un productor malicioso o con un error—, se borran los temporales (`<etiqueta>_n<n>_<hash>.<pid>-<tiempo>.{in,cert}.tmp`), una entrada válida anterior queda intacta y el
error termina con «the cache was not modified». Antes de A2 el certificado malo se guardaba primero, y cada uso posterior daba `cache HIT` y fallaba hasta borrar la caché a mano.
Si un acierto de caché falla (archivo editado a mano), el mensaje sigue pidiendo borrar `.in` y `.cert`. Pruebas: `SNFCert/Lib/TestBCAutoCache.lean` (productores falsos en `tests/golden/fake_oracle/`).

## 3. Camino B — tu propio certificado: `#bc_cert`

```lean
#bc_cert group "tests/golden/S3.group" n 2 cert "tests/golden/S3.cert" as BC2_S3          -- sparse (por defecto)
#bc_cert group "tests/golden/S3.group" n 2 cert "tests/golden/S3.legacy.cert" dense as BC2_S3'   -- matrices densas de Mathlib en el kernel
```
Sirve para U3 («calculé yo `A`, ¿es la matriz de `BC_n(G)`?»): si tu `A` no es la matriz que calcula `BCModel`, el error dice **en qué entrada** difiere:

```
#bc_cert: the certificate's A is not the relation matrix of BC_2(G) for this group: entry (0,0) is 1 in the model's matrix and 2 in the certificate's A
#bc_cert: the certificate does not match BC_2(G) for this group: the model has 4 relation rows and 5 symbols (a 4×5 matrix) but the certificate's A is 26×11. …
```
Formatos de certificado: `CERT 1` (`docs/spec/formats.md`: una línea de versión, un título, y los seis bloques `A U V D Uinv Vinv` en ese orden) y el formato
heredado `certs/*.txt` (sin línea de versión; `Uinv`/`Vinv` opcionales). Si tienes un certificado del Teorema 5.2 (p. ej. de `certify.jl`), **no sirve aquí**:
es otra matriz (ver `docs/guide/pipeline`); sigue siendo válido con `#snf_cert` para el enunciado sobre *esa* matriz.

## 4. Qué pasa cuando algo está mal (probado en `SNFCert/Lib/TestBCCmd.lean`, con `#guard_msgs`)

| entrada | resultado |
|---|---|
| tabla no asociativa / sin inversos | error («the group file is not a group table: …»); con `set_option snfCert.precheck false` lo rechaza el kernel |
| certificado de otro grupo u otro `n` | error de forma o de entrada, o rechazo del kernel con `precheck false` |
| `A` o `U` o `D` alterados | error con la primera entrada distinta; con `precheck false`, el kernel nombra la comprobación que falla |
| archivos truncados, versión desconocida (`CERT 2`, `GROUP 2`), bloques desordenados | error con número de línea |
| `check` sin certificado en la caché | error; **no lanza ningún proceso** |
| productor ausente | error (o aviso + Python en modo `auto`) |
| productor malicioso o con certificado inválido | error y «the cache was not modified»: la caché no cambia (probado) |
| productor colgado | error «did not finish within snfCert.oracleTimeoutSec» tras el límite; el proceso (y sus hijos) se matan; sin temporales (probado) |

En todos los casos fallidos **no queda ninguna declaración** (ni `X.table`).

## 5. Hasta dónde llega (medido en esta máquina, 4 núcleos, 15 GB, compartida con otros trabajos; productor Python; tiempo = kernel del teorema principal; una sola medición por fila)

El pico RSS incluye ≈ 6.5 GB de páginas de Mathlib mapeadas desde archivo (ver `L3L4_generic_bc.md`); las filas D₈, D₁₀ y S₄ rozan el límite de la máquina.

| grupo | \|G\| | matriz del modelo | kernel | pico RSS (todo el proceso Lean) |
|---|---|---|---|---|
| C₃ | 3 | 4×5 | 0.08 s | 7 GB |
| S₃ | 6 | 26×11 | 0.6 s | ≈ 7 GB (no medido aparte) |
| D₅ | 10 | 74×24 | 3 s | 7 GB |
| A₄ | 12 | 121×35 | 6 s | 8 GB |
| C₂×S₃ | 12 | 163×68 | 15 s | 11 GB |
| D₈ | 16 | 268×104 | 98 s | 14 GB |
| D₁₀ | 20 | 451×137 | **el kernel falla** (`deep recursion`) | 15 GB |
| S₄ | 24 | 542×107 | **el kernel falla** (`deep recursion`) tras ≈ 24 min de pared | 11 GB |

El límite no es el productor SNF (segundos) ni el intérprete que calcula la matriz (S₄: 11 s) sino el **kernel evaluando `relationRows`** desde la tabla.
Para S₄ y mayores existe la maquinaria por etapas de `SNFCert/BC/Stage*` (`BC2_S4`); no se ha unido a estos comandos.

## 6. Límites y supuestos

* `BCModel` es el modelo ejecutable; `bridge_general` y `abstract_of_model` (`SNFCert/Roadmap/BridgeGeneral.lean`) permiten transferir sus resultados a la definición abstracta. La comparación de las definiciones con el artículo sigue siendo lectura humana (`docs/STATUS.md` §4).
* La tabla fija el orden de los elementos. `BCModel_enum_independent` prueba que dos enumeraciones del mismo grupo dan modelos isomorfos; no prueba igualdad de matrices ni de certificados. Tampoco identifica automáticamente una tabla leída con el grupo que quieres.
* Los productores tienen un límite de `600` segundos por defecto (`snfCert.oracleTimeoutSec`; `0` lo desactiva). `#bc_auto` todavía rechaza modelos con 0 filas o 0 símbolos; es una restricción del comando, no del formato: `#snf_cert` admite matrices de dimensión cero (`SNFCert/Cert/TestEdge.lean`).
* Rutas relativas: al directorio de trabajo (la raíz del proyecto bajo `lake build`) y luego al directorio del archivo `.lean`. Para que Lake reconstruya al cambiar `.group`/`.cert`, declara los archivos como `input_file`/`input_dir` y añádelos a `needs` de la biblioteca, situada después del agregado `SNFCert` en `lakefile.toml`. El repositorio ya lo hace; `scripts/check_data_deps.py` y `scripts/test_lake_data_deps.py` lo comprueban.
* No probado en el editor (VS Code/LSP) ni con otro entorno de Julia que el de `~/Groups/bc`.

## 7. Dónde está el código

`SNFCert/Cert/GroupFile.lean` (lector `GROUP 1`), `SNFCert/Cert/Parse.lean` (`CERT 1`), `SNFCert/Lib/BCCert.lean` (`bc_table_sparse`, `bc_table_dense`, `#bc_cert`),
`SNFCert/Lib/BCAuto.lean` (`#bc_auto`, caché, productores), `scripts/julia/snf_oracle.jl`, `SNFCert/Lib/TestBCCmd.lean` + `tests/golden/`.
