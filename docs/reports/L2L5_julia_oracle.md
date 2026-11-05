1. **MEASURED** — S2: `lake env lean experiments/L2/OracleSpike.lean` ejecuta procesos y reutiliza stdout con MISS/HIT.
2. **MEASURED** — Lean → Julia exporta S3; también funciona en un `lake build` mínimo aislado en `/tmp`.
3. **MEASURED** — Lake introduce `DYLD_LIBRARY_PATH` incompatible con el LLVM de Julia; quitarlo en el hijo resuelve el fallo.
4. **MEASURED** — S5: siete entradas de grupo pasan round-trip; una tabla sin permutaciones reconstruye S3.
5. **COMPUTED** — Theorem 5.2 produce S3 10×7, S4 54×32, C2×S3 59×42, con los grupos esperados.
6. **COMPUTED** — Los bloques A/U/V/D de S3 y S4 son byte por byte iguales a los históricos.
7. **COMPUTED** — `bc_direct` produce S3 24×11, S4 270×107 y C2×S3 150×68; las ocho estadísticas del spec coinciden.
8. **READ** — El 26×11 mencionado en el encargo pertenece a la matriz del modelo Lean, no a `bc_direct` local.
9. **MEASURED** — Seis certificados pasan 60 tests BigInt/Python; `CERT 1` necesita adaptador para el parser heredado.
10. **NO VERIFICADO** — Editor/LSP, compilación Lean de los certificados nuevos y vínculo genérico A=relationRows; este spike no los prueba.

# L2/L5 — integración Julia ↔ Lean

**READ** — Trabajo asistido por IA, en la rama existente `master`, sin commits ni
cambio de rama por instrucción explícita del encargo. Se leyeron primero `CLAUDE.md`,
`docs/design/library.md` §§6–8, `docs/design/decisions.md`, `scripts/gen_cert.jl`,
`export_snf.py`, `certs/a5_n2.txt`, `bc_definition.md` y la implementación local.
Este informe registra la contribución sin editar `NOTES.md`, prohibido en esta tarea.

**MEASURED** — Entorno: macOS, Julia 1.12.4, Oscar 1.8.2. `git -C "$HOME/Groups"
rev-parse HEAD` imprimió `055d1b5ad88ecca508dc074d4667dbd2daac8876`.
`shasum -a 256` imprimió:

```
00b883619067b15e182caf962384546a77c27e6692f05c23f2ed38d8c218367e  BurnsideC.jl
692bb9a601d61dd978096fced5aec0f141a106b23e3affcd8818d4cda05991e3  bc_structure.g
```

## Archivos y contrato

**READ** — Los archivos de código nuevos son `scripts/julia/group_io.jl`,
`export_group.jl`, `certify.jl`, `direct_presentation.jl`, `test_roundtrip.jl` y
`export_cert_v1.py`; el comando Lean completo vive en un único
`experiments/L2/OracleSpike.lean`. Los fixtures, scripts auxiliares y logs están
bajo `experiments/L2/` y `experiments/L5/`. `docs/spec/formats.md` especifica los
formatos `GROUP 1`, `CERT 1` y `QUERY 1`. No se implementó lector de QUERY 1;
`experiments/L5/S3.query` es un ejemplo de la especificación.

**READ** — `bc_structure` necesita un grupo GAP/OSCAR y construye los subgrupos,
centralizadores y acciones requeridos por `bc`. Una tabla de Cayley basta:
se usa la representación regular derecha `rho(g)(x)=x*g`. Las permutaciones
opcionales son fieles y se comprueban contra la tabla. Los generadores opcionales
conservan decisiones de presentación: `bc_direct` impone (C) solo sobre ellos.
Sin generadores se usan todos los elementos. No se confía en la etiqueta para
reconstruir el grupo. Véase `group_io.jl` para las comprobaciones no confiables.

**READ** — `certify.jl` copia helpers de `gen_cert.jl`; el default usa
`bc_structure` + `bn_quotient(...; return_presentation=true)` + `certify_snf`,
y compara el resultado con **`bc(st,n).total`, Theorem 5.2**. `--direct` utiliza
una copia de **`bc_direct`**, cambiando solo el nombre y el retorno final para
exponer filas y columnas; llama también al original para comparar tamaño y grupo.
Una comprobación textual Python produjo:
`direct copy: identical body except function name and final return`.
Esta copia es del snapshot local indicado arriba; si cambia BurnsideC, hay que
revisarla de nuevo, incluso si las dimensiones y el cokernel coinciden.

## Comandos reproducibles y entorno

**MEASURED** — El primer comando literal con `julia --project="$HOME/Groups/bc"`
falló antes de cargar Julia:

```
Error: The Julia launcher failed to load a configuration file.
Could not create lockfile: Operation not permitted (os error 1).
```

**MEASURED** — Usar directamente el binario instalado evitó el lock de juliaup,
pero `using Oscar` con el depot original falló en `BinaryWrappers.generate_wrappers`:
`InitError: SystemError: mktemp: Operation not permitted`. La solución ejecutada
fue anteponer un depot temporal, manteniendo paquetes y proyecto originales de
solo lectura. La precompilación inicial informó:
`149 dependencies successfully precompiled in 306 seconds. 6 already precompiled.`
El depot temporal ocupaba 568 MB cuando se midió. No se instaló ni cambió el proyecto
`~/Groups/bc`. Un intento alternativo con cachés enlazadas y
`--compiled-modules=existing` no llegó a producir resultados y se interrumpió
(código 130); no se usa para ninguna conclusión.

**MEASURED** — Estas son las variables empleadas en los comandos exitosos (desde
la raíz del repositorio, excepto el build aislado):

```sh
export PATH="$HOME/.elan/bin:$HOME/.julia/juliaup/julia-1.12.4+0.aarch64.apple.darwin14/bin:$PATH"
export JULIA_DEPOT_PATH="/tmp/snfcert-l2l5-depot:$HOME/.julia"
```

**READ** — En una máquina sin restricciones de escritura no es intrínsecamente
necesario ese depot. El wrapper lee `SNFCERT_BC_DIR`, con default
`$HOME/Groups/bc`; el proyecto Julia sigue seleccionándose por `--project`.
**NO VERIFICADO** — No se probó otra versión de Julia/OSCAR ni otro snapshot de
BurnsideC mediante `SNFCERT_BC_DIR`.

## S5: grupos y certificados

**MEASURED** — Comando:

```sh
julia --project="$HOME/Groups/bc" experiments/L5/test_groups.jl
```

**MEASURED** — Salida en `experiments/L5/groups.log`:

```
GROUP roundtrip S3 order=6 generators preserved
GROUP roundtrip S4 order=24 generators preserved
GROUP roundtrip C2xS3 order=12 generators preserved
GROUP roundtrip A4 order=12 generators preserved
GROUP roundtrip D5 order=10 generators preserved
GROUP roundtrip C3 order=3 generators preserved
GROUP roundtrip Generated order=6 generators preserved
table-only S3 order=6 degree=6
GROUP 1       |   24     24  1.8s
```

**COMPUTED** — Los 24 tests incluyen rechazo de identidad incorrecta y de
permutaciones incompatibles. `Generated` se construye desde
`gens:2,1,3;2,3,1`. No se hizo una prueba exhaustiva de entradas malformadas ni de
familias grandes; el chequeo de asociatividad es cúbico en el orden del grupo.

**MEASURED** — `python3 experiments/L5/run_certificates.py` ejecutó sucesivamente:

```sh
julia --project="$HOME/Groups/bc" scripts/julia/certify.jl experiments/L5/S3.group 2 experiments/L5/S3.cert
julia --project="$HOME/Groups/bc" scripts/julia/certify.jl experiments/L5/S4.group 2 experiments/L5/S4.cert
julia --project="$HOME/Groups/bc" scripts/julia/certify.jl experiments/L5/C2xS3.group 2 experiments/L5/C2xS3.cert
julia --project="$HOME/Groups/bc" scripts/julia/certify.jl experiments/L5/S3.group 2 experiments/L5/S3-direct.cert --direct
julia --project="$HOME/Groups/bc" scripts/julia/certify.jl experiments/L5/S4.group 2 experiments/L5/S4-direct.cert --direct
julia --project="$HOME/Groups/bc" scripts/julia/certify.jl experiments/L5/C2xS3.group 2 experiments/L5/C2xS3-direct.cert --direct
julia --project="$HOME/Groups/bc" scripts/julia/certify.jl experiments/L5/S3-table.group 2 experiments/L5/S3-table.cert
```

**COMPUTED** — Salidas, todas con `EXIT=0` y
`U*A*V=D: true; integer inverses: true; Smith chain: true`:

```
S3 n=2; bc Theorem 5.2; A=(10, 7); group=Z/2
S4 n=2; bc Theorem 5.2; A=(54, 32); group=(Z/2)^3
C2xS3 n=2; bc Theorem 5.2; A=(59, 42); group=(Z/2)^5 × Z/4
S3 n=2; bc_direct definition; A=(24, 11); group=Z/2
S4 n=2; bc_direct definition; A=(270, 107); group=(Z/2)^3
C2xS3 n=2; bc_direct definition; A=(150, 68); group=(Z/2)^5 × Z/4
S3table n=2; bc Theorem 5.2; A=(10, 7); group=Z/2
```

**MEASURED** — Tiempos de pared del harness (incluyen arranque), en ese orden:
23.90, 27.76, 26.12, 26.92, 25.77, 35.12 y 32.94 segundos. Son observaciones de
esta sesión con otros procesos, no un benchmark controlado. Los logs individuales
contienen comando, stdout/stderr, código y duración.

**COMPUTED** — `python3 experiments/L5/compare_legacy.py` produjo:

```
S3 {'A': True, 'U': True, 'V': True, 'D': True}
S3 A shape (10, 7)
S4 {'A': True, 'U': True, 'V': True, 'D': True}
S4 A shape (54, 32)
```

**COMPUTED** — Además se compararon los substrings completos desde `A (` hasta
`Uinv (` contra cada bloque histórico de `certs/snf_certificates.txt`:
`S3 legacy A/U/V/D bytes equal: True` y
`S4 legacy A/U/V/D bytes equal: True` (`comparison.log`). Las diferencias de archivo
completo son intencionadas: cabecera `CERT 1`, título que explicita el método y
adición de las inversas obligatorias. No se afirma identidad literal para otras
representaciones ni para los certificados directos.

### El 24×11 frente al 26×11

**MEASURED** — Comando:

```sh
julia --project="$HOME/Groups/bc" experiments/L5/direct_stats.jl
```

**COMPUTED** — Salida del `bc_direct` original, sin copia ni wrapper de presentación
(`direct-stats.log`; aquí se omiten solo los tiempos):

```
C3 n=2 symbols=5 relations=4 group=Z
C3 n=3 symbols=9 relations=18 group=0
C4 n=2 symbols=11 relations=10 group=Z
S3 n=2 symbols=11 relations=24 group=Z/2
S3 n=3 symbols=18 relations=59 group=0
D5 n=2 symbols=24 relations=52 group=(Z/2)^2
S4 n=2 symbols=107 relations=270 group=(Z/2)^3
C2xS3 n=2 symbols=68 relations=150 group=(Z/2)^5 × Z/4
```

**READ** — Coinciden con las ocho entradas de `docs/spec/bc_definition.md` §3.
Ese texto dice explícitamente que los números de relaciones NO son un oráculo,
porque Julia usa generadores para (C). `certs/bc_model_s3_n2.txt` empieza con
`BCModelS3 n=2; produced by scripts/snf_py.py (untrusted; Lean re-checks)` y
`A (26 x 11)`. `docs/reports/C2_bc_model.md` identifica 26×11 como matriz Lean;
`R4_formal_roadmap.md` explica las relaciones (C) para todos los elementos.
**NO VERIFICADO** — No se reprodujo la matriz Lean 26×11 con esta llamada Julia,
ni se demostró aquí una equivalencia de sus espacios de filas. No se añadieron dos
filas artificiales para satisfacer el tamaño indicado en el encargo.

### Round-trip y compatibilidad del parser

**MEASURED** — Comando exitoso:

```sh
julia --project="$HOME/Groups/bc" scripts/julia/test_roundtrip.jl experiments/L5/S3.cert experiments/L5/S4.cert experiments/L5/C2xS3.cert experiments/L5/S3-direct.cert experiments/L5/S4-direct.cert experiments/L5/C2xS3-direct.cert
```

**COMPUTED** — `roundtrip.log` contiene para CADA archivo:
`PASS BigInt identities + python3 scripts/export_snf.py (CERT header stripped)`
y `10 10` tests pasados: 60 en total. Comprueba dimensiones, las tres identidades
requeridas, diagonalidad, ceros finales, divisibilidad, y ejecuta el exporter Python
sin cambiarlo, generando un `.lean` temporal. No usa aritmética de máquina para las
identidades: las matrices de prueba son `Matrix{BigInt}`.

**MEASURED** — La ejecución directa del parser heredado se probó y falló:

```sh
python3 scripts/export_snf.py experiments/L5/S3.cert /tmp/snfcert-should-not-exist.lean
```

```
AssertionError: unexpected line 1: 'CERT 1'
```

**READ** — Por ello `export_cert_v1.py` retira únicamente la primera línea a un
archivo temporal y llama a `scripts/export_snf.py`. No puede satisfacerse a la vez
«cabecera CERT 1», «parser existente sin cambios» y «aceptación directa»: el
adaptador hace explícita esa incompatibilidad. El exporter heredado tampoco maneja
dimensiones vacías; el test falla explícitamente en ese caso.
**NO VERIFICADO** — No se compiló el `.lean` que produce ese exporter ni se hicieron
nuevas afirmaciones de verificación por el kernel sobre estos certificados.

## S2: comando Lean, caché y errores

**MEASURED** — Comandos:

```sh
lake env lean experiments/L2/OracleSpike.lean
SNFCERT_SPIKE_JULIA=1 lake env lean experiments/L2/OracleSpike.lean
SNFCERT_ORACLE_VERSION=L2-version-A lake env lean experiments/L2/OracleSpike.lean
SNFCERT_ORACLE_VERSION=L2-version-B lake env lean experiments/L2/OracleSpike.lean
python3 experiments/L2/test_negative.py
```

**MEASURED** — La prueba trivial usa exactamente
`#run_oracle "python3" "-c" "print('L2 trivial stdout')"` dos veces. `lean-basic.log`:

```
oracle cache MISS .lake/snfcert-cache/12100131413495897870.txt
L2 trivial stdout
oracle cache HIT .lake/snfcert-cache/12100131413495897870.txt
L2 trivial stdout
```

**READ** — La versión default es stdout de `cmd --version`; se puede proporcionar
`SNFCERT_ORACLE_VERSION`. La clave serializa (cmd,args,version), se hashea y guarda
un `.key` para detectar colisiones antes de reutilizar `.txt`. No se cachean errores.
**MEASURED** — Cambiar solo la versión explícita dio claves distintas, con MISS/HIT
en cada ejecución: A → `18351070131520718077`, B → `11567423535486121756`.

**MEASURED** — La prueba opcional llama a la misma implementación del comando con
`julia --project=/Users/juancagc/Groups/bc scripts/julia/export_group.jl S3 experiments/L2/S3.group`.
`lean-julia-fixed.log` contiene:

```
oracle cache MISS .lake/snfcert-cache/11796294746525612569.txt
GROUP 1 S3 order=6 degree=3 wrote experiments/L2/S3.group
oracle cache HIT .lake/snfcert-cache/11796294746525612569.txt
GROUP 1 S3 order=6 degree=3 wrote experiments/L2/S3.group
```

**MEASURED** — El entorno registrado en Lean fue `HOME=some "/Users/juancagc"`,
`JULIA_PROJECT=none`, `LD_LIBRARY_PATH=none`. PATH conserva el PATH exportado y
antepone los binarios de dependencias y de Lean/Lake (valor completo en el log).
`DYLD_LIBRARY_PATH` incluye las bibliotecas del toolchain y de las dependencias.
La primera ejecución Julia desde Lean falló (`lean-julia.log`):

```
Unable to load dependent library .../libjulia-codegen.1.12.dylib
Symbol not found: __ZN4llvm17OptimizationLevel2O0E
Expected in: .../leanprover--lean4---v4.35.0/lib/libLLVM.23.1.dylib
```

**READ** — El código final elimina `DYLD_LIBRARY_PATH` y `LD_LIBRARY_PATH` SOLO del
proceso hijo cuyo comando es `julia` o acaba en `/julia`. No cambia el padre ni las
otras variables. La expansión de HOME en el argumento `--project` es explícita;
`IO.Process.output` no ejecuta un shell ni expande `$HOME` por sí mismo.

**MEASURED** — El script de negativos crea fixtures en `/tmp`, sin duplicar el
archivo Lean entregado, y obtuvo:

```
missing: expected failure exit=1, found 'could not execute external process'
failure: expected failure exit=1, found 'exited 7'
```

**MEASURED** — El error ausente fue `oracle: 'snfcert-intentionally-missing-program'
exited 255` seguido de `could not execute external process ...`. El proceso
fallido mostró `oracle: 'python3' exited 7` y `intentional oracle failure`.
La primera compilación del spike tuvo un error de API:
`Unknown constant Lean.Syntax.getString` (`lean-initial.log`); se corrigió usando
`fun arg => arg.getString` sobre la sintaxis tipada y se volvió a ejecutar.

### Build aislado

**MEASURED** — Se copiaron `lean-toolchain` y el único archivo Lean a
`/tmp/snfcert-l2-lake-spike`, con este `lakefile.toml` mínimo, sin Mathlib:

```toml
name = "oracle_spike"
version = "0.1.0"
defaultTargets = ["OracleSpike"]
[[lean_lib]]
name = "OracleSpike"
```

**MEASURED** — Primero se probó `lake -d /tmp/snfcert-l2-lake-spike build` desde
la raíz; se observó que el cwd del proceso seguía siendo el original (hit de su
caché). Se repitió correctamente cambiando el directorio de trabajo a `/tmp`:

```sh
cd /tmp/snfcert-l2-lake-spike
lake build
```

**MEASURED** — `lake-isolated.log`: `Built OracleSpike (7.7s)`, MISS/HIT de
`565877527402627322.txt`, `Build completed successfully (3 jobs).` Se cambió la
cadena de prueba a `L2 isolated lake stdout` para distinguir la caché aislada.

**MEASURED** — Para Julia se copió de nuevo el código final al proyecto temporal,
sustituyendo únicamente la ruta del script por la absoluta del repositorio y
la salida por `/tmp/snfcert-l2-lake-spike/S3.group`. Se ejecutó, con el mismo PATH
y depot temporal:

```sh
cd /tmp/snfcert-l2-lake-spike
SNFCERT_SPIKE_JULIA=1 lake build
```

**MEASURED** — `lake-isolated-julia.log` contiene MISS/HIT de
`16881867768006715447.txt`, `GROUP 1 S3 order=6 degree=3 wrote
/tmp/snfcert-l2-lake-spike/S3.group` y
`Build completed successfully (3 jobs).` En ese build aislado las dos variables
`*LIBRARY_PATH` estaban ausentes. No se ejecutó `lake build` del proyecto SNFCert.
**NO VERIFICADO** — No se probó dentro de VS Code/LSP: el entorno del editor puede
ser distinto. El éxito CLI y del build aislado no demuestra éxito en el editor.

## Límites y revisión pendiente

**READ** — Este es un experimento de IO no confiable, sin nuevos teoremas. La caché
no incluye automáticamente el contenido de grupos/scripts, el cwd, PATH ni las
versiones de dependencias; se debe cambiar la versión explícita al cambiar esos
datos. Un hit guarda solo stdout y NO recrea archivos borrados. No tiene timeout,
modo offline, sincronización de escritores ni escritura atómica. El consumidor de
certificados futuro debe validar siempre los datos, incluso si vienen de caché.

**NO VERIFICADO** — No se cerró la brecha entre la matriz Julia y la definición Lean,
no se implementó `#bc_auto`, no se probó hermeticidad CI ni grupos grandes. Los
enunciados siguen perteneciendo al estudiante. El siguiente trabajo de biblioteca
necesita lector de formatos, comprobación de la tabla y prueba A=relationRows;
stdout del oráculo no debe decidir un enunciado sin esas comprobaciones.

## Comprobaciones finales adicionales

**MEASURED** — El comando
`julia --project="$HOME/Groups/bc" scripts/julia/export_group.jl --version`
imprimió `snfcert-export-group-v1 Julia=1.12.4 Oscar=1.8.2` (`version.log`).

**COMPUTED** — El certificado obtenido exclusivamente de la tabla pasó también:

```sh
julia --project="$HOME/Groups/bc" scripts/julia/test_roundtrip.jl experiments/L5/S3-table.cert
```

**MEASURED** — `roundtrip-table.log` contiene `PASS BigInt identities + python3
scripts/export_snf.py (CERT header stripped)` y `10 10`, tiempo 0.7 s. Sumado a
los seis certificados principales: siete archivos y 70 comprobaciones exitosas.

**COMPUTED** — Se creó `bad-S3.cert` cambiando solo A[1,1] de −1 a 0. Comando:

```sh
julia scripts/julia/test_roundtrip.jl experiments/L5/bad-S3.cert
```

**MEASURED** — Terminó con código 1: `Test Failed` en `@test U*A*V == D` y
`AssertionError: U A V != D` en Python (`negative-cert.log`). Este archivo es un
fixture negativo, no un certificado válido para consumir con el resto.

**MEASURED** — Al cierre, `git diff --name-only` no produjo salida y
`git status --short` enumeró únicamente los cinco destinos nuevos:

```
?? docs/reports/L2L5_julia_oracle.md
?? docs/spec/formats.md
?? experiments/L2/
?? experiments/L5/
?? scripts/julia/
```

**MEASURED** — Se repitió `shasum -a 256` sobre los dos archivos Julia/GAP fuente:
los hashes coincidieron con los del inicio. No se hizo ningún commit, staging,
push ni cambio de rama. Los únicos efectos fuera de los destinos entregables son
las cachés solicitadas en `.lake/snfcert-cache` y los experimentos/depot temporales
en `/tmp`; el proyecto temporal no depende de la `.lake` del repositorio.
