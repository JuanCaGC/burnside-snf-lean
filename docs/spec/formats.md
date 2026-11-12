# Formatos de intercambio v1 — propuesta L2/L5

REVIEW: formatos de transporte no confiables, pendientes de revisión por el estudiante.
La cabecera solicitada aquí es `CERT 1`, no el boceto `SNFCERT 1` de library.md §6.
No se añade sintaxis dispersa ni `T` en este spike. No se cambia ningún parser existente.
UTF-8, fin de línea LF; enteros decimales, separados por un espacio; sin comentarios
ni líneas vacías salvo una fila de longitud cero expresamente requerida.

## group v1

```
GROUP 1
order 2
table
0 1
1 0
permutations 2
1 2
2 1
generators 1
1
label C2
```

`order k` exige k ≥ 1. Después de `table` siguen exactamente k filas de k
índices entre 0 y k−1. La entrada (i,j) es i*j; la identidad tiene índice 0.
La tabla debe ser asociativa, tener identidad e inversos. El lector Julia comprueba
identidad, asociatividad y que cada fila es una permutación; para un monoide finito
esto implica que es un grupo. Es una comprobación no confiable, de coste O(k³).

Las secciones opcionales son, en orden canónico:

- `permutations d`, d ≥ 1, seguida de k listas de imágenes de longitud d, con
  valores **1-based**. La fila i etiqueta al elemento i−1. Deben ser distintas y
  respetar la tabla. Convención OSCAR/GAP: acción a la derecha, primero a, luego b;
  `images[a*b][x] = images[b][images[a][x]]`.
- `generators q`, q ≥ 0, seguida de UNA línea con q índices **0-based** de
  elementos, en el orden elegido. Deben generar todo el grupo. No son datos
  matemáticos adicionales: conservan las decisiones computacionales del productor
  (las relaciones (C) de `bc_direct` usan generadores, por lo que importan al
  comparar el número exacto de filas). La línea es vacía si q=0.
- `label NAME`, identificador `[A-Za-z][A-Za-z0-9_]*`, solo para títulos; default `G`.

Sin permutaciones se reconstruye la representación regular derecha:
`rho(g)[x+1] = table[x,g]+1`, de grado k. Una tabla es, por tanto, suficiente.
Sin generadores se usan todos los elementos. Esta elección puede cambiar el
orden de subgrupos, símbolos, filas y matrices unimodulares; no se promete igualdad
literal con una representación original. Las permutaciones no sustituyen la tabla:
el lector comprueba la compatibilidad. No se intenta reconocer S3 por su etiqueta.

`export_group.jl SPEC OUT` acepta `S<k>`, `A<k>`, `C<k>`, `D<p>` (orden **2p**),
`C2xS3` y `gens:2,1,3;2,3,1` (generadores como listas de imágenes de igual grado).
Citar el argumento con `;` en el shell. La enumeración de elementos se ordena por
listas de imágenes, con identidad primero. No se lee ningún dato del repositorio;
se carga únicamente el helper de código `group_io.jl` y OSCAR.

BurnsideC necesita un grupo GAP/OSCAR para calcular subgrupos, centralizadores,
normalizadores y coordenadas de caracteres. `bc_structure(G)` construye `BCStruct`;
`bc(st,n)` usa Theorem 5.2. `bc_direct(G,n)` recibe el grupo directamente.
No hay que incluir tablas de subgrupos o caracteres en el archivo de entrada.

## cert v1

```
CERT 1
C2 n=2; bc Theorem 5.2
A (2 x 1)
1
-1
U (2 x 2)
1 0
1 1
V (1 x 1)
1
D (2 x 1)
1
0
Uinv (2 x 2)
1 0
-1 1
Vinv (1 x 1)
1
```

Un archivo contiene un único certificado. Después de la cabecera viene un título
que cumple `\S+ n=\d+;.*`, y exactamente los seis bloques, en el orden mostrado.
Cada cabecera es literalmente `NAME (r x c)`, igual a `certs/a5_n2.txt`.
Cada bloque tiene r filas de c enteros de precisión arbitraria. Dimensiones:
A y D: m×n; U y Uinv: m×m; V y Vinv: n×n. Aquí n es el número de columnas,
**no** el parámetro BC del título. Dimensiones no negativas; cero columnas implica
filas vacías. La implementación Python heredada no admite dimensiones vacías:
el test lo señala como error explícito, aunque el transporte Julia sí las conserva.
El lector Lean (`SNFCert/Cert/Parse.lean`) **sí** las admite desde A5 (ver «Política de formato» abajo).

Obligaciones del certificado: U*A*V=D, U*Uinv=I, V*Vinv=I, D diagonal,
valores diagonales no nulos antes de los ceros, divisibilidad de valores absolutos
sucesivos. El signo de la diagonal no se normaliza para conservar la salida histórica.
Nada de esto demuestra que A sea la matriz de relaciones de BC_n(G).

`certify.jl GROUPFILE N OUT` usa **bc / Theorem 5.2** por defecto. `--direct`
como cuarto argumento usa una copia de `bc_direct` que expone las filas, con
(C),(V),(B2) y Θ₂; además llama al original para comparar dimensiones y grupo.
La copia está en `direct_presentation.jl`: solo cambia nombre y retorno final.
El directorio de la implementación se obtiene de `SNFCERT_BC_DIR`, default
`$HOME/Groups/bc`. No se escribe allí. Cambiar esta variable no cambia automáticamente
el proyecto Julia: seleccionar también `--project=...`.

### Compatibilidad exacta y límite heredado

`python3 scripts/export_snf.py IN.cert OUT.lean` **rechaza `CERT 1`**. No es posible
conservar esa cabecera y pasar directamente el parser sin modificarlo, acción
prohibida para esta tarea. `scripts/julia/export_cert_v1.py` retira exactamente la
primera línea en un archivo temporal y ejecuta el exporter original sin modificar.
Los seis bloques y el título pasan intactos. Los archivos históricos sin cabecera
son el formato legacy, no `cert v1`. `test_roundtrip.jl` verifica los BigInt y ejecuta
este adaptador para cada certificado. No afirma haber compilado el `.lean` generado.
El título nuevo declara el método; los archivos históricos pueden omitir inversas.

## Política de formato del lector Lean (`#snf_cert`, A5)

Estado: **HECHO y fijado con `#guard_msgs`** en `SNFCert/Cert/TestEdge.lean` (datos: `SNFCert/Cert/testdata/edge_*.txt`,
generados por `scripts/cert_make_edge.py`). Es un lector no confiable (ver `TRUST.md` §3): una decisión de formato nunca
puede producir un teorema falso, solo un mensaje de error o un teorema sobre otra matriz.

1. **Bloques no seleccionados (formato heredado, varios bloques).** Política única: *semántica de selección*. Solo el
   bloque seleccionado (`block "prefijo"` o `block k`) se valida (formas, `U·A·V = D`, inversas). Los demás bloques se
   leen **sintácticamente** (si un bloque no seleccionado está mal formado el archivo entero falla en `parseBlocks`),
   pero sus matrices **no se comprueban**. Desde A5 el comando emite un mensaje `info` que lista los títulos de los
   bloques no validados: `validated only the selected block `…`; NOT validated (never checked): […]`. No se añade ningún
   modo de fallo nuevo. Una política más estricta (validar todos) se descartó: cambiaría qué archivos se aceptan
   (archivos históricos con un bloque defectuoso dejarían de leerse) y haría pagar el precheck de bloques que el usuario no pidió (coste no medido). `#bc_cert`/`#bc_auto` exigen
   exactamente un bloque (`parseCert … none`) y `CERT 1` también, así que ahí no hay bloques sin validar.
2. **Dimensiones cero.** `A (0 x n)` y `A (m x 0)` se **aceptan** (antes: «dimensions must be positive»). Una matriz sin
   filas presenta ℤⁿ (rango libre n); sin columnas presenta el grupo trivial; `0 x 0` también. Las dimensiones salen de las
   cabeceras (`Block.dims`), no de la primera fila. Una matriz `m x 0` se escribe con `m` líneas vacías (cuenta como `m`
   filas de 0 enteros) y `0 x n` sin líneas. Comprobado (MEDIDO): ambos diseños (disperso y `dense`), `strict`, y
   `target (0 : Matrix (Fin 0) (Fin 2) ℤ)`; no hizo falta tocar `Cert/Lemmas`, el verificador disperso ni
   `Certificate.sound`. Límite: un `target` dado como `List (List ℤ)` no puede expresar `0 x n` (su forma se lee de la
   lista); usar `Matrix`. No verificado: el exportador Python `export_snf.py` (sigue sin admitirlas, por L2/L5).
3. **Enteros.** Se aceptan: signo `-`, `-0`, ceros a la izquierda (`0002`), enteros de 101 dígitos (precisión arbitraria,
   ambos diseños). Se rechazan: `+2`, el signo menos Unicode U+2212, y el espacio no separable U+00A0 como separador
   (no es espacio en blanco ASCII; el token `2\u00a00` no es entero). Separadores: espacio o tabulador; finales de línea
   LF o CRLF; el final de archivo sin salto de línea es válido; las líneas en blanco intermedias son error.
4. **El título no es una premisa.** Un bloque cuyo título dice `S_999 n=999; …` se acepta y el teorema habla de la matriz
   que contiene, no de «S_999». El título solo sirve para seleccionar el bloque y para el docstring; el `n=` del título no
   se compara con nada (el `n` de `CERT 1` es el parámetro BC, no el número de columnas). Quien quiera fijar la matriz
   debe usar `target` (`TRUST.md` §3c); quien quiera fijar el grupo, `#bc_cert`/`#bc_auto`.

## query v1

```
QUERY 1
group experiments/L5/S3.group
n 2
out experiments/L5/S3.cert
```

Exactamente cuatro líneas: cabecera, `group ` y ruta no vacía, `n ` y entero ≥ 1,
`out ` y ruta no vacía. El resto de cada línea de ruta se toma literalmente,
incluidos espacios: sin escapes, expansión de `~`, variables ni interpretación de
shell. Las rutas relativas se resuelven respecto al **directorio de trabajo del
invocador**, como la CLI `certify.jl GROUPFILE N OUT`. Salida esperada: un archivo
`cert v1` de Theorem 5.2. No lleva un resultado esperado ni autoriza construir un
teorema a partir de stdout. Esta tarea especifica el formato; no implementa un
lector de consultas. Para `bc_direct` se utiliza la opción explícita de la CLI;
no se sobrecarga silenciosamente query v1.

## Caché del spike Lean

`#run_oracle "cmd" "arg" ...` ejecuta sin shell. La clave codifica con `reprStr`
la terna (comando, argumentos, versión), y usa `hash` de Lean (64 bits). La versión
es `SNFCERT_ORACLE_VERSION` si existe, o stdout de `cmd --version`. El archivo
`.lake/snfcert-cache/<hash>.txt` contiene stdout; `.key` guarda la terna para
rechazar colisiones. Se vuelve a consultar la versión incluso en un hit.

No es una caché hermética de certificados: no incluye automáticamente contenido de
archivos, PATH, cwd, proyecto Julia o dependencias. Para cambios de scripts/datos,
el invocador debe cambiar la versión explícita o los argumentos. Tampoco es una
implementación concurrente/atómica. Un hit NO repite efectos secundarios ni recrea
archivos de salida borrados. No confiar en esta caché para pruebas: el consumidor
debe releer y verificar el certificado. Este spike no tiene modo offline/check; el comando posterior `#bc_auto`
sí tiene modo `check` (`SNFCert/Lib/BCAuto.lean`), con otra caché descrita abajo.

En macOS se midió una colisión entre LLVM de Lean y Julia debida a
`DYLD_LIBRARY_PATH` de Lake. El spike elimina `DYLD_LIBRARY_PATH` y
`LD_LIBRARY_PATH` únicamente del hijo Julia. PATH, HOME y JULIA_PROJECT se
heredan; `--project` se pasa explícitamente. Véase el informe L2/L5 para el error
y la prueba corregida.

## Lectores Lean y entrada del oráculo (F4)

**HECHO (F4).** Lean lee ahora los dos formatos: `SNFCert/Cert/GroupFile.lean` (`GROUP 1`, sintaxis y consistencia de
`permutations`/`generators`; `diagnose` comprueba los axiomas con mensajes legibles; el kernel decide `IsGroupTab`) y
`SNFCert/Cert/Parse.lean` (`CERT 1`: se salta la línea de versión; cualquier otra `CERT k` es error; con `CERT 1` se
exigen exactamente un certificado y los seis bloques `A U V D Uinv Vinv` en ese orden; los archivos sin versión siguen
leyéndose como formato heredado). Lean usa **solo la tabla**: `permutations`/`generators` no entran en el enunciado
porque la relación (C) del modelo Lean recorre todos los elementos.

**Entrada del productor SNF (`#bc_auto`).** Archivo de texto: línea de título `NAME n=N; …`, bloque `A (m x k)` y `m` filas.
Es lo que leen `scripts/julia/snf_oracle.jl IN OUT` (salida `CERT 1`) y `scripts/snf_py.py IN OUT --from-cert` (salida heredada).
La matriz es la del **modelo Lean** (`GTab.relationRows`), no la de `bc_direct` ni la del Teorema 5.2.
Caché: `<cacheDir>/<label>_n<n>_<hash>.in` (la matriz de entrada, comparada byte a byte en cada acierto) y `.cert`.
