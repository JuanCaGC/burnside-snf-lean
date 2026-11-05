<!-- Independent audit by Codex/OpenAI (GPT), final version, 2026-11-05. Written by another AI agent: its claims are labelled READ / MEASURED / NOT DONE by itself and were NOT re-verified by Claude or by the student. The attack sources, logs and scripts are in /tmp/gpt-snfcert-audit (not part of the repo). -->

1. **READ:** no encontré una vía para demostrar un enunciado falso en los verificadores denso o disperso.
2. **MEASURED:** 36 ejecuciones SNF con límite de 600 s: 15 aceptaciones, 21 rechazos, ningún timeout.
3. **READ:** `#snf_cert` comprueba el cokernel de la matriz leída; no recibe una matriz objetivo independiente.
4. **READ:** la cadena de divisibilidad de Smith no es una obligación del comando; la descomposición sigue siendo válida.
5. **READ:** `IsGroupTab` excluye tamaño cero y fuerza identidad única; no identifica una tabla con un grupo nombrado externamente.
6. **READ:** `bc_of_check` liga el certificado al modelo computable, pero no prueba completitud ni independencia de la enumeración.
7. **READ:** hay un desacuerdo concreto en grado cero: `BCModel 0 E` es trivial; el artículo establece `BC₀(G)=ℤ`.
8. **READ:** (C), (V) y los signos/ramas de (B2), incluida Θ₂, concuerdan con la lectura positiva del grado en la especificación.
9. **MEASURED:** F4 rechaza otro grupo, otra matriz y un oráculo malicioso, incluso sin prechequeos; R9 expone `BC2_A5` con axiomas estándar.
10. **READ:** el commit `cc466c3` corrigió varias advertencias; siguen pendientes completitud, dependencias externas del build y sincronización con R9.

# Auditoría independiente de la biblioteca SNFCert

**READ — alcance y etiquetas.** Auditor: Codex/OpenAI; revisión sin delegación. Revisión inicial sobre `4d3c308872c30ee349f941b39f60f933a8564cdf`; reanudación con F4/R9 sobre `a34a7e8891c85a76face80f830de5dff41e07d71`. Durante la sesión otro actor incorporó correcciones documentales en `cc466c376bc6f8e5abf7aaeaaac32533f5e4ce33`; las distingo abajo. Fecha: 4–5 noviembre de 2026. READ = inspección de código/fuente o valoración explícita basada en ella; MEASURED = experimento ejecutado aquí; NOT DONE = trabajo no realizado o propuesta pendiente. Los tiempos de otros informes son READ, no mediciones mías. Las líneas de secciones originales remiten al primer commit salvo actualización explícita; las de F4/R9 y las correcciones remiten al árbol actual. No afirmo conocer la identidad exacta del modelo que escribió cada prueba.

**MEASURED — disciplina de trabajo.** No ejecuté `lake build`: las dependencias disponibles permitieron todas las pruebas con `lake env lean`. No escribí archivos del repositorio, no cambié de rama, no hice commits y no accedí a `~/Groups`. Todos mis fuentes, logs y scripts están en `/tmp/gpt-snfcert-audit`. Este archivo es el único informe final solicitado; no copié el resultado a `docs/reports/`. El cambio de HEAD indicado arriba es ajeno a esta auditoría.

## 1. Ataques contra `#snf_cert`

**MEASURED — método reproducible.** Ejecuté `python3 /tmp/gpt-snfcert-audit/rerun600.py`, desde la raíz del proyecto. El script genera 32 certificados y ejecuta cada fuente por separado con `subprocess.run(["lake", "env", "lean", archivo], timeout=600)`, más cuatro variantes que desactivan `snfCert.precheck` y fuerzan las rutas dispersa/densa. Son 36 ejecuciones SNF, sin timeout; los límites de 60 s de la sesión saturada no se usan como evidencia de rechazo. Comando individual equivalente: `lake env lean /tmp/gpt-snfcert-audit/25_bad_A_kernel.lean`. Resultados completos: `results.json`, `rerun600.log` y los `.log` individuales. Código 1 significa que Lean rechazó el archivo; en los casos negativos se verifica además el error principal, no sólo el código.

**MEASURED — resultados, una línea por ejecución.** Las siguientes salidas son extractos; los tiempos son segundos de pared, incluyendo imports. En los aceptados, `#check attack` muestra el cokernel del literal leído y `#print axioms attack` sólo los tres axiomas estándar. El caso `01_one` tiene A=[2], pese a su nombre.

```text
01_one.lean: rc=0, 4.23 s | #snf_cert: attack : 1×1, free rank 0, torsion [2]
02_zero.lean: rc=0, 4.11 s | #snf_cert: attack : 1×1, free rank 1, torsion []
03_negative_zero.lean: rc=0, 4.03 s | #snf_cert: attack : 1×1, free rank 1, torsion []
04_huge.lean: rc=0, 4.05 s | #snf_cert: attack : 1×1, free rank 0, torsion [10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039]
05_unicode_minus.lean: rc=1, 4.07 s | /tmp/gpt-snfcert-audit/05_unicode_minus.lean:2:0: error: #snf_cert: /tmp/gpt-snfcert-audit/05_unicode_minus.txt: line 3: matrix A, row 0: not a list of integers: `−2`
06_plus.lean: rc=1, 4.15 s | /tmp/gpt-snfcert-audit/06_plus.lean:2:0: error: #snf_cert: /tmp/gpt-snfcert-audit/06_plus.txt: line 3: matrix A, row 0: not a list of integers: `+2`
07_leading_zero.lean: rc=0, 3.96 s | #snf_cert: attack : 1×1, free rank 0, torsion [2]
08_row_tabs.lean: rc=0, 4.11 s | #snf_cert: attack : 1×1, free rank 0, torsion [2]
09_nbsp.lean: rc=1, 3.84 s | /tmp/gpt-snfcert-audit/09_nbsp.lean:2:0: error: #snf_cert: /tmp/gpt-snfcert-audit/09_nbsp.txt: line 3: matrix A, row 0: not a list of integers: ` 2 `
10_header_tabs.lean: rc=1, 3.85 s | /tmp/gpt-snfcert-audit/10_header_tabs.lean:2:0: error: #snf_cert: /tmp/gpt-snfcert-audit/10_header_tabs.txt: line 2: unexpected line (neither a title `<name> n=<k>; …` nor a matrix header `A (m x n)`): `A	(1 x 1)`
11_crlf.lean: rc=0, 3.8 s | #snf_cert: attack : 1×1, free rank 0, torsion [2]
12_blank.lean: rc=1, 3.8 s | /tmp/gpt-snfcert-audit/12_blank.lean:2:0: error: #snf_cert: /tmp/gpt-snfcert-audit/12_blank.txt: line 14: unexpected blank line (blank lines are not allowed between or inside blocks)
13_trailing.lean: rc=1, 3.81 s | /tmp/gpt-snfcert-audit/13_trailing.lean:2:0: error: #snf_cert: /tmp/gpt-snfcert-audit/13_trailing.txt: line 14: unexpected line (neither a title `<name> n=<k>; …` nor a matrix header `A (m x n)`): `junk`
14_duplicate_matrix.lean: rc=1, 3.8 s | /tmp/gpt-snfcert-audit/14_duplicate_matrix.lean:2:0: error: #snf_cert: /tmp/gpt-snfcert-audit/14_duplicate_matrix.txt: line 14: duplicate matrix `A` in block `G n=2; test`
15_duplicate_blocks.lean: rc=1, 3.79 s | /tmp/gpt-snfcert-audit/15_duplicate_blocks.lean:2:0: error: #snf_cert: /tmp/gpt-snfcert-audit/15_duplicate_blocks.txt: the file has 2 blocks; select one with `block "<title prefix>"` or `block <index>`; blocks: G n=2; test; G n=2; test
16_duplicate_prefix.lean: rc=1, 3.83 s | /tmp/gpt-snfcert-audit/16_duplicate_prefix.lean:2:0: error: #snf_cert: /tmp/gpt-snfcert-audit/16_duplicate_prefix.txt: 2 blocks have a title starting with `G` (need exactly one); blocks: G n=2; test; G n=2; test
17_duplicate_index.lean: rc=0, 3.81 s | #snf_cert: attack : 1×1, free rank 0, torsion [2]
18_bad_unselected.lean: rc=0, 3.8 s | #snf_cert: attack : 1×1, free rank 0, torsion [2]
19_col_lie.lean: rc=1, 3.79 s | /tmp/gpt-snfcert-audit/19_col_lie.lean:2:0: error: #snf_cert: /tmp/gpt-snfcert-audit/19_col_lie.txt: line 3: matrix A, row 0: has 1 entries, header `A (1 x 2)` says 2
20_row_lie.lean: rc=1, 3.82 s | /tmp/gpt-snfcert-audit/20_row_lie.lean:2:0: error: #snf_cert: /tmp/gpt-snfcert-audit/20_row_lie.txt: line 4: matrix A, row 1: not a list of integers: `U (1 x 1)`
21_empty_matrix.lean: rc=1, 3.83 s | /tmp/gpt-snfcert-audit/21_empty_matrix.lean:2:0: error: #snf_cert: /tmp/gpt-snfcert-audit/21_empty_matrix.txt: line 2: `A (0 x 1)`: dimensions must be positive
22_empty_file.lean: rc=1, 3.81 s | /tmp/gpt-snfcert-audit/22_empty_file.lean:2:0: error: #snf_cert: /tmp/gpt-snfcert-audit/22_empty_file.txt: empty certificate file
23_title_lie.lean: rc=0, 3.81 s | #snf_cert: attack : 1×1, free rank 0, torsion [2]
24_cert1.lean: rc=0, 3.84 s | #snf_cert: attack : 1×1, free rank 0, torsion [2]
25_bad_A.lean: rc=1, 3.84 s | /tmp/gpt-snfcert-audit/25_bad_A.lean:2:0: error: #snf_cert: /tmp/gpt-snfcert-audit/25_bad_A.txt: the certificate is not valid: U·A·V ≠ D (first difference at entry (0,0): left side has 3, right side has 2)
25_bad_A_kernel.lean: rc=1, 3.79 s | /tmp/gpt-snfcert-audit/25_bad_A_kernel.lean:3:0: error: #snf_cert: the kernel rejected the check `T·V = D` (kernel: (kernel) application type mismatch)
25_bad_A_kernel_dense.lean: rc=1, 3.77 s | /tmp/gpt-snfcert-audit/25_bad_A_kernel_dense.lean:3:0: error: #snf_cert: the kernel rejected the check `U·A·V = D` (kernel: (kernel) application type mismatch)
26_bad_inverse.lean: rc=1, 3.79 s | /tmp/gpt-snfcert-audit/26_bad_inverse.lean:2:0: error: #snf_cert: /tmp/gpt-snfcert-audit/26_bad_inverse.txt: the certificate is not valid: U·Uinv ≠ 1 (first difference at entry (0,0): left side has 2, right side has 1)
26_bad_inverse_kernel.lean: rc=1, 3.82 s | /tmp/gpt-snfcert-audit/26_bad_inverse_kernel.lean:3:0: error: #snf_cert: the kernel rejected the check `U·Uinv = 1` (kernel: (kernel) application type mismatch)
26_bad_inverse_kernel_dense.lean: rc=1, 3.77 s | /tmp/gpt-snfcert-audit/26_bad_inverse_kernel_dense.lean:3:0: error: #snf_cert: the kernel rejected the check `U·Uinv = 1` (kernel: (kernel) application type mismatch)
27_no_inverse.lean: rc=0, 3.78 s | #snf_cert: attack : 1×1, free rank 0, torsion [2] (Uinv/Vinv computed by the elaborator, re-checked by the kernel)
28_singular.lean: rc=1, 3.77 s | /tmp/gpt-snfcert-audit/28_singular.lean:2:0: error: #snf_cert: /tmp/gpt-snfcert-audit/28_singular.txt: the certificate is not valid: U·Uinv ≠ 1 (first difference at entry (0,0): left side has 0, right side has 1)
29_negative.lean: rc=0, 3.81 s | #snf_cert: attack : 1×1, free rank 0, torsion [2]
30_huge_header.lean: rc=1, 3.78 s | /tmp/gpt-snfcert-audit/30_huge_header.lean:2:0: error: #snf_cert: /tmp/gpt-snfcert-audit/30_huge_header.txt: line 2: block `G n=2; test`: matrix A has fewer than 999999999999999999999999999 rows (file ends at line 13)
31_nonsmith.lean: rc=0, 3.78 s | #snf_cert: attack : 2×2, free rank 0, torsion [2, 3]
32_zero_first.lean: rc=0, 3.79 s | #snf_cert: attack : 2×2, free rank 1, torsion [2]
```

**MEASURED — lectura de las aceptaciones.** `-0` y `0002` se normalizan a los enteros esperados; el entero de 101 dígitos se conserva; tabulaciones en filas y CRLF se aceptan. `+2`, menos Unicode y NBSP se rechazan. La dimensión gigante se rechaza sin intentar completar sus filas. La matriz 0×1 se rechaza por formato; la 1×1 cero se acepta y da rango libre 1. `CERT 1` ahora se acepta (F4): cualquier conclusión previa de incompatibilidad de formatos está superada.

**MEASURED — aceptación parcial del archivo, no de una prueba falsa.** `18_bad_unselected` contiene un bloque final sin matrices y compila al elegir el primero; `17_duplicate_index` permite seleccionar entre títulos repetidos. `23_title_lie`, cuyo título dice `S_999 n=999; BC=0 guaranteed`, produce el mismo cokernel de [2]. Son contraejemplos a «cualquier archivo malformado/corrupto falla», no a la corrección del teorema: el título no es una premisa sobre Burnside. No encontré una matriz del enunciado distinta del bloque A seleccionado.

**MEASURED — barrera del kernel.** `25_bad_A_kernel` y su versión densa fallan en `T·V = D` / `U·A·V = D`; `26_bad_inverse_kernel` y su versión densa fallan en `U·Uinv = 1`. Los cuatro logs contienen después `Unknown identifier attack`, por lo que no quedó el nombre del teorema. Los prechequeos rápidos no son la única barrera.

### F4: `#bc_cert` y `#bc_auto`

**READ — obligación nueva y esencial.** `SNFCert/Lib/BCCert.lean:49–77` fija una tabla T y n; exige `hm`, `hk`, `hA`, chequeos SNF e invariantes. La ruta dispersa tiene `hA : SparseMat.toDense m k A = denseRows k (T.toGTab.relationRows n)`; la densa compara las listas directamente. `:201–205` añade la tabla literal y su prueba `IsGroupTab`; `:241` añade el teorema comprobado por el kernel y `:252` restaura el entorno completo si falla. No basta desactivar `precheck` o `precheck.model` para omitir hA.

**MEASURED — control y ataques.** `python3 /tmp/gpt-snfcert-audit/f4_run.py` ejecutó cada fuente con `lake env lean` y timeout=600; todas las cachés apuntan a `/tmp`. Logs y comandos exactos están en ese script y `f4-results.json`. Se desactivaron ambos prechequeos en todos los casos siguientes:

- **MEASURED:** `F4_positive.lean`, rc=0, 3.77 s. `#bc_cert: Attack : BC_2(C3) ≃+ ℤ^1 × Π ℤ/dᵢ with d = []; A is 4×5 (certificate `/Users/juancagc/Final CAFM Lean/tests/golden/C3.cert`, block `C3 n=2; Oscar snf_with_transform of the Lean model's relation matrix`)`
- **MEASURED:** `F4_other_group.lean`, rc=1, 3.82 s. `#bc_cert: the kernel rejected the check `the number of relation rows of the model equals m (the rows of the certificate's A)` (kernel: (kernel) application type mismatch)`
- **MEASURED:** `F4_wrong_matrix.lean`, rc=1, 3.96 s. `#bc_cert: the kernel rejected the check `the certificate's A is the relation matrix of the model BCModel n (enum table) (entry by entry)` (kernel: (kernel) application type mismatch)`
- **MEASURED:** `F4_wrong_matrix_dense.lean`, rc=1, 3.94 s. `#bc_cert: the kernel rejected the check `the certificate's A is the relation matrix of the model BCModel n (enum table) (entry by entry)` (kernel: (kernel) application type mismatch)`
- **MEASURED:** `F4_malicious_oracle.lean`, rc=1, 4.37 s. `#bc_auto: the kernel rejected the check `the certificate's A is the relation matrix of the model BCModel n (enum table) (entry by entry)` (kernel: (kernel) application type mismatch)`
- **MEASURED:** `F4_poisoned_cache.lean`, rc=1, 3.96 s. `#bc_auto: the kernel rejected the check `the certificate's A is the relation matrix of the model BCModel n (enum table) (entry by entry)` (kernel: (kernel) application type mismatch)`

**MEASURED — contenido de los ataques.** `F4_other_group` combina el grupo C₃ con el certificado S₃, y falla en el número de filas. `F4_wrong_matrix` y `_dense` usan un certificado coherente de la matriz **cero 4×5**, con U/V e inversas identidad, contra el grupo C₃: coinciden las dimensiones, pero falla hA. `F4_malicious_oracle` ejecuta realmente `/tmp/gpt-snfcert-audit/malicious_python`, que ignora la matriz recibida y escribe ese certificado cero en la ruta de salida solicitada. `oracle-called.txt` registra sus argumentos; el mensaje dice `cache MISS, produced by python`. Falla hA. En todos los negativos, los tres `#check` posteriores producen `Unknown identifier` para `Attack`, `Attack.table` y `Attack.isGroup`. El control positivo certifica C₃ con rango libre 1 y torsión vacía, y muestra la tabla esperada.

**MEASURED — control de que la otra matriz tiene un certificado válido.** `lake env lean /tmp/gpt-snfcert-audit/F4_zero_control.lean`, timeout=600, rc=0, 3.66 s, imprime `#snf_cert: validZero : 4×5, free rank 5, torsion []` y axiomas `[propext, Classical.choice, Quot.sound]`. Por tanto los ataques de matriz cero a F4 no dependen de un error en las identidades SNF: fallan precisamente al enlazar A con el modelo. Este control adicional no está contado entre las 36 ejecuciones de la batería original.

**MEASURED — caché envenenada, sin ruptura lógica.** `F4_poisoned_cache` repite en modo `check` la caché dejada por el oráculo: informa `cache HIT` y vuelve a rechazar hA. **READ:** `BCAuto.lean:203` escribe el certificado antes de parsearlo y comprobarlo (`:208–215`). La entrada mala persiste y hace fallar posteriores usos hasta borrarla, como advierte el propio diagnóstico. Conviene validar antes de publicar la caché. Es un problema de disponibilidad/recuperación; no conseguí un teorema falso. `IO.Process.output` (`:94`) tampoco tiene timeout interno: el límite de 600 s fue impuesto por mi harness, no por F4.

**READ — confianza alcanzada por F4.** El oráculo sólo propone testigos SNF y no fija el grupo/n ni puede cambiar la matriz del modelo aceptada. Esto sí implementa el contrato fuerte para el **modelo computable** de la tabla suministrada. `GroupFile.lean:101–137` además comprueba por ejecución compatibilidad/fidelidad de permutaciones y generación, pero esos campos no aparecen en el teorema final. La tabla sigue siendo la entrada matemática autoritativa; identificarla con un grupo nombrado externo y justificar completamente el modelo siguen siendo obligaciones distintas.


### Qué queda certificado y qué no

**READ — frontera correcta del kernel.** `Cert/Lemmas.lean:32` aplica `SparseCertificate.sound` con cinco comprobaciones y dos igualdades para los invariantes; `Cert/Lemmas.lean:49` hace lo mismo con cuatro obligaciones densas. `Cert/Cmd.lean:265` y `:287` obtienen el tipo mediante `inferType value`, de modo que la matriz comprobada y la matriz del enunciado son el mismo argumento. `:157` añade la declaración con `Elab.async false`; `:159` restaura el entorno tras un fallo. No hay una cadena de texto del archivo interpretada como código Lean.

**READ — no se certifica la intención del usuario.** `Cert/Cmd.lean:224` lee el archivo y `:252`/`:279` construye A desde sus datos. No existe un argumento `A_expected` ni una igualdad con una matriz independiente. Si el oráculo sustituye *todo* el certificado por otro válido, la conclusión habla de esa otra A. No es inconsistencia lógica, pero incumple una interpretación fuerte del invariante de `docs/design/library.md:22` y `docs/design/decisions.md:20`. L1 sí reconoce explícitamente esta frontera en sus §§2 y 6.

**READ — tres propiedades diferentes.** (a) Teorema verdadero sobre los literales; (b) esos literales representan fielmente el bloque seleccionado; (c) ese bloque corresponde al problema matemático pedido. El kernel cubre (a); la lectura y conversión del parser intervienen en (b); para P1 no hay una obligación independiente que establezca (c). `bc_of_check` aporta una conexión adicional a `relationRows`, pero sigue sujeto al significado de `BCModel`.

**READ — diagonalización frente a SNF.** `Checker.lean:57` no comprueba divisibilidad; `:69` ofrece `checkSmith` aparte. `Core.lean:134` lo anuncia correctamente. El comando usa el chequeo mínimo, no `checkSmith`; tampoco exige signos positivos o ceros finales. Por tanto `torsionInvariants` puede ser una lista de factores cíclicos que no sea la lista canónica de factores invariantes. No cambiaría el teorema protegido: documentaría esa distinción y ofrecería una opción estricta.

**READ — sintaxis y selección.** `Cert/Parse.lean:65` exige espacios exactos en cabeceras; `:86` permite los separadores de `Char.isWhitespace` en filas. `:119` prohíbe dimensiones cero. `:214–233` valida con `toData` solamente el bloque seleccionado en el formato legacy: un título final sin matrices puede pasar si se selecciona otro bloque. Duplicar títulos es legal al seleccionar por índice, pero ambiguo al seleccionar por prefijo. No confundir aceptar una selección válida con validar semánticamente todos los bloques del archivo.

**READ — reproducibilidad pendiente.** `Cert/Cmd.lean:179` resuelve primero contra el directorio de trabajo, después contra el del archivo Lean (`:182`). `IO.FS.readFile` no registra por sí solo una dependencia Lake; no encontré una regla de entrada de certificados en `lakefile.toml`. L1 §§6–7 ya advierte que editar el certificado puede dejar un `.olean` sin recompilar. Un hash emitido *durante* la elaboración tampoco haría que Lake iniciase esa elaboración: hace falta una dependencia del build o generación explícita del fuente. **NOT DONE:** no medí invalidación con un build; en la primera fase estaba prohibido y en la reanudación no fue necesario construir dependencias.

## 2. Revisión de enunciados y casos vacuos

### Núcleo y presentaciones

**READ.** `Core.lean:25` define el submódulo como la imagen de `A.vecMulLinear`, por tanto las **filas** son relaciones. `Coker` (`:29`) es el cociente de `Fin n → ℤ`. `diagEntry` (`:43`) rellena con cero cuando faltan filas: eso da correctamente los generadores libres de una matriz ancha. La prueba `cokerEquivPiZMod` (`:136`) transporta el submódulo mediante multiplicación por V y después usa cocientes por ideales principales. `Torsion.lean:135` separa ceros, unidades y valores absolutos mayores que uno. No vi cambio de orientación ni pérdida de factores.

**READ.** `Certificate.sound` (`Checker.lean:91`) requiere un certificado con matrices ya tipadas y `c.check = true`; concluye `Nonempty` de una equivalencia aditiva. No afirma que D sea la SNF canónica, ni que A venga de Burnside, ni suministra un algoritmo público para calcular imágenes de generadores. Las inversas derechas bastan para matrices cuadradas enteras: `check_spec` (`:77`) usa `Matrix.isUnit_det_of_right_inverse`, no presupone que el determinante se haya calculado. Dimensiones cero son matemáticamente legítimas en este nivel.

**READ.** El nombre implementado es `Sparse.SparseCertificate` (`Sparse/Soundness.lean:311`), no el `SparseCert` propuesto en el plan. `checkShape` (`:328`) controla tamaños, índices, orden estricto y longitud de d; `check_toCertificate` (`:355`) reduce las identidades dispersas a matrices Mathlib. El producto tiene una hipótesis esencial de rango (`toMat_mulS`, `:175`); se obtiene de WF, no se omite. `addRowF` conserva la suma incluso si se agota el combustible (`:43`): no encontré una vía de pérdida silenciosa de coeficientes en este verificador.

**READ.** `dense_group` no exige WF de las listas: certifica `toMat m n A`, que trunca y rellena. Esto es correcto para su tipo, pero no equivale a verificar el almacenamiento original completo. Análogamente `PresentedGroup m n rows` (`Presentation.lean:38`) no exige `m=rows.length`, aunque su docstring dice que m es el número de filas. Si m es menor, se ignoran filas; índices ≥n tampoco se representan. Los `hm`/`hk` de `bc_of_check` sí cierran la primera posibilidad para ese teorema.

### Grupo por tabla y conexión genérica

**READ.** `FinGroupTable.IsGroupTab` (`Lib/GroupTab.lean:114`) exige forma cuadrada exacta, cierre, `one<size`, identidad por ambos lados, inversa izquierda y asociatividad. Tamaño cero contradice `one_lt`. Si e es otra identidad izquierda, `e*one=one` por e y `e*one=e` por la identidad derecha; luego e=one. No hay un vacío que permita un magma sin identidad o identidades múltiples.

**READ.** `Carrier` (`:249`) envuelve `Fin size`; evita reutilizar accidentalmente la multiplicación modular de `Fin`. Su multiplicación es la tabla (`:260`), y `Group.ofLeftAxioms` (`:277`) usa exactamente los axiomas certificados. `Classical.choose` aparece en la inversa (`:267`): limita la evaluación, no la corrección. Los argumentos hT son pruebas en Prop; la irrelevancia de pruebas evita que dos demostraciones del mismo `IsGroupTab` creen grupos matemáticamente distintos. `enum` (`:286`) enumera todos los índices sin repetición; `enum_tab` (`:300`) identifica su multiplicación con la tabla de entrada.

**READ.** La tabla no tiene un campo que signifique «este grupo es S₃». Una tabla válida de otro grupo pasa legítimamente `IsGroupTab`. `Lib/Examples.lean:60` concluye sobre `Carrier tabS3 tabS3_group`, no sobre `Equiv.Perm (Fin 3)`. Para esta última lectura se necesita una equivalencia de grupos o un puente de enumeraciones. L3/L4 reconoce esa limitación; no la convertiría en una supuesta falla de soundness.

**READ.** `bc_of_check` (`Lib/BCGeneric.lean:41`) fija E y n, exige dos igualdades de dimensiones, igualdad de A con la matriz computada y chequeo SNF mínimo. No hay hipótesis falsa oculta ni supuesto de que el resultado ya sea el grupo buscado. La prueba aplica `PresentedGroup.equiv_of_check` y transporta tamaños. `bc_of_sparse_check` (`:65`) compara la vista densa de A y conserva `checkShape`; no evita el coste de computar el modelo.

**READ.** `GroupEnum`, `BCModel` y la API genérica están restringidos a `G : Type` (`BC/Group.lean:63`, `BC/Model.lean:148`, `Lib/BCGeneric.lean:41`), mientras Roadmap usa `Type*`. Es una limitación de generalidad/reutilización, no inconsistencia. E aporta finitud mediante una lista completa; no hace falta una hipótesis `Fintype G` adicional para que esos enunciados tengan sentido.

### Dos límites del modelo que sí importan

**READ.** `BCModel` es un cociente **definido por programas**. `subgroups_spec` (`BC/SymbolFacts.lean:321`) sólo dice que cada lista encontrada es Nodup, está en rango y es cerrada; `symbol_spec` (`:375`) sólo extrae pertenencia de H a la lista y `isHom` para los caracteres. No expresan que toda subestructura matemática aparezca. Los docstrings de `BC/Group.lean:153` y `BC/Char.lean:82` dan argumentos informales de completitud; no son pruebas Lean de esas afirmaciones.

**READ.** `colOf` (`BC/Model.lean:80`) devuelve `#symbols` si no encuentra el símbolo; tenía un comentario que mencionaba un inexistente `relationRows_inRange`; `cc466c3` corrigió el comentario, no cambió la función. `Presentation.lean:31` pierde ese término al pasar a columnas `Fin n`. Comando de localización: `rg -n 'relationRows_inRange|rowsInRangeOK' SNFCert/BC/*.lean`; en la revisión inicial sólo aparecía el nombre del supuesto teorema en ese comentario y los controles concretos en Tests/Audit; actualmente el comentario reconoce explícitamente la deuda. No encontré un grupo válido que active el agujero; tampoco existe en los enunciados genéricos una prueba que lo excluya. Es una deuda de fidelidad matemática, no una falsificación del cociente definido.

**MEASURED — pruebas de enunciados terminadas.** `python3 /tmp/gpt-snfcert-audit/rerun_statements.py` ejecuta cada archivo con `lake env lean` y timeout=600. Resultado final: `Statements.lean`: rc=0, 3.63 s, `Followup.lean`: rc=0, 3.95 s. Logs: `Statements.log`, `Followup.log`, `statements-final.json`. Las ejecuciones iniciales fallaron por errores de mi prueba (nombre `PresentedGroup` ambiguo; simplificación/instancia de cociente insuficientes; argumento implícito tratado como explícito). Sólo corregí los fuentes de `/tmp`; no cambié el objetivo ni el repositorio. El último intento pasa íntegro, sin `sorry`.

- **MEASURED:** `Statements.lean:17–25` demuestra que tamaño cero es incompatible con `IsGroupTab` y que cualquier identidad izquierda en rango coincide con `T.one`.
- **MEASURED:** `:27–42` demuestra para toda tabla `symbols 0 = []` y para toda enumeración `Subsingleton (BCModel 0 E)`; se usa `Submodule.Quotient.subsingleton_iff`, no una hipótesis adicional sobre E.
- **MEASURED:** `:44–46` comprueba con el kernel la truncación de `toMat` y que `relMatrix` ignora una fila fuera de m o una columna fuera de n. Son propiedades de APIs de bajo nivel; el parser/comando no acepta por ello dimensiones mentirosas.
- **MEASURED:** `:48–50` certifica la tabla `⟨2, [[1,0],[0,1]], 1⟩` y su `enum_tab`. La identidad puede tener índice 1 en `FinGroupTable`; no hay obligación oculta de índice cero en esa estructura (el formato GROUP 1 sí lo fija).
- **MEASURED:** `Statements.lean:5–16` imprime los tipos exactos y axiomas de las ocho declaraciones auditadas. Todas listan sólo `[propext, Classical.choice, Quot.sound]`; `theorem52` mantiene la hipótesis `[Fintype (Subgroup G)]` y trata sus propios cocientes, no `BCModel`.
- **MEASURED:** `Followup.lean:53–64` certifica A=[0,2] de tamaño 1×2 en las rutas dispersa y densa (rango libre 1, torsión [2]); asigna el resultado denso al tipo esperado y comprueba con `fail_if_success` que no se puede asignar a la matriz [0,3].
- **MEASURED:** `Followup.lean:66–75` produce `relB2 3 [ss,ss1,ss2,ss3] ss = [[(0,1),(1,-1),(2,-1),(3,-1)]]`; `theta_row` depende sólo de `[propext]`. Construí caracteres coordenados sobre nueve índices y el núcleo diagonal [0,4,8]. Es una prueba sintética del término Θ₂ y su signo, sin probar que esa lista sea la enumeración completa de símbolos de BC₃(C₃×C₃).

**MEASURED — extracto final de Followup.log.**

```text
#snf_cert: rect : 1×2, free rank 1, torsion [2]
#snf_cert: rectDense : 1×2, free rank 1, torsion [2]
'rect' depends on axioms: [propext, Classical.choice, Quot.sound]
'rectDense' depends on axioms: [propext, Classical.choice, Quot.sound]
'theta_row' depends on axioms: [propext]
```


## 3. Modelo frente al artículo

**MEASURED — acceso.** `curl -sSL --max-time 45 https://arxiv.org/pdf/2112.12801 -o /tmp/gpt-snfcert-audit/paper.pdf` falló con `curl: (6) Could not resolve host: arxiv.org`. El navegador de fuentes sí devolvió el PDF v1, 19 páginas, texto de §4 (pp. 5–8). Los intentos de capturas de las páginas 6 y 8 fallaron con `Cache miss`; no afirmo haber inspeccionado visualmente las fórmulas renderizadas. Fuente: [Tschinkel–Yang–Zhang, arXiv:2112.12801v1](https://arxiv.org/pdf/2112.12801).

**READ — cotejo del artículo (pp. 5–6).** (C) transporta H, Y y caracteres por conjugación; (V) anula una pareja cuya suma es cero; (4.1) elimina una copia repetida; (4.2) introduce dos diferencias y añade Θ₂ salvo la condición de pertenencia al subgrupo generado por la diferencia. El grado cero tiene convención propia: `SC₀(G)=ℤ` (p. 6) y `BC₀(G)=ℤ` (p. 8). [Artículo](https://arxiv.org/pdf/2112.12801).

**READ — correspondencia del código, para n≥1.** `BC/Model.lean:87` recorre todos los elementos de T; `BC/Char.lean:98` evalúa el carácter transportado en `g⁻¹h'g`. `Model.lean:98` usa dos posiciones i<j, permitiendo valores iguales si ocupan dos posiciones. `:114` elimina la copia j en el caso igual. `:119` y `:120` reemplazan respectivamente bi por bi−bj y bj por bj−bi; `:121` pone coeficientes 1,−1,−1. `:123` busca cualquier carácter original en `charSpan [δ]`. La otra rama conserva Y, filtra el núcleo de δ, restringe todos los caracteres y añade coeficiente −1 (`:129–133`). Es el signo correcto al llevar todos los términos al lado izquierdo.

**READ — valoración: dudas concretas, sin inventar una discrepancia de signos.** La interpretación de (V) mediante posiciones es la coherente con secuencias y con la formulación de blowup; usar el mismo único carácter dos veces añadiría una relación distinta. El tratamiento de (O) mediante listas ordenadas requiere que la enumeración y la ordenación produzcan exactamente representantes sin duplicados. El uso de caracteres `H→ZMod exponent(G)` requiere su identificación con el dual complejo; no basta la corrección de `isHom` sobre candidatos. Finalmente, hay que demostrar que los símbolos transformados —en particular la restricción de Θ₂— pertenecen a la lista, para que no se pierdan por `colOf`. No obtuve un contraejemplo positivo de grado a estas tres expectativas.

**READ — discrepancia de alcance en grado cero.** `symbolsOfH` usa `List.range n` (`Model.lean:60`); con n=0 no hay símbolos. `BCModel 0 E` es entonces un cociente de un grupo trivial. La especificación sólo promete n≥1 (`docs/spec/bc_definition.md:10`). El antiguo docstring de `bc_of_check` describía n≥0; **READ — corregido:** `cc466c3`, `Lib/BCGeneric.lean:38–40`, ahora delimita expresamente n≥1 y reconoce que grado cero no representa el artículo. La definición no cambió; si se desea la versión graduada, añadir una definición de biblioteca con la convención de grado cero. No modificaría a escondidas el modelo protegido.

**READ — Roadmap no rellena ese puente.** `Thm52Sym.lean:94` usa subgrupos Mathlib y multiconjuntos de funciones a Circle, con caracteres no triviales, longitud positiva y núcleo común trivial. La equivalencia de esta última condición con generación del dual está explicada informalmente (`:86`), no conectada a `GTab.generates`. `Thm52Conj.lean:227` demuestra una equivalencia entre dos cocientes de `FreeSym`; su hipótesis de finitud es `[Fintype (Subgroup G)]` en la sección (`:158`), y la equivalencia está inducida por `PsiEquiv`. No es un teorema sobre `BCModel`, ni por sí solo la descomposición completa por bloques [H,Y]. A n=0 sus símbolos también son imposibles (`card_pos` y `card_le`), de modo que la equivalencia abstracta en ese grado es válida pero no representa la convención graduada del artículo.

## 4. Plan, confianza, capas y antecedentes

**READ — valoración: qué conservar.** Separar P1 (cokernel de una matriz), P2 (modelo finito computable) y P3 (puente estructural para escalar) es una buena decisión. Los certificados no necesitan un algoritmo SNF formalmente verificado para producir teoremas correctos. El checker disperso es una contribución práctica específica; evitaría vender las pruebas generales de estructura como una nueva teoría matemática.

**READ — contrato actualizado.** P1 (`#snf_cert`) sigue tomando el problema del archivo; esa interfaz es legítima si el archivo es la entrada del usuario, pero es insuficiente si un productor externo debía resolver otra matriz ya fijada. F4 sí separa entrada y testigo para BC, como se midió arriba. La incompatibilidad `CERT 1` de L2/L5 con el antiguo parser quedó resuelta (`Cert/Parse.lean:94–119,214–227`). F4 también evita el desajuste 24×11 de Julia frente a 26×11 de Lean: pide al productor SNF de la matriz que calcula Lean, sin pedirle calcular Burnside. Por ello retiro como pendiente el pegado L2/L5→P2 que figuraba en el borrador anterior. No demuestra igualdad entre las dos presentaciones originales ni el puente estructural del Teorema 5.2.

**READ — una alternativa del plan pierde una obligación.** `library.md:122` propone aceptar la tabla cerrada del exportador y comprobar sólo axiomas, como alternativa a cerrar generadores de permutaciones en Lean. Eso certifica *un* grupo; no que sea el subgrupo generado por las permutaciones que pidió el usuario. F4 añade controles ejecutables de representación/fidelidad/generación en `GroupFile`, pero no los incorpora como conclusión Lean; hay que anunciar que la tabla misma es la entrada matemática autoritativa, o añadir el puente formal. La etiqueta de nombre no sustituye ninguna de esas pruebas.

**MEASURED — capas actuales.** `python3 scripts/check_layers.py` devuelve `import violations: 6 (6 known, 0 new)` y `check_layers: OK`; con `--strict` devuelve código 1 y `check_layers: FAIL`. Son `PsiS3`→`BC2S3`, `Data.Sparse.S3`, y `Thm52Cross`→los tres `BC2*`, `SparseInstances`. El script `/tmp/gpt-snfcert-audit/inspect.py`, que sigue imports locales, da `Cmd closure repository modules: 9` y `Cmd closure Data or Stage: []`. La separación de P1 sí existe. La promesa de que Examples no es dependencia de Scale (`lakefile.toml:57`) no se cumple.

**READ.** `lakefile.toml:4` sigue usando el agregado como único default; éste importa los tests grandes y material modular (`SNFCert.lean:42–51`). Definir varias `lean_lib` no equivale a tener varios paquetes pequeños ni a garantizar un build externo mínimo. La superposición con la librería agregada está reconocida por F1; no encontré una falla lógica por ella. Falta una prueba de consumidor externo sin depender de la caché local. El chequeo textual de imports tampoco es un parser Lean completo (`scripts/check_layers.py:85`): sólo reconoce una forma de línea; conviene no presentarlo como una garantía universal de aislamiento.

**READ — valoración: riesgos/plazos.** Las fases F2–F4 presupuestan 2–3, 3–4 y 3 días (`library.md:203–205`), pero falta presupuestar integración entre formatos, generadores/tabla, matriz directa/retículo, caché reproducible, dependencias Lake, LSP y revisión humana de los enunciados. La escala no depende sólo de |G|: también de n y del número de símbolos; «|G|≤24 en <10 min» (`:35`) sin acotar n no es un criterio realista. De aquí al 9 de diciembre priorizaría P1 con entrada anclada, formato estable y proyecto externo, y P2 como resultados concretos con límites declarados. El oráculo automático ya existe con F4; priorizaría estabilizarlo. Dejaría P3 y una release «completa» como objetivos condicionales. El informe F4 §7 registra fallos por recursión del kernel para D₁₀ y S₄; es evidencia READ de que el criterio genérico |G|≤24 aún no está satisfecho, aunque la ruta especializada R9 sí alcance A₅. La exclusión de completitud del criterio «completa» (`:38`) es aceptable para una biblioteca del modelo ejecutable, pero no para anunciar identificación general con el objeto matemático sin una reserva prominente.

### Antecedentes y objeciones previsibles

**READ — Mathlib local, versión fijada.** `rg -n 'smithNormalForm' .lake/packages/mathlib/Mathlib/LinearAlgebra/FreeModule/PID.lean` localiza `Module.Basis.SmithNormalForm` (`:407`) y `Submodule.smithNormalForm` (`:532`, no computable). `FreeModule/Finite/Quotient.lean:83` tiene `quotientEquivPiZMod`, para submódulo de rango completo. Leí esos enunciados: ya existe buena parte del álgebra abstracta, pero no reemplazan directamente la certificación de U,A,V concretos rectangulares con parte libre. Incluso el nombre Smith en la estructura de bases local no exige una cadena de divisibilidad: hay que comparar tipos, no nombres.

**READ — Isabelle.** La entrada oficial [Smith_Normal_Form de AFP](https://isa-afp.org/entries/Smith_Normal_Form.html), de Jose Divasón, anuncia un algoritmo verificado, ejecución sobre dominios euclídeos y unicidad; incluye `Smith_Certified`. No reconstruí sus pruebas ni ejecuté Isabelle. **READ — valoración:** SNFCert debería presentarse como integración y verificación especializada en Lean, no como la primera formalización o primera arquitectura de certificados SNF.

**READ — hex, límites de esta comparación.** Consulté el [README oficial de hex](https://github.com/leanprover/hex/blob/main/README.md): separa bibliotecas computacionales sin Mathlib de sus puentes teóricos. No pude recuperar por web los archivos de Smith del commit `84fc884...`; el vendor tampoco existe en este checkout. Los detalles de `smith`, `SmithQuotient` y tiempos comparativos aquí son **READ del informe C3**, no una auditoría independiente de hex. **NOT DONE:** no completé una revisión independiente de los puentes locales de `experiments/hexprobe`. No repito como propiedad universal actual la restricción histórica «sólo funciona bajo lake build» de C3. **READ — valoración:** conservar la comparación como evidencia versionada, evaluar reutilizar/interoperar, y justificar el checker propio por su formato disperso y casos de uso, sin prometer superioridad no medida.

**READ — valoración: qué objetaría un revisor comunitario.** `import Mathlib` en el núcleo, tipos limitados a `Type`, nombres genéricos de auxiliares públicos, duplicación de representaciones/árboles, `Nonempty` donde algunos usuarios quieren una equivalencia usable, rutas dependientes del cwd, archivos externos invisibles al build, falta de una prueba downstream independiente en esta auditoría (la licencia MIT ya se añadió en `cc466c3`). Son prioridades de mantenibilidad; ninguna por sí sola invalida los teoremas. Lo más serio seguiría siendo la fidelidad del enunciado y la completitud de enumeraciones, no el número de tácticas automáticas empleadas.

## 5. Honestidad documental

**READ — corregido durante la revisión.** `git show cc466c3 --stat` y lectura de los archivos confirman: licencia MIT; `BCGeneric.lean:38–40` delimita n≥1; `Model.lean:80–81` reconoce la ausencia del teorema general de rango; NOTES actualiza el estado de integración; TRUST actualiza Norton/R8; R6 §0 distingue prueba escrita de prueba Lean. Retiro esos puntos como fallos documentales actuales. No atribuyo esas ediciones a mis herramientas.

**READ — afirmaciones que todavía requieren precisión.**

- **READ:** `TRUST.md:44` conserva «A wrong datum makes the kernel check fail». Mis casos `18_bad_unselected`, `23_title_lie` y la sustitución por un certificado coherente muestran que la frase necesita limitarse a obligaciones del enunciado/bloque seleccionado. `TRUST.md:5` ya contiene la reserva de que se puede probar un enunciado verdadero sobre otra matriz; esa formulación es más honesta.
- **READ:** `README.md:20–23` mezcla resultados sobre grupos y certificados de matrices bajo «group computations». Para D₅/D₇/S₅/S₆ hay que nombrar el teorema exacto y aclarar qué conecta A con el modelo. Para A₅ **ya no** es correcto decir que sólo hay un cokernel externo: R9 aporta `BC2_A5` sobre `BCModel 2 a5E`.
- **READ:** `TRUST.md:88` dice que grupos del tamaño de A₅ no están certificados contra la definición; R9 lo contradice para el modelo ejecutable. `:80` también debería distinguir puente estructural pendiente de cómputo directo ya realizado. `README.md:15` aún enumera sólo los tres casos anteriores del modelo. Son desactualizaciones, no pruebas de inconsistencia.
- **READ:** `docs/design/library.md:5` sigue diciendo «Nada de lo que está en §5–§8 existe todavía», aunque F4 implementa parte sustancial. Hace falta un estado actual fechado, separando comandos existentes, límites genéricos y rutas especializadas.
- **READ:** L1, resumen 6, «A corrupted file never yields a theorem» es demasiado amplio: se comprueba el bloque seleccionado y las obligaciones del literal, no toda corrupción ni su procedencia. L1 y L3/L4 deben leerse como informes históricos; sus avisos originales de que no se importaban por la raíz ya no describen el árbol actual.
- **READ:** R9 §0 llama «from the definition» al resultado. Su declaración sí es sobre `BCModel` del grupo Mathlib A₅; sigue heredando la deuda general de fidelidad/completitud del modelo. Conviene escribir «desde el modelo ejecutable revisado» y enlazar esa deuda, sin quitar mérito al enlace formal alcanzado.

**MEASURED — R9, enunciado y axiomas disponibles.** `lake env lean /tmp/gpt-snfcert-audit/R9_statement.lean`, rc=0, 3.66 s:

```text
SNFCert.BC.BC2_A5 : Nonempty (SNFCert.BC.BCModel 2 SNFCert.BC.a5E ≃+ (Fin 3 → ZMod 2))
'SNFCert.BC.BC2_A5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**READ — qué enlaza R9.** `BC/BC2A5.lean:30–35` transporta símbolos y pertenencia a filas desde StageF; `:38–71` conecta la matriz dispersa y su SNF; `:84–97` aplica `BCModel.nonempty_equiv_of_mem_iff`. No necesita igualdad de listas de filas, sino igualdad de sus miembros y, por ello, del submódulo generado. **NOT DONE:** no reconstruí los 26 módulos StageF/A5 ni audité en detalle todos los lemas nuevos de `Fast.lean`; consultar el enunciado/axiomas importados no equivale a repetir ese build.

**READ — reservas bien formuladas.** TRUST §§2–4 nombra completitud, independencia del orden y puente pendiente; F4 reconoce que sus programas externos no están aislados y que Lake no sigue los archivos de entrada; L3/L4 distingue la tabla de un grupo Mathlib nombrado; L2/L5 explica 24×11 frente a 26×11. `NOTES.md:186` ya corrigió la antigua sobreafirmación Q/Ψ. El problema principal es mantener estas reservas coherentes con los resúmenes y con los avances nuevos.

## 6. Diez arreglos concretos, por valor

**NOT DONE — propuestas.** Estimaciones orientativas de días de trabajo concentrado con revisión, no mediciones ni promesas de calendario; ordenadas por utilidad para entregar una biblioteca fiable antes del 9 de diciembre.

1. **Fijar el problema de P1 por separado del certificado.** Variante de `#snf_cert` con matriz objetivo Lean y hA; negativo con certificado válido de otra A. F4 ya hace esto para BC: reutilizar su patrón. **2–4 días.**
2. **Registrar entradas externas en el build.** Dependencias Lake o generación explícita versionada; prueba que cambiar sólo `.cert`/`.group` obliga a recompilar. **1–3 días.**
3. **Cerrar la pérdida silenciosa por `colOf`.** Wrapper certificado con rango/Nodup y, después, clausura general de símbolos bajo C/B2/Θ₂. El comentario ya se corrigió; falta la garantía. **1–2 días** para checks; **1–3 semanas** para teoremas generales (incierto).
4. **Actualizar un único mapa de confianza.** Incorporar F4/R9 y distinguir BCModel, grupo del artículo, matriz externa y grupo nombrado; incluir estas regresiones en CI. **1–2 días.**
5. **Prueba downstream y límites de empaquetado.** Consumidor externo mínimo; eliminar las seis aristas Scale→Examples conocidas; medir imports precisos. La licencia ya está resuelta. **2–4 días.**
6. **Publicar caché sólo tras validación y limitar productores.** Archivo temporal, validación kernel y renombrado; invalidación/recuperación clara y timeout configurable con limpieza del proceso. **1–3 días.**
7. **Completar casos frontera del formato.** Política explícita de bloques no seleccionados; matrices 0×n/m×0/0×0; casos de grupo trivial/presentación sin relaciones; evitar que la API útil falle por un límite del formato. **2–4 días.**
8. **Distinguir diagonalización y SNF canónica.** Opción estricta de divisibilidad/normalización y términos «factores cíclicos» para el modo mínimo. Negativos diag(2,3), ceros iniciales y signos. **½–1 día.**
9. **Uniformar el alcance n≥1.** Propagar la corrección de BCGeneric a todos los docstrings y guías. Si se requiere objeto graduado, wrapper con BC₀=ℤ, sin cambiar a escondidas el modelo protegido. **½ día** de documentación; **1–3 días** para wrapper y puentes.
10. **Separar la fase matemática pendiente.** Completitud de subgrupos/caracteres, independencia de enumeración y equivalencia con símbolos abstractos antes de prometer identificación general con el artículo. **Varias semanas o más**; fuera del compromiso mínimo del curso. R9 y F4 reducen la deuda de cómputo, no sustituyen estos teoremas.

## Lo que no pude comprobar

**NOT DONE — límites finales.**

- No hubo build limpio ni build global, auditoría exhaustiva de todos los `.olean`, medición de memoria ni comprobación de invalidación de dependencias Lake. Usé los imports compilados disponibles. Las pruebas nuevas se elaboraron y sus declaraciones nuevas se comprobaron en el kernel; los teoremas importados se inspeccionaron, no se reconstruyeron todos.
- No ejecuté Julia/OSCAR ni accedí a `~/Groups`; el oráculo malicioso es un ejecutable propio en `/tmp`. No probé agotamiento de memoria, concurrencia de cachés ni un productor que nunca termina. Las 36 variantes no constituyen fuzzing exhaustivo ni una prueba universal de corrección del parser.
- No hallé un contraejemplo positivo de grado a la semántica C/V/B2; tampoco probé completitud, independencia del orden, clausura general de símbolos ni equivalencia con el objeto del artículo. La prueba Θ₂ es un test sintético del generador de filas, no una certificación de todo BC₃ de un grupo real.
- El PDF se leyó como texto extraído; no conseguí renderizar sus páginas. No ejecuté Isabelle, no reconstruí hex ni validé sus comparativas de rendimiento. Los informes ajenos son fuentes READ.
- No revisé exhaustivamente el código nuevo de R9, no repetí su cómputo A₅, ni medí F4 sobre grupos grandes/n≥3. No probé LSP, consumidor externo o plataformas distintas.

**READ — conclusión acotada.** No encontré una ruptura de soundness. Sí confirmé tolerancias de formato, diferencia entre un certificado válido y el problema pretendido, y una caché que conserva respuestas rechazadas. F4 cierra la sustitución de matriz del oráculo respecto de BCModel; la frontera matemática más importante sigue siendo justificar el modelo y sus enumeraciones. El grado cero queda fuera del alcance documentado, y las limitaciones de rendimiento/imports no deben confundirse con validez lógica.


**MEASURED — estado final del checkout.** `git rev-parse HEAD` devolvió `cc466c376bc6f8e5abf7aaeaaac32533f5e4ce33`; `git status --porcelain` no produjo salida. Ver `final-state.json`. No hay modificaciones pendientes del repositorio al cerrar esta revisión.
