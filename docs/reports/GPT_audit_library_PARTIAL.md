> **PARCIAL — informe incompleto de Codex (GPT).** El agente se quedó sin cuota de ChatGPT (límite de uso hasta las 3:26 AM del 5 nov) antes de terminar.
> Faltan: los resultados de los 15+ ataques adversarios contra `#snf_cert` (todos los intentos hicieron *timeout* de 60 s con el Mac cargado: `/tmp/gpt-snfcert-audit/results.json`),
> los resultados de las pruebas de enunciados, y los marcadores `[RESULTADOS]`, `[PRUEBAS DE ENUNCIADOS]`, `[COMPLETAR]`, `[LIMITES FINALES]` del texto.
> Lo demás es lectura de código (READ) y opinión (OPINION) del auditor; las afirmaciones **no** han sido re-verificadas por Claude. Texto recuperado de `/tmp/gpt-snfcert-audit/report-draft.md`.

1. **READ:** no encontré una vía para demostrar un enunciado falso en los verificadores denso o disperso.
2. **MEASURED:** [RESULTADOS ADVERSARIALES PENDIENTES].
3. **READ:** `#snf_cert` comprueba el cokernel de la matriz leída; no recibe una matriz objetivo independiente.
4. **READ:** la cadena de divisibilidad de Smith no es una obligación del comando; la descomposición sigue siendo válida.
5. **READ:** `IsGroupTab` excluye tamaño cero y fuerza identidad única; no identifica una tabla con un grupo nombrado externamente.
6. **READ:** `bc_of_check` liga el certificado al modelo computable, pero no prueba completitud ni independencia de la enumeración.
7. **READ:** hay un desacuerdo concreto en grado cero: `BCModel 0 E` es trivial; el artículo establece `BC₀(G)=ℤ`.
8. **READ:** (C), (V) y los signos/ramas de (B2), incluida Θ₂, concuerdan con la lectura positiva del grado en la especificación.
9. **OPINION:** priorizaría un P1 reproducible y una descripción precisa de P2 antes que prometer v0.5 automática para diciembre.
10. **READ:** varias advertencias son honestas, pero TRUST/README/planes necesitan distinguir validez del teorema, fidelidad de entrada y completitud del modelo.

# Auditoría independiente de la biblioteca SNFCert

Auditor: Codex/OpenAI; revisión nueva del código, sin delegación. Base observada: `4d3c308872c30ee349f941b39f60f933a8564cdf`, rama `master`, árbol inicialmente limpio. Fecha local: 4–5 noviembre de 2026. **MEASURED** significa que ejecuté el comando aquí; **READ**, que inspeccioné una definición, una prueba o una fuente; **OPINION**, una valoración o estimación. Los resultados de los informes anteriores se citan como READ, nunca como mediciones nuevas.

Se respetó la restricción de no ejecutar `lake build`, no cambiar de rama, no hacer commits ni tocar `~/Groups`. Los experimentos están bajo `/tmp/gpt-snfcert-audit`; el único entregable del repositorio es este informe. Los números de línea corresponden al árbol auditado.

## 1. Ataques contra `#snf_cert`

[RESULTADOS]

### Qué queda certificado y qué no

**READ — frontera correcta del kernel.** `Cert/Lemmas.lean:32` aplica `SparseCertificate.sound` con cinco comprobaciones y dos igualdades para los invariantes; `Cert/Lemmas.lean:49` hace lo mismo con cuatro obligaciones densas. `Cert/Cmd.lean:265` y `:287` obtienen el tipo mediante `inferType value`, de modo que la matriz comprobada y la matriz del enunciado son el mismo argumento. `:157` añade la declaración con `Elab.async false`; `:159` restaura el entorno tras un fallo. No hay una cadena de texto del archivo interpretada como código Lean.

**READ — no se certifica la intención del usuario.** `Cert/Cmd.lean:224` lee el archivo y `:252`/`:279` construye A desde sus datos. No existe un argumento `A_expected` ni una igualdad con una matriz independiente. Si el oráculo sustituye *todo* el certificado por otro válido, la conclusión habla de esa otra A. No es inconsistencia lógica, pero incumple una interpretación fuerte del invariante de `docs/design/library.md:22` y `docs/design/decisions.md:20`. L1 sí reconoce explícitamente esta frontera en sus §§2 y 6.

**READ — tres propiedades diferentes.** (a) Teorema verdadero sobre los literales; (b) esos literales representan fielmente el bloque seleccionado; (c) ese bloque corresponde al problema matemático pedido. El kernel cubre (a); la lectura y conversión del parser intervienen en (b); para P1 no hay una obligación independiente que establezca (c). `bc_of_check` aporta una conexión adicional a `relationRows`, pero sigue sujeto al significado de `BCModel`.

**READ — diagonalización frente a SNF.** `Checker.lean:57` no comprueba divisibilidad; `:69` ofrece `checkSmith` aparte. `Core.lean:134` lo anuncia correctamente. El comando usa el chequeo mínimo, no `checkSmith`; tampoco exige signos positivos o ceros finales. Por tanto `torsionInvariants` puede ser una lista de factores cíclicos que no sea la lista canónica de factores invariantes. No cambiaría el teorema protegido: documentaría esa distinción y ofrecería una opción estricta.

**READ — sintaxis y selección.** `Cert/Parse.lean:65` exige espacios exactos en cabeceras; `:86` permite los separadores de `Char.isWhitespace` en filas. `:108` prohíbe dimensiones cero. `:214` valida con `toData` solamente el bloque seleccionado: un título final sin matrices puede pasar si se selecciona otro bloque. Duplicar títulos es legal al seleccionar por índice, pero ambiguo al seleccionar por prefijo. No confundir aceptar una selección válida con validar semánticamente todos los bloques del archivo.

**READ — reproducibilidad pendiente.** `Cert/Cmd.lean:179` resuelve primero contra el directorio de trabajo, después contra el del archivo Lean (`:182`). `IO.FS.readFile` no registra por sí solo una dependencia Lake; no encontré una regla de entrada de certificados en `lakefile.toml`. L1 §§6–7 ya advierte que editar el certificado puede dejar un `.olean` sin recompilar. Un hash emitido *durante* la elaboración tampoco haría que Lake iniciase esa elaboración: hace falta una dependencia del build o generación explícita del fuente. No medí invalidación con un build porque estaba prohibido.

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

**READ.** `colOf` (`BC/Model.lean:80`) devuelve `#symbols` si no encuentra el símbolo y menciona un inexistente `relationRows_inRange`. `Presentation.lean:31` pierde ese término al pasar a columnas `Fin n`. Comando de localización: `rg -n 'relationRows_inRange|rowsInRangeOK' SNFCert/BC/*.lean`; sólo aparece el nombre del supuesto teorema en ese comentario, y los controles concretos en Tests/Audit. No encontré un grupo válido que active el agujero; tampoco existe en los enunciados genéricos una prueba que lo excluya. Es una deuda de fidelidad matemática, no una falsificación del cociente definido.

[PRUEBAS DE ENUNCIADOS]

## 3. Modelo frente al artículo

**MEASURED — acceso.** `curl -sSL --max-time 45 https://arxiv.org/pdf/2112.12801 -o /tmp/gpt-snfcert-audit/paper.pdf` falló con `curl: (6) Could not resolve host: arxiv.org`. El navegador de fuentes sí devolvió el PDF v1, 19 páginas, texto de §4 (pp. 5–8). Los intentos de capturas de las páginas 6 y 8 fallaron con `Cache miss`; no afirmo haber inspeccionado visualmente las fórmulas renderizadas. Fuente: [Tschinkel–Yang–Zhang, arXiv:2112.12801v1](https://arxiv.org/pdf/2112.12801).

**READ — cotejo del artículo (pp. 5–6).** (C) transporta H, Y y caracteres por conjugación; (V) anula una pareja cuya suma es cero; (4.1) elimina una copia repetida; (4.2) introduce dos diferencias y añade Θ₂ salvo la condición de pertenencia al subgrupo generado por la diferencia. El grado cero tiene convención propia: `SC₀(G)=ℤ` (p. 6) y `BC₀(G)=ℤ` (p. 8). [Artículo](https://arxiv.org/pdf/2112.12801).

**READ — correspondencia del código, para n≥1.** `BC/Model.lean:87` recorre todos los elementos de T; `BC/Char.lean:98` evalúa el carácter transportado en `g⁻¹h'g`. `Model.lean:98` usa dos posiciones i<j, permitiendo valores iguales si ocupan dos posiciones. `:114` elimina la copia j en el caso igual. `:119` y `:120` reemplazan respectivamente bi por bi−bj y bj por bj−bi; `:121` pone coeficientes 1,−1,−1. `:123` busca cualquier carácter original en `charSpan [δ]`. La otra rama conserva Y, filtra el núcleo de δ, restringe todos los caracteres y añade coeficiente −1 (`:129–133`). Es el signo correcto al llevar todos los términos al lado izquierdo.

**OPINION — dudas concretas, sin inventar una discrepancia de signos.** La interpretación de (V) mediante posiciones es la coherente con secuencias y con la formulación de blowup; usar el mismo único carácter dos veces añadiría una relación distinta. El tratamiento de (O) mediante listas ordenadas requiere que la enumeración y la ordenación produzcan exactamente representantes sin duplicados. El uso de caracteres `H→ZMod exponent(G)` requiere su identificación con el dual complejo; no basta la corrección de `isHom` sobre candidatos. Finalmente, hay que demostrar que los símbolos transformados —en particular la restricción de Θ₂— pertenecen a la lista, para que no se pierdan por `colOf`. No obtuve un contraejemplo positivo de grado a estas tres expectativas.

**READ — discrepancia de alcance en grado cero.** `symbolsOfH` usa `List.range n` (`Model.lean:60`); con n=0 no hay símbolos. `BCModel 0 E` es entonces un cociente de un grupo trivial. La especificación sólo promete n≥1 (`docs/spec/bc_definition.md:10`), pero `bc_of_check` describe explícitamente n≥0 (`Lib/BCGeneric.lean:31`) y llama al resultado `BC_n(G)`. La corrección mínima es delimitar públicamente n>0; si se desea la versión graduada, añadir una definición de biblioteca con la convención de grado cero. No modificaría a escondidas el modelo protegido.

**READ — Roadmap no rellena ese puente.** `Thm52Sym.lean:94` usa subgrupos Mathlib y multiconjuntos de funciones a Circle, con caracteres no triviales, longitud positiva y núcleo común trivial. La equivalencia de esta última condición con generación del dual está explicada informalmente (`:86`), no conectada a `GTab.generates`. `Thm52Conj.lean:227` demuestra una equivalencia entre dos cocientes de `FreeSym`; su hipótesis de finitud es `[Fintype (Subgroup G)]` en la sección (`:158`), y la equivalencia está inducida por `PsiEquiv`. No es un teorema sobre `BCModel`, ni por sí solo la descomposición completa por bloques [H,Y]. A n=0 sus símbolos también son imposibles (`card_pos` y `card_le`), de modo que la equivalencia abstracta en ese grado es válida pero no representa la convención graduada del artículo.

## 4. Plan, confianza, capas y antecedentes

**OPINION — qué conservar.** Separar P1 (cokernel de una matriz), P2 (modelo finito computable) y P3 (puente estructural para escalar) es una buena decisión. Los certificados no necesitan un algoritmo SNF formalmente verificado para producir teoremas correctos. El checker disperso es una contribución práctica específica; evitaría vender las pruebas generales de estructura como una nueva teoría matemática.

**READ — el contrato todavía no es de punta a punta.** `docs/design/library.md:22` prohíbe construir el enunciado desde el oráculo, pero `:104` permite expresamente que `#snf_cert` lo construya desde el archivo. La distinción correcta es entre entradas que fijan el problema y testigos que justifican la respuesta. `bc_of_check` respeta esa distinción en su tipo; el comando P1 no la impone. L2/L5 declara que `#bc_auto` no existe y que no ha certificado `A=relationRows`. El exportador produce `CERT 1`; L1 lee v0. Además, L2/L5 registra S₃ directo 24×11 frente a 26×11 del modelo Lean. Una prueba de igualdad literal no puede cerrar matrices con distinto número de filas: falta una ruta canónica idéntica o un certificado de igualdad del retículo/cambio de presentación.

**READ — una alternativa del plan pierde una obligación.** `library.md:122` propone aceptar la tabla cerrada del exportador y comprobar sólo axiomas, como alternativa a cerrar generadores de permutaciones en Lean. Eso certifica *un* grupo; no que sea el subgrupo generado por las permutaciones que pidió el usuario. Hace falta verificar la representación, su fidelidad y la generación/completitud, o anunciar que la tabla misma es la entrada matemática autoritativa. La etiqueta de nombre no sustituye ninguna de esas pruebas.

**MEASURED — capas actuales.** `python3 scripts/check_layers.py` devuelve `import violations: 6 (6 known, 0 new)` y `check_layers: OK`; con `--strict` devuelve código 1 y `check_layers: FAIL`. Son `PsiS3`→`BC2S3`, `Data.Sparse.S3`, y `Thm52Cross`→los tres `BC2*`, `SparseInstances`. El script `/tmp/gpt-snfcert-audit/inspect.py`, que sigue imports locales, da `Cmd closure repository modules: 9` y `Cmd closure Data or Stage: []`. La separación de P1 sí existe. La promesa de que Examples no es dependencia de Scale (`lakefile.toml:57`) no se cumple.

**READ.** `lakefile.toml:4` sigue usando el agregado como único default; éste importa los tests grandes y material modular (`SNFCert.lean:42–51`). Definir varias `lean_lib` no equivale a tener varios paquetes pequeños ni a garantizar un build externo mínimo. La superposición con la librería agregada está reconocida por F1; no encontré una falla lógica por ella. Falta una prueba de consumidor externo sin depender de la caché local. El chequeo textual de imports tampoco es un parser Lean completo (`scripts/check_layers.py:85`): sólo reconoce una forma de línea; conviene no presentarlo como una garantía universal de aislamiento.

**OPINION — riesgos/plazos.** Las fases F2–F4 presupuestan 2–3, 3–4 y 3 días (`library.md:203–205`), pero falta presupuestar integración entre formatos, generadores/tabla, matriz directa/retículo, caché reproducible, dependencias Lake, LSP y revisión humana de los enunciados. La escala no depende sólo de |G|: también de n y del número de símbolos; «|G|≤24 en <10 min» (`:35`) sin acotar n no es un criterio realista. De aquí al 9 de diciembre priorizaría P1 con entrada anclada, formato estable y proyecto externo, y P2 como resultados concretos con límites declarados. Dejaría oráculo automático, P3 y cualquier release «completa» como objetivos condicionales. La exclusión de completitud del criterio «completa» (`:38`) es aceptable para una biblioteca del modelo ejecutable, pero no para anunciar identificación general con el objeto matemático sin una reserva prominente.

### Antecedentes y objeciones previsibles

**READ — Mathlib local, versión fijada.** `rg -n 'smithNormalForm' .lake/packages/mathlib/Mathlib/LinearAlgebra/FreeModule/PID.lean` localiza `Module.Basis.SmithNormalForm` (`:407`) y `Submodule.smithNormalForm` (`:532`, no computable). `FreeModule/Finite/Quotient.lean:83` tiene `quotientEquivPiZMod`, para submódulo de rango completo. Leí esos enunciados: ya existe buena parte del álgebra abstracta, pero no reemplazan directamente la certificación de U,A,V concretos rectangulares con parte libre. Incluso el nombre Smith en la estructura de bases local no exige una cadena de divisibilidad: hay que comparar tipos, no nombres.

**READ — Isabelle.** La entrada oficial [Smith_Normal_Form de AFP](https://isa-afp.org/entries/Smith_Normal_Form.html), de Jose Divasón, anuncia un algoritmo verificado, ejecución sobre dominios euclídeos y unicidad; incluye `Smith_Certified`. No reconstruí sus pruebas ni ejecuté Isabelle. **OPINION:** SNFCert debería presentarse como integración y verificación especializada en Lean, no como la primera formalización o primera arquitectura de certificados SNF.

**READ — hex, límites de esta comparación.** Consulté el [README oficial de hex](https://github.com/leanprover/hex/blob/main/README.md): separa bibliotecas computacionales sin Mathlib de sus puentes teóricos. No pude recuperar por web los archivos de Smith del commit `84fc884...`; el vendor tampoco existe en este checkout. Los detalles de `smith`, `SmithQuotient` y tiempos comparativos aquí son **READ del informe C3**, no una auditoría independiente de hex. Leí también los puentes locales de `experiments/hexprobe` [COMPLETAR]. No repito como propiedad universal actual la restricción histórica «sólo funciona bajo lake build» de C3. **OPINION:** conservar la comparación como evidencia versionada, evaluar reutilizar/interoperar, y justificar el checker propio por su formato disperso y casos de uso, sin prometer superioridad no medida.

**OPINION — qué objetaría un revisor comunitario.** `import Mathlib` en el núcleo, tipos limitados a `Type`, nombres genéricos de auxiliares públicos, duplicación de representaciones/árboles, `Nonempty` donde algunos usuarios quieren una equivalencia usable, rutas dependientes del cwd, archivos externos invisibles al build, ausencia de licencia y prueba downstream. Son prioridades de mantenibilidad; ninguna por sí sola invalida los teoremas. Lo más serio seguiría siendo la fidelidad del enunciado y la completitud de enumeraciones, no el número de tácticas automáticas empleadas.

## 5. Honestidad documental

**READ — sobreafirmaciones concretas o frases que deben acotarse.**

- `TRUST.md:5` y `:44`: «bad data makes decide fail» / «A wrong datum makes the kernel check fail». Demasiado generales: un certificado coherente para otro problema pasa; un bloque no seleccionado puede estar incompleto; un cambio de signo de la diagonal con testigos coherentes también puede pasar. Reemplazar por: «se rechazan los testigos que no satisfacen las obligaciones del enunciado generado». La reserva de `:46–48` es buena, pero no corrige por sí sola la primera frase.
- `README.md:20–22`: agrupa «group computations» de S₃/S₄/C₂×S₃ con versiones para A₅/D₅/D₇/S₅/S₆. Conviene decir explícitamente *cokernels de matrices aportadas* para estas últimas. El párrafo de pendientes ayuda; el encabezamiento puede leerse como certificación de `BCModel` para todos esos grupos.
- `BC/Model.lean:80`: el comentario atribuye a `relationRows_inRange` una garantía que no encontré. Debe apuntar a comprobaciones concretas o anunciar la obligación general pendiente.
- `Lib/BCGeneric.lean:31–38`: identifica `BC_n(G)` con `BCModel n E` para n≥0, excediendo la especificación positiva y fallando la convención de grado cero.
- L1, resumen 6: «A corrupted file never yields a theorem» debe referirse al bloque seleccionado y las obligaciones aritméticas; no a toda corrupción de archivo ni a la identificación de su procedencia.
- `NOTES.md:220`, `:224`, y los encabezamientos de L1/L3L4: dicen que sus módulos no están importados por la raíz. `SNFCert.lean:43–51` muestra que ya lo están. Son registros históricos legítimos, pero requieren una nota de integración para no servir como descripción actual falsa.
- `docs/design/library.md:5` y `:66–75` describen como inexistentes partes que ahora existen (comando, varias libs, `bc_of_check`). Mantener el diseño fechado, pero añadir estado actual con vínculos y una lista única de pendientes.
- `TRUST.md:65–66` dice que Norton no está conectado a los datos; `Modular/AuditR8.lean:2–3` importa instancias y `:12–17` audita factores irreducibles concretos. C10 era anterior a R8; copiar su limitación al estado actual es una subafirmación obsoleta, no una sobreafirmación.
- R6 `:106`, `:161` usa PROVED para exhibición computada o argumento con un hecho externo no releído. R6 `:4` permite expresamente pruebas escritas, así que no es correcto llamarlo una mentira de compilación; sí es una mezcla peligrosa con «PROVED = Lean build green». Separar «prueba matemática escrita», «comprobado por Python» y «certificado por Lean». No volví a verificar sus representaciones modulares.

**READ — reservas que sí están bien.** TRUST §§2–4 nombra la brecha semántica, completitud, independencia del orden y puente pendiente; L1 §6 pide leer la matriz impresa; L3/L4 admite que una tabla no queda identificada con un grupo Mathlib nombrado; L2/L5 distingue cómputos Julia de comprobaciones Lean y explica 24×11 frente a 26×11. `NOTES.md:186` ya corrigió la sobreafirmación sobre Q/Ψ señalada por C10; no la reporto como todavía sin corregir allí. Mi objeción es a frases globales contradictorias y a estados desincronizados, no a una ausencia total de transparencia.

## 6. Diez arreglos concretos, por valor

**OPINION — tamaños en días de trabajo concentrado, con revisión; no promesas de calendario.**

1. **Anclar el problema en la interfaz.** Añadir variante de `#snf_cert` con matriz objetivo Lean y prueba de igualdad del A leído; para BC, fijar E/n antes de usar resultados del oráculo. Incluir prueba negativa con certificado válido de otra A. **2–4 días.**
2. **Delimitar n>0 y resolver la convención n=0.** Primero documentación/API de biblioteca; opcionalmente wrapper graduado con `BC₀=ℤ`, sin cambiar silenciosamente declaraciones protegidas. **½–1 día** para delimitar; **1–3 días** para wrapper y puentes.
3. **Hacer los certificados dependencias reales del build.** Una regla Lake/generación previa con contenido versionado y resolución de rutas determinista; prueba que cambia sólo el cert y exige recompilar. **1–3 días.**
4. **Consolidar formato y consumidor de punta a punta.** Elegir v1 único, aceptar/rechazar conscientemente legacy, soportar matrices 0×n/m×0/0×0 y probar fixture Julia→Lean real; explicitar política de bloques no seleccionados. **2–4 días.**
5. **Separar diagonalización de SNF canónica.** Opción estricta que pruebe cadena/normalización requerida y mensajes «factores cíclicos» en modo mínimo; controles diag(2,3), diag(0,2), diagonal negativa. **½–1 día.**
6. **Eliminar la pérdida silenciosa de símbolos de la superficie certificada.** Probar clausura de los símbolos bajo C/B2 y rango; mientras tanto, wrapper que exija comprobación de rango/Nodup para cada instancia y comentario correcto de `colOf`. **1–2 días** para wrapper; **1–3 semanas** para resultados generales, estimación incierta.
7. **Planificar explícitamente completitud y puente matemático.** Teoremas para subgrupos, caracteres y ordenación; después equivalencia con símbolos abstractos y respeto de relaciones. Presentarlo como fase separada, no como revisión humana sustituible por tests. **Varias semanas**, fuera del compromiso básico del curso.
8. **Resolver matriz Julia≠matriz Lean mediante una obligación verificable.** Para P2, productor que reproduzca la presentación Lean o certificado de igualdad de retículos/isomorfismo de presentaciones con generadores identificados. No comparar sólo invariantes finales. **3–7 días** para reutilizar infraestructura existente en un caso; generalización incierta.
9. **Cerrar empaquetado real y reducir coste accidental.** Mover módulos cruzados a Examples (sin cambiar teoremas), probar consumidor externo mínimo, imports precisos en Core y test independiente de libs; licencia elegida por el estudiante. **2–4 días**, más la decisión de licencia.
10. **Actualizar un único mapa de confianza y regresiones.** Incorporar casos adversariales de esta auditoría, pruebas de restauración del entorno, grado cero, rectangular y Θ₂; auditar axiomas de la API en cada CI aunque el build esté caliente; sincronizar README/TRUST/NOTES e informes históricos. **1–2 días.**

## Lo que no pude comprobar

[LIMITES FINALES]
