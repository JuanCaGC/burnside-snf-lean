# Auditoría Codex, ronda 2 (alcance: B1–B4, L6, A2, A5)

> **Procedencia:** salida de otra IA (Codex/GPT), copiada tal cual el 2026-11-05 sin verificar por mí. El sandbox de Codex no pudo escribir `report.md`; este texto es su mensaje final. Etiquetas MEASURED/READ/NOT DONE son suyas. Revisado sobre el commit `fb24192`.

**MEASURED — La auditoría es parcial por restricciones del entorno.** Revisé `fb241921d14ea0781caa8e806d79de7bc1a152d2`. El sandbox rechazó escribir incluso en `/tmp/gpt-snfcert-audit2`; **no existe `report.md`**. Ejecuté las pruebas mediante `lake env lean --stdin`, con timeout externo de 600 s. No modifiqué el repositorio, cambié de rama ni ejecuté `lake build`; el checkout sigue limpio.

**READ — Dictamen:** no encontré una ruptura de soundness. B1–B4 justifican sus resultados principales con el alcance declarado. Encontré fallos nuevos de timeout, propagación de errores del test downstream y garantías documentales. L6 también acepta targets que contaminan las dependencias con axiomas.

**Hallazgos, ordenados por gravedad**

1. **MEASURED — A2: el timeout no cubre la espera de stdout/stderr.**  
   [BCAuto.lean:139](</Users/juancagc/Final CAFM Lean/SNFCert/Lib/BCAuto.lean:139>). Con límite de **1 s**, ejecuté un productor cuyo padre termina inmediatamente después de iniciar `sleep 4`, heredando sus pipes. `runProducer` tardó **4080 ms** y terminó con «finished but did not write», sin timeout. Un productor que simplemente dormía sí fue interrumpido en **1077 ms**.

   **READ:** `waitUntil` limita la espera del padre; posteriormente `outTask.get` y `errTask.get` esperan EOF sin límite. No hace falta que el descendiente escape mediante `setsid`. Esto contradice la garantía general de límite de tiempo de A2 y `TRUST.md:69,94`.

2. **MEASURED — A4: el gate downstream puede ocultar un build fallido.**  
   [run.sh:15](</Users/juancagc/Final CAFM Lean/experiments/downstream/run.sh:15>) ejecuta el pipeline con `|| true` y recoge después `PIPESTATUS[0]`. Reproducción sin construir nada:

   ```bash
   set -o pipefail
   (exit 42) | cat | grep error | cut -c1-220 || true
   rc=${PIPESTATUS[0]}
   echo "$rc"   # 0
   ```

   **READ:** `downstream: OK` no garantiza que `lake build` haya pasado. Esto debilita la evidencia del gate citada en `A4_downstream.md:54,60`; no demuestra que las ejecuciones históricas del informe fallaran.

3. **MEASURED — L6 no garantiza ausencia de axiomas aportados por el target.**  
   [Cmd.lean:253](</Users/juancagc/Final CAFM Lean/SNFCert/Cert/Cmd.lean:253>) comprueba metavariables y obligaciones, pero no aplica una lista permitida de axiomas.

   Con `Rm` igual a la matriz del certificado:

   ```lean
   axiom injected : True
   #snf_cert "SNFCert/Cert/testdata/target_rect.txt"
     target ((fun (_ : True) => Rm) injected) as axTarget
   ```

   `#print axioms axTarget` incluye `injected`. Sustituirlo por `(by sorry)` produce un teorema aceptado con `sorryAx`. También se acepta un target completamente `sorry` de tipo `Matrix (Fin 0) (Fin 2) ℤ` con el certificado correspondiente. Un target completamente `sorry` de dimensión 2×3 fue rechazado y no dejó el nombre solicitado.

   **READ:** los casos aceptados no prueban una proposición falsa: el argumento descartado no cambia la matriz y la matriz sin filas tiene entradas vacías. Sí refutan una garantía incondicional de «sólo axiomas estándar» para cualquier target.

4. **READ — A2 valida un texto, pero publica un archivo mutable.**  
   `BCAuto.lean:148,263,272,281`: se lee `certText`, se valida y después se renombra el archivo del productor. No se comprueba que sus bytes sigan siendo los validados.

   Un descendiente podría modificarlo entre lectura y publicación. Esto limita la afirmación «sólo se publican certificados verificados». Cada uso posterior vuelve a comprobarlo, preservando la barrera lógica. Además, dos renombrados no constituyen una transacción: si el segundo falla, el primero ya pudo modificar la caché.

   **NOT DONE:** reproducción de estas carreras; exige escritura. No lo presento como aislamiento frente a un productor con los mismos permisos del usuario.

5. **READ — Los mensajes fijados en los tests A2 no coinciden con el código actual.**  
   `TestBCAutoCache.lean:58,68,79` espera «certificate returned by the python producer…». `BCAuto.lean:276` genera «certificate came from …», incluyendo procedencia, tiempo y ruta. La afirmación de que esos mensajes pasan requiere revisión.

   **NOT DONE:** ejecución integral de ese archivo; escribe y borra directorios del repositorio.

6. **MEASURED — B4 sobreafirma independencia literal de las listas respecto del orden de enumeración.**  
   `B4_subgroups.md:60` dice que el conjunto de listas ordenadas es independiente de `E.els`. Para C₃ obtuve:

   ```text
   enumeración original: [[0], [0, 1, 2]]
   enumeración inversa:  [[0, 1, 2], [2]]
   ```

   **READ:** lo independiente es el conjunto de subgrupos representados, después de transportar índices. El teorema `mem_subgroups_iff` es correcto; esa frase del informe necesita precisión.

**READ — Revisión matemática de B1–B4 y L6**

- **B1 — correcto y no circular en su resultado principal.** `gen_iff_closure_eq_top` exige finitud y conmutatividad de H, condiciones apropiadas. Su enunciado no presupone generación. El auxiliar `Sym.gen_of_generates` resulta redundante porque recibe un `Sym` que ya contiene `gen`, pero eso no invalida el teorema general.
- **B2 — puente auténtico para S₃, n=2.** `bridge_S3` no tiene una hipótesis que presuponga el isomorfismo: conecta el cociente R7 con `BCModel 2 s3E`. `map_relBC_eq` compara ambos submódulos de relaciones. La conclusión principal del informe está justificada. La descripción de la imagen de cada generador pertenece a la construcción; el tipo `Nonempty (…)` no expone esa caracterización.
- **B3 — completitud real, con D correctamente restringido.** `IsListOf` relaciona exactamente pertenencia, índices válidos y ausencia de duplicados; no supone completitud de caracteres. `toCircle_surjective` usa **D = exponente de G**, no un D positivo arbitrario. `chars_bridge` justifica soundness, inyectividad y sobreyectividad como conjunto de caracteres; no prueba `Nodup` de la lista general ni compatibilidad con todas las operaciones de B6.
- **B4 — completitud general, sin hipótesis escondida.** `subgroups_complete` recibe cualquier `Subgroup G`. Junto con unicidad, sortedness y nodup, justifica el conteo anunciado. No cierra por sí mismo el puente general de símbolos y relaciones.
- **L6 — enunciados correctos.** La igualdad con el target y las obligaciones de forma impiden sustituir la matriz mediante padding/truncación del certificado. `strictify` añade una cadena de divisibilidad; no demuestra unicidad de Smith, limitación reconocida en el informe.

**READ — Correspondencia con el artículo:** extender por 1 un homomorfismo `H → Circle` es una codificación fiel de caracteres de H, no un homomorfismo global de G. Para grupos finitos, sus valores son raíces de unidad. El artículo exige caracteres no triviales y longitud positiva para los símbolos; B3 enumera también el carácter trivial, correctamente, antes del filtrado de símbolos. [Artículo, §4](https://arxiv.org/pdf/2112.12801).

**MEASURED — Axiomas y casos frontera.** Consulté con `#check` y `#print axioms` doce declaraciones centrales de B1–B4/L6; todas mostraron únicamente `propext`, `Classical.choice`, `Quot.sound`. Elaboré además un archivo por stdin que:

- Comprueba para el grupo trivial: exponente 1, subgrupos `[[0]]`, caracteres `[[0]]`, ausencia de símbolos en grados 0 y 2.
- Aplica `subgroups_complete` al subgrupo trivial.
- Compone B4 con B3 para obtener representación de **todo** homomorfismo de cualquier subgrupo.
- Demuestra que `Sym G 0` es imposible.

**READ:** el desacuerdo de grado cero con la convención del artículo sigue abierto y ya estaba en la primera auditoría. B1–B4 no lo corrigen.

**MEASURED — Ataques L6**

La batería independiente tuvo **24 comandos**: cinco negativos y un control, combinados con precheck activado/desactivado y backend denso/disperso.

- **20 rechazos:** certificado coherente de otra matriz, entrada cambiada, dimensiones incompatibles, lista irregular y `strict` con diag(2,3).
- **4 aceptaciones:** target correcto dado mediante `SparseMat.toMat`; axiomas estándar.
- Tras cada negativo, `#check` devolvió `Unknown identifier` para el nombre solicitado.
- El parser rechazó también una cabecera que mentía sobre el número de columnas.
- Los contenidos íntegros de `TestTarget.lean` y `TestEdge.lean`, ejecutados por stdin, pasaron: **5,24 s** y **3,91 s**.

**NOT DONE:** inventario exhaustivo de posibles declaraciones auxiliares creadas por tácticas arbitrarias dentro del target; comprobé los nombres solicitados.

**MEASURED / READ — Caché A2**

- **MEASURED:** la caché maliciosa conservada de la primera auditoría sigue siendo rechazada por hA con ambos prechequeos desactivados. No quedan `Attack`, `Attack.table` ni `Attack.isGroup`.
- **MEASURED:** dos ejecuciones simultáneas en modo `check` sobre la caché válida C₃ pasaron en aproximadamente 4,85 s cada una. Los hashes de los archivos permanecieron idénticos.
- **MEASURED:** el parser rechaza etiquetas `../escape` y `with space`; acepta `Safe_1`.
- **READ:** los temporales huérfanos no se consultan como entradas; tampoco existe limpieza automática.
- **NOT DONE:** productor malicioso nuevo con publicación, preservación de una entrada previa durante un MISS fallido, creación de temporales huérfanos y concurrencia entre dos escritores. La concurrencia medida fue exclusivamente de lectores.

**READ — Celdas de TRUST §3d que corregiría**

- **Fila `target`, columna (c), línea 91:** falso que `precheck false` desactive la evaluación del target. `elabTarget` sigue ejecutando `kRows`; el flag evita comparación previa y ciertos avisos. También afecta a `L6_target_matrix.md:63`.
- **Fila `#bc_auto`, columna (b), línea 94:** la comparación byte a byte de `.in` es código IO, **no una comprobación del kernel**.
- **Misma fila, columna (b):** publicación tras validación es correcta como orden de llamadas, pero demasiado fuerte si significa identidad garantizada de los bytes publicados.
- **Misma fila, columna (c):** el límite de tiempo necesita la excepción medida de los pipes.
- **Fila API genérica, columna (c), línea 95:** «statement is for n≥1 only» es falso literalmente: el teorema admite cualquier n; lo restringido es su interpretación según la especificación.
- **Fila instancias, columna (c), línea 96:** la deuda general de completitud está desactualizada tras B3/B4. Persisten ensamblaje general, transporte de operaciones y otros límites.
- **Filas con `target`:** falta explicitar que sus términos pueden aportar axiomas adicionales.

**READ:** las restantes celdas describen razonablemente los tipos y obligaciones, interpretando las fórmulas como esquemáticas. La fila `strict` reconoce correctamente que aquí no se prueba unicidad.

**NOT DONE — Límites finales.** No reconstruí las pruebas completas B1–B4 ni validé independientemente todos sus `.olean`; inspeccioné fuentes, tipos y dependencias importadas. No ejecuté el downstream completo ni los experimentos de escritura bloqueados. Los errores iniciales en mis pruebas de frontera se corrigieron; la versión final pasó íntegra.

**NOT DONE — Qué corregiría primero**

1. Extender el deadline de A2 a pipes y descendientes.
2. Capturar correctamente el resultado del pipeline downstream.
3. Definir y aplicar la política de axiomas permitidos en targets.
4. Publicar bytes controlados por el verificador y precisar las garantías de atomicidad.
5. Reparar los mensajes fijados de A2 y las celdas documentales señaladas.
6. Repetir los ataques de escritura pendientes y guardar el informe cuando `/tmp/gpt-snfcert-audit2` sea escribible.

Codex session ID: 01a1ad69-dbad-74c2-9479-4d264a6e4f74
Resume in Codex: codex resume 01a1ad69-dbad-74c2-9479-4d264a6e4f74
