# 04 — Comandos Lean y superficie de confianza (revisor A)

Árbol revisado: rama `master`, commit `96bc293`. Solo revisión: no se modificó ningún archivo salvo este informe.

## 1. Resumen

* No encontré ningún camino por el que `#snf_cert`, `#bc_cert` o `#bc_auto` añadan, con las opciones por defecto de Lean,
  un teorema que el kernel no haya comprobado o cuyo enunciado difiera del que se imprime. El enunciado es siempre el
  tipo (`inferType`) de un lema fijo aplicado a términos cuyas hipótesis se prueban con `decide` en el kernel. **Ningún
  hallazgo `critical`.**
* Un hallazgo `high` (A1, reproducido): el gate de axiomas (`scripts/axioms_gate.py`) no audita las líneas de
  `#print axioms` que Lean parte en varias líneas (mensajes de más de 120 columnas) ni los nombres que terminan en `'`.
  Una lista con axiomas de más es más larga, así que el caso malo es justo el que se parte. Hoy hay una declaración no
  auditada en el log real (resulta tener los tres axiomas estándar; lo comprobé a mano).
* Cuatro hallazgos `medium`: el gate de tokens prohibidos tiene huecos (`decide +native`, `admit`, `debug.skipKernelTC`,
  `@[attr] axiom`), que junto con A1 dejan pasar una prueba nativa por todo el CI (A2); con
  `set_option debug.skipKernelTC true` y `snfCert.precheck false` el comando acepta un certificado corrupto con
  `#print axioms` limpio, y `TRUST.md` no lo menciona (A3, reproducido); importar los comandos convierte `as` en
  palabra clave (A4, reproducido); `TRUST.md` tiene frases contradichas por el código actual (A5).
* Ejecuté 2 experimentos Lean (apéndice): confirman A1, A3, A4 y A8.
* Las pruebas negativas son reales (mensajes fijados con `#guard_msgs`, kernel ejercitado con `snfCert.precheck false`).
* Los cinco `demo/Demo*.lean` (lo que se enseña en la presentación) no los compila ningún gate (A6).
* El lector de enteros acepta `1_000` (separador `_`), no documentado en `docs/spec/formats.md` (A8, `low`).

## 2. Qué revisé y cómo

Lectura completa o casi completa de: `SNFCert/Cert/{Parse,Lemmas,Target,Cmd,GroupFile}.lean`,
`SNFCert/Lib/{GroupTab,BCGeneric,BCCert,BCAuto}.lean`, `SNFCert/Cert/Test{Negative,Edge}.lean` (enteros),
`TestTarget.lean`, `Lib/TestBCCmd.lean`, `Lib/TestBCAutoCache.lean` (parcial, por `grep` y secciones),
`SNFCert/NegativeTests.lean`, `NegativeTestsC10.lean`, `tests/lean/A6TargetAxiom.lean`, `tests/golden/`,
`scripts/{ci.sh,axioms_gate.py,check_data_deps.py,check_layers.py,export_snf.py,export_snf_sparse.py}`,
`lakefile.toml`, `SNFCert.lean`, `ci/AxiomsExtra.lean`, `demo/run_all.sh`, `TRUST.md` (líneas 1–130) y la tabla de
arreglos de `docs/reports/A6_audit2_fixes.md`.

Métodos:

* **Python** (permitido): cierre de imports desde `SNFCert.lean` sobre los 263 `.lean` del árbol; ejecución de
  `scripts/axioms_gate.py` con entradas sintéticas (archivos en el directorio scratch `A/`); análisis de longitudes de
  nombre contra el ancho de 120 columnas.
* **Log real del último CI** (`$TMPDIR/snfcert_ci_37719/{axioms.txt,build.log}`): comparación de nombres presentes
  frente a nombres auditados.
* **Fuente del toolchain** (`~/.elan/toolchains/leanprover--lean4---v4.35.0/src/lean`): `Lean/AddDecl.lean`,
  `Lean/Environment.lean`, `Init/Data/String/{Slice,Search}.lean`.
* No ejecuté Lean durante la lectura (regla del encargo). Al final el coordinador autorizó tres experimentos de un
  archivo; ejecuté dos (apéndice). E1–E5 de la sección 6 ya están ejecutados y sus resultados **sustituyen** a las
  frases condicionales ("si la lectura es correcta", "suspected") de las subsecciones A3 y A4; queda pendiente E6.

## 3. Hallazgos

| ID | severidad | dónde | qué (una línea) | confianza |
|---|---|---|---|---|
| A1 | high | `scripts/axioms_gate.py:13-14,27-39`; `scripts/ci.sh:36` | el gate de axiomas ignora en silencio mensajes `#print axioms` partidos en varias líneas y nombres terminados en `'` | reproduced |
| A2 | medium | `scripts/ci.sh:21-30` | el gate de tokens no ve `decide +native`, `admit`, `stop`, `debug.skipKernelTC`, `@[attr] axiom`; no revisa `tests/` | read (regex probada a mano) |
| A3 | medium | `SNFCert/Cert/Cmd.lean:156-174`; `SNFCert/Lib/BCCert.lean:121-137`; `TRUST.md` §1 | con `set_option debug.skipKernelTC true` (+ `snfCert.precheck false`) el comando acepta un certificado corrupto y `#print axioms` sale limpio | reproduced (X1) |
| A4 | medium | `SNFCert/Cert/Cmd.lean:362`; `SNFCert/Lib/BCCert.lean:284`; `SNFCert/Lib/BCAuto.lean:244` | `" as "` sin `&` reserva `as` como palabra clave: `(as : List Nat)` deja de compilar al importar los comandos | reproduced (X1, control X2) |
| A5 | medium | `TRUST.md` §1, §3d, §5 | frases contradichas u obsoletas respecto al código (Lake e inputs, gate de axiomas, recuentos, punteros de línea) | read |
| A6 | low/medium | `demo/Demo*.lean`, `SNFCert/BC/{AuditC8Main,Dump,StageGen,StageGenF}.lean`, etc. | 24 archivos `.lean` que ningún gate compila, entre ellos los cinco demos | reproduced (cierre de imports) |
| A7 | low | `SNFCert/Cert/Lemmas.lean:49` | `dense_group` (modo denso sin `target`) no tiene hipótesis `WF m n A` | read |
| A8 | low | `SNFCert/Cert/Parse.lean:91`; `SNFCert/Cert/GroupFile.lean:40,60,87,116` | `String.toInt?`/`toNat?` aceptan `_` como separador (`0_0` = 0, `1_000` = 1000); no documentado ni probado | reproduced (X1) para certificados; read para `.group` |
| A9 | low | varios | casos no probados: HIT de caché con `.in` igual y `.cert` inválido; comando dentro de `section` con `variable`; `strict` con ceros | read |
| A10 | low | varios | referencias colgantes, exportadores Python más permisivos que el lector Lean, título inyectado en docstring | read |

### A1 — el gate de axiomas no audita mensajes partidos ni nombres con `'` (high, reproduced)

* **Dónde.** `scripts/axioms_gate.py:13-14` (`DEPENDS = re.compile(r"'([^']+)' depends on axioms: \[(.*)\]")`),
  bucle línea a línea en 27–39; `scripts/ci.sh:36` (`grep -E "axioms" "$LOG/build.log" >> axioms.txt`).
* **Qué y por qué.** Lean formatea los mensajes a 120 columnas. Un mensaje `'<nombre>' depends on axioms: [...]` de más
  de 120 caracteres sale en varias líneas; la primera no contiene `]`, la expresión regular no casa y el script **no
  cuenta ni rechaza** la declaración. Para las líneas que vienen del log de `lake build`, `ci.sh:36` además tira las
  líneas de continuación (no contienen la palabra `axioms`), de modo que el script ni siquiera podría verlas. Con los
  tres axiomas estándar se parte todo nombre de más de 59 caracteres; con `sorryAx` añadido, todo nombre de más de ~50;
  con el axioma que añade `decide +native` en Lean 4.35 (`<teorema>._native.decide.ax_1_1`, nombre largo) se parte
  prácticamente siempre que el teorema use además los axiomas estándar (ver evidencia 5). El gate falla, por tanto,
  precisamente en el caso que debe detectar. `--min 50` no protege: los nombres sanos bastan para superar el mínimo.
  Segundo defecto, mismo origen: `[^']+` no admite `'` dentro del nombre. Un nombre que **termina** en `'` (p. ej.
  `SNFCert.Roadmap.lemma_2_1'`, `Mobius.lean:255`) no se audita; un nombre con `'` en medio se registra con otro nombre
  (`S3A'_rejected` aparece como `_rejected`), aunque en ese caso la lista sí se comprueba.
* **Evidencia.**
  1. Log real: `build.log:18619-18621`
     `'SNFCert.Roadmap.Pontryagin.commonKernel_trivial_iff_closure_eq_top' depends on axioms: [propext,` /
     ` Classical.choice,` / ` Quot.sound]`. En `axioms.txt` (línea 192) solo está la primera línea. El gate informa
     "236 declarations audited" y en el log hay 237 nombres distintos. (La declaración es sana: tres axiomas estándar.)
  2. Sintético: una entrada con `'SNFCert.Foo.some_theorem_with_a_long_name' depends on axioms: [propext,` +
     continuación con `Lean.ofReduceBool, Lean.trustCompiler` da `exit 0`, "1 declarations audited" (con `--min 1`).
  3. Sintético: `'SNFCert.foo'' depends on axioms: [sorryAx]` da `exit 0`.
  4. En el árbol hay 277 líneas `#print axioms` (sin `Spike/`), frente a 236 auditadas; la diferencia incluye
     archivos no compilados (demos) y duplicados, pero el script no reconcilia ambos números.
  5. **Con salida real de Lean 4.35** (experimento X2 del apéndice): en este toolchain `decide +native` no añade
     `Lean.ofReduceBool` sino un axioma por teorema, `<nombre>._native.decide.ax_1_1`. Un teorema que usa los tres
     axiomas estándar **y** un hecho nativo imprime
     `'SNFCert.Fake.S3_group_like' depends on axioms: [propext,` / ` Classical.choice,` / ` Quot.sound,` /
     ` SNFCert.Fake.nat_fact._native.decide.ax_1_1]`. Pasada por `scripts/axioms_gate.py --min 1` junto con un teorema
     sano: "1 declarations audited", **`exit 0`**. (Un teorema que *solo* usa el axioma nativo imprime una lista de un
     elemento en una línea y sí se detecta; lo mismo `sorryAx` con nombre corto. Corrige mi estimación previa basada en
     `Lean.ofReduceBool, Lean.trustCompiler`: el caso que se escapa es "tres estándar + cualquier axioma de nombre
     largo", que es el caso típico de un teorema de grupo.)
  6. **Detector de `sorry` muerto.** `axioms_gate.py:28` busca `declaration uses 'sorry'` o `uses sorry`; Lean 4.35
     escribe ``declaration uses `sorry` `` (con acentos graves; salida real en X2). Ninguna de las dos cadenas casa:
     la línea de aviso pasó por el gate con `exit 0`.
* **Refutación intentada.** Busqué otra barrera: el gate de tokens prohíbe `native_decide` y `sorry` como texto, lo que
  cubre los dos casos más comunes; pero no cubre `decide +native`, `admit` ni `sorryAx` (A2). No encontré hoy ninguna
  declaración con axiomas no estándar fuera de los fixtures de rechazo. El hallazgo es un hueco del gate, no un
  teorema falso.
* **Frase de `TRUST.md` contradicha.** §5: "The axioms gate fails if any audited theorem depends on something other
  than `propext, Classical.choice, Quot.sound`."
* **Cómo comprobar / arreglar.** Comprobar: `printf` del caso 2 por la tubería del script. Arreglar: unir las líneas de
  continuación antes de casar (o usar `re.DOTALL` sobre el texto completo), no filtrar el log con `grep "axioms"`,
  fallar si alguna línea contiene `depends on axioms` y no se pudo interpretar, y aceptar `'` en los nombres
  (`'(.+)' depends on axioms`). Mejor: auditoría en Lean (sección 5, opción 1).

### A2 — huecos del gate de tokens prohibidos (medium, read)

* **Dónde.** `scripts/ci.sh:21-30`.
* **Qué y por qué.** La expresión busca `sorry`, `native_decide` y `axiom`/`unsafe` solo al principio de línea
  (opcionalmente tras `private`/`protected`). No detecta: `decide +native` (mismo efecto que `native_decide`),
  `admit`, `stop`, `sorryAx` escrito a mano, `set_option debug.skipKernelTC true`, `axiom`/`unsafe` tras un atributo o
  modificador en la misma línea (`@[simp] axiom …`, `noncomputable unsafe def …`), ni nada que siga a un docstring en
  la misma línea (el tercer `grep -v` descarta toda línea que empiece por `/-`). No recorre `tests/` ni
  `experiments/`. `admit` y `sorryAx` los cazaría el gate de axiomas **si** el nombre está en una lista
  `#print axioms` y no cae en A1; `decide +native` en un teorema de nombre de más de ~21 caracteres pasa los dos gates.
* **Evidencia.** Lectura de la expresión; el árbol está limpio hoy (`grep` de `skipKernelTC|\+native|\badmit\b` en
  `SNFCert ci tests demo experiments` solo encuentra los fixtures `sorryAx` de `Cert/TestTarget.lean:234-255`).
* **Cómo comprobar / arreglar.** Añadir un archivo scratch con `theorem x : 2 + 2 = 4 := by decide +native` y pasar la
  expresión. Arreglar: añadir `\+native`, `\badmit\b`, `sorryAx` (con lista de excepciones para el fixture),
  `skipKernelTC`, y buscar `axiom`/`unsafe` como palabra tras cualquier prefijo de modificadores/atributos.

### A3 — `debug.skipKernelTC` desactiva el kernel y los comandos no lo impiden (medium, read)

* **Dónde.** Lean: `Lean/AddDecl.lean:22-28` (`if debug.skipKernelTC.get opts then addDeclWithoutChecking env decl`).
  Proyecto: `SNFCert/Cert/Cmd.lean:156-174`, `SNFCert/Lib/BCCert.lean:121-137,201-241` (todas las declaraciones pasan
  por `addDecl`). `TRUST.md` §1.
* **Qué y por qué.** Es una opción estándar de Lean, no un defecto propio del proyecto. Pero aquí importa más que en
  una prueba normal: la única comprobación del certificado es el kernel (con `snfCert.precheck false` no hay otra), el
  término de prueba es `Eq.refl true` y no pasa por el elaborador. Si la lectura es correcta, con
  `set_option debug.skipKernelTC true in set_option snfCert.precheck false in #snf_cert "<certificado corrupto>" as X`
  el teorema se añade, el mensaje informativo dice que lo probó el kernel y `#print axioms X` muestra solo axiomas
  estándar. Con `precheck` activo (por defecto) el precheck del elaborador sigue rechazando certificados corruptos, de
  modo que hacen falta dos opciones no estándar. Ni `TRUST.md` ni el gate de tokens mencionan la opción.
* **Evidencia.** Fuente de Lean citada; `grep -rn skipKernelTC` en el repositorio: cero resultados.
* **Frase de `TRUST.md` afectada.** La versión corta de §1 ("if `lake build` is green and `#print axioms` lists
  only…") omite la condición "y ningún archivo activa `debug.skipKernelTC`".
* **Cómo comprobar / arreglar.** Experimento E1. Arreglo barato: al principio de cada comando,
  `if debug.skipKernelTC.get (← getOptions) then throwError …`; añadir `skipKernelTC` al gate de tokens; una línea en
  `TRUST.md` §1.

### A5 — frases de `TRUST.md` contradichas u obsoletas (medium, read)

* **Dónde / evidencia.**
  1. §3d (iii): "Lake does not know that the certificate/group/cache files are inputs, so editing one does not trigger
     a rebuild of modules that use it". Contradicho por `lakefile.toml:93-177` (`input_file`/`input_dir` + `needs`) y
     por los gates "data-file deps (static)" y "lake data-file rebuild test" de `scripts/ci.sh`. Lo mismo en las celdas
     de la tabla §3d ("Lake does not track `F` as a build input", "…the `.group`/`.cert` files", "…cache files").
     Sigue siendo cierto solo para un proyecto de terceros que no declare los inputs.
  2. §5: "The axioms gate fails if any audited theorem depends on something other than…": falso en el caso de A1.
  3. §5 "The four `[propext]`-only declarations (…)" y §1 "77 `#print axioms` lines: 73 standard, 4 `[propext]`":
     el último CI audita 236 declaraciones, 12 con menos de tres axiomas (entre ellas
     `SNFCert.Lib.FinGroupTable.instGroup [Classical.choice, propext]`, `SNFCert.BC.closureB_eq [Quot.sound, propext]`,
     `SNFCert.NegativeTestsC10.S3_dense_A_falsifiable [propext]`).
  4. §5: "`bash scripts/ci.sh  # build, forbidden-token grep, axioms gate, Python suites, layer check`": hoy son 11 gates.
  5. Punteros de línea de §3d: `Cert/Cmd.lean:343` (la sintaxis está en 361–362), `Lib/BCAuto.lean:206,263`
     (sintaxis en 244, elaborador en 246).
  6. Fila `#bc_auto` de §3d: dice "same checks" que `#bc_cert`, cuya fila dice que `n = 0` "the command does not
     forbid it"; `#bc_auto` sí rechaza `k == 0` y lista vacía (detalle).
  7. Notación: `TRUST.md` usa `k` para el `n` del comando mientras que los lemas `bc_table_*` usan `k` para el número
     de símbolos.
* **Qué está bien en `TRUST.md`.** La descripción de `freeRank` (ceros de la diagonal más columnas de relleno),
  `torsionInvariants` (`natAbs`, se descartan 0 y ±1), que el título no es premisa, que `Uinv`/`Vinv` ausentes se
  calculan y se vuelven a verificar, que sin `strict` la lista no es canónica, y que la tabla del grupo no se
  identifica con el grupo pretendido, coinciden con el código.
* **Cómo arreglar.** Reescribir las siete frases; un script de 20 líneas que verifique que cada puntero
  `archivo:línea (nombre)` de `TRUST.md` apunta a una línea que contiene ese nombre evitaría la deriva.

### A4 — `" as "` reserva `as` como palabra clave (medium/low, suspected)

* **Dónde.** `SNFCert/Cert/Cmd.lean:361-362`, `SNFCert/Lib/BCCert.lean:284`, `SNFCert/Lib/BCAuto.lean:244`.
* **Qué y por qué.** En las tres sintaxis `" as "` es un átomo sin `&`. En Lean 4 un átomo así entra en la tabla de
  tokens de todo archivo que importe el módulo, y deja de poder usarse como identificador: `(as : List ℕ)` es un
  nombre habitual en Lean/Mathlib. `target` y `strict` sí llevan `&`. No encontré un token `" as "` previo en `Init`,
  `Lean/Parser`, `Mathlib/Tactic`, `batteries` ni `aesop`, así que el efecto, si existe, lo introduce este proyecto.
* **Cómo comprobar / arreglar.** Experimento E2. Arreglo: `&" as "` en los tres sitios (un carácter cada uno).

### A6 — archivos `.lean` que ningún gate compila (low/medium, reproduced)

Cierre de imports desde `SNFCert.lean`: 191 de 263 archivos. Bajo `SNFCert/`, `tests/`, `demo/`, `ci/`, descontando
los que tienen gate propio (`SNFCert/Lib/TestBCAutoCache.lean`, `tests/lean/A6TargetAxiom.lean`,
`ci/AxiomsExtra.lean`), **no los compila ningún gate**:

* `demo/Demo1_snf_cert.lean`, `demo/Demo2_target.lean`, `demo/Demo3_bc_cert.lean`, `demo/Demo4_bridge.lean`,
  `demo/Demo5_A5.lean` (`demo/run_all.sh` existe, pero ni `scripts/ci.sh` ni `ci/github-actions-ci.yml` lo llaman);
* `SNFCert/BC/AuditC8Main.lean`, `SNFCert/BC/Dump.lean`, `SNFCert/BC/StageGen.lean`, `SNFCert/BC/StageGenF.lean`;
* `SNFCert/Modular/Data/P2R3N3L2.lean`; `SNFCert/Toy.lean`;
* `SNFCert/Spike/Checks.lean`, `SNFCert/Spike/Lists.lean` y los 12 de `SNFCert/Spike/Experiments/`
  (`TestDetS3`, `TestListsS3`, `TestListsS3dec`, `TestListsS3rfl`, `TestListsS4`, `TestListsS4dec`,
  `TestListsS4decDeep`, `TestListsS4native`, `TestListsS4rfl`, `TestListsS4rflDeep`, `TestMatS3`, `TestMatS4`).

Fuera de esos directorios, `experiments/{L2,R1,R4,R8,hexprobe}` tampoco se compilan (solo `experiments/downstream`).
El riesgo real es que un demo deje de compilar el día de la presentación; los `StageGen*` son generadores cuya salida
sí se compila. Arreglo: añadir `bash demo/run_all.sh` como gate 12 (coste: el tiempo de los cinco demos) y mover o
borrar el resto.

## 4. Lo que está bien (comprobado)

**Comandos (pregunta 1).**

* `#snf_cert F as X` (disperso, por defecto): añade `X : Nonempty (Coker A.toMat ≃+ (Fin f → ℤ) × ((i : Fin T.length) → ZMod T[i]))`
  vía `sparse_group`; con `dense`, lo mismo sobre `toMat m n A` vía `dense_group`; con `target M`, la conclusión habla
  de `M` (el término del usuario) y la igualdad `M = …` es una hipótesis probada en el kernel (`hM`); con `strict`,
  se añade `SmithDiag` y `List.IsChain (· ∣ ·) T`. En todos los casos el tipo del teorema es `inferType` de la
  aplicación del lema, no un enunciado construido aparte: no hay forma de que el enunciado impreso y el comprobado
  difieran.
* Todas las entradas no fiables (`A`, `U`, `V`, `D`, `Uinv`, `Vinv`, `f`, `T`, inversas calculadas por el elaborador)
  entran como literales y el kernel recomprueba `WF` (disperso), los productos, las inversas, `hf` y `hT`. Entradas
  dispersas duplicadas, desordenadas o fuera de rango no pasan `WF`.
* `D` no diagonal: error del elaborador en disperso; `IsDiagRect` en el kernel en denso.
* `#bc_cert` / `#bc_auto`: el enunciado solo contiene la constante de la tabla (definida por el comando a partir del
  archivo), `n`, `f` y `L`; `IsGroupTab`, `hm` (número de símbolos), `hk` y `hA` (la matriz es la de `BCModel`) los
  recalcula el kernel. Un certificado para otro grupo u otro `n` se rechaza (probado, también con `precheck false`).
* Caché de `#bc_auto`: HIT solo con `.in` idéntico byte a byte; el `.cert` en caché se verifica igual que uno nuevo;
  se publica solo tras aceptar el kernel y se publican los bytes verificados (`.pub` + renombrados). La etiqueta del
  grupo está restringida a `[A-Za-z][A-Za-z0-9_]*`, así que el nombre del archivo de caché no puede salir del directorio.
* Nombres: `declName = namespace actual ++ ident`; se rechaza si ya existe (`Cmd.lean:378-379`, `BCCert.lean:163-167`);
  los nombres auxiliares (`X.table`, `X.isGroup`, `_snfcert_diag`) también se comprueban. Un comando que falla restaura
  el entorno (`setEnv`); las pruebas verifican que no queda rastro.
* No hay `addDeclWithoutChecking`, `evalExpr`, `unsafe` ni `implemented_by` en el código de los comandos.
  `Elab.async := false` en todos los `addDecl`, así que el error del kernel se ve en el propio comando.
* Objetivos (`target`) con axiomas (`sorryAx`, axioma de usuario, directos o vía `def`) se rechazan
  (`checkTargetAxioms`, `Cmd.lean:261-263`); `Term.withoutErrToSorry` y rechazo de metavariables en `elabTarget`.

**Definiciones (pregunta 2).** `Coker`, `rowSpan`, `toMat`, `SparseMat.toMat`, `diagEntry`, `freeRank`,
`torsionInvariants` significan lo que dice `TRUST.md` (salvo las frases de A5). La cadena `GroupTab` → `BCGeneric`
está probada sin `sorry`.

**Pruebas negativas (pregunta 3).** Son reales: `Cert/TestNegative.lean` fija 23 rechazos del lector/precheck y, con
`snfCert.precheck false`, los rechazos del kernel en ambos diseños, y termina comprobando que los nombres fallidos no
existen. `TestTarget.lean` §2–§5, `Lib/TestBCCmd.lean` (grupo equivocado, `n` equivocado, tabla no asociativa por
`isGroup` en el kernel), `Lib/TestBCAutoCache.lean` (productores hostiles, tiempo límite, manipulación entre
verificación y publicación) y `NegativeTests*.lean` (`mutX.check = false := by decide +kernel`) prueban lo que dicen.
`TestEdge.lean` cubre 0×n, n×0, 0×0, CRLF, tabuladores, `-0`, 101 dígitos, y rechaza `+2`, U+2212, NBSP.

**Arreglos de auditorías anteriores.** Los seis puntos de la tabla de `A6_audit2_fixes.md` están en el código
(tiempo límite sobre tuberías, `checkTargetAxioms`, publicación de bytes validados, mensajes fijados, prueba negativa
del gate downstream).

**CI (pregunta 4).** `PIPESTATUS` se usa bien; todos los módulos de prueba salvo `TestBCAutoCache` están importados
por la raíz y los compila `lake build`; `check_layers.py` y `check_data_deps.py` hacen lo que dicen (el segundo solo
ve comandos al principio de línea: un `set_option … in #snf_cert` en una sola línea se le escaparía; no hay ninguno).

## 5. Opciones de mejora / optimización

| # | opción | ganancia esperada | coste |
|---|---|---|---|
| 1 | Auditoría de axiomas **en Lean**: un `run_cmd` en `SNFCert/Axioms.lean` que recorra todas las constantes `SNFCert.*` (teoremas) con `collectAxioms` y falle si alguna usa algo fuera de los tres axiomas (lista de excepciones explícita para fixtures) | cierra A1 y casi todo A2; cubre todos los teoremas, no solo los listados; elimina el análisis de texto | ~40 líneas de meta-código; unos segundos-minutos de CI (no medido) |
| 2 | Si se mantiene el script: unir continuaciones, admitir `'`, fallar ante líneas no interpretables, comparar con el número de `#print axioms` | cierra A1 | ~15 líneas de Python |
| 3 | Los comandos rechazan `debug.skipKernelTC` y, tras `addDecl`, ejecutan `collectAxioms` sobre el teorema generado y fallan si hay axiomas no estándar | cierra A3; el usuario no depende de acordarse de `#print axioms` | ~10 líneas por comando |
| 4 | `&" as "` en las tres sintaxis | cierra A4 | 3 caracteres + un test |
| 5 | Variante `dense_group` con hipótesis `WF m n A` (o reutilizar `dense_group_list`) | el modo denso sin `target` deja de depender del lector para la forma de `A` (A7) | un lema + una comprobación de kernel barata |
| 6 | `demo/run_all.sh` como gate de CI; borrar o mover a `experiments/` los módulos huérfanos | cierra A6 | tiempo de los demos en cada CI |
| 7 | Ampliar el gate de tokens (`\+native`, `admit`, `sorryAx`, `skipKernelTC`, atributos antes de `axiom`) y recorrer `tests/` | cierra A2 | una línea de `ci.sh` + lista de excepciones |
| 8 | Lector estricto de enteros (`-?[0-9]+` propio, como `isNatStr`) | cierra A8; el formato aceptado coincide con `formats.md` y con Julia | ~5 líneas en `Parse.lean` y `GroupFile.lean` |
| 9 | Script que valide los punteros `archivo:línea` de `TRUST.md` | evita la deriva de A5 | ~20 líneas de Python |
| 10 | Golden negativo: caché con `.in` correcto y `.cert` corrupto (también con `precheck false`) | cubre el único camino de caché sin prueba dedicada (A9) | dos archivos + un `#guard_msgs` |
| 11 | Formato disperso en el archivo de certificado para tamaños S₆ (hoy el lector lee bloques densos y deriva la forma dispersa) | menos tiempo de lectura/elaboración; no medido | cambio de formato + exportador; medio |

## 6. Experimentos para el revisor principal

**E1 (A3) — `debug.skipKernelTC`.**
```lean
import SNFCert.Cert.Cmd
set_option debug.skipKernelTC true in
set_option snfCert.precheck false in
#snf_cert "SNFCert/Cert/testdata/s3_badU.txt" as BadSkip
#print axioms BadSkip
```
Esperado si la lectura es correcta: el comando **acepta** y `#print axioms` muestra solo axiomas estándar. Si rechaza,
A3 se retira.

**E2 (A4) — `as` como palabra clave.**
```lean
import SNFCert.Cert.Cmd
example (as : List Nat) : as = as := rfl
```
Esperado si A4 es cierto: error de sintaxis en `as`. Sin el `import` debe compilar.

**E3 (A8) — separador `_`.** Copiar `SNFCert/Cert/testdata/s3.txt` (o el certificado válido más pequeño) cambiando una
entrada `0` de `A` por `0_0`, y ejecutar `#snf_cert "<copia>" as Und`. Esperado: aceptado (se lee como 0). Con `1_0` en
una tabla `.group` de orden ≥ 11, la entrada se lee como 10.

**E4 (A1) — partición a 120 columnas.**
```lean
theorem a_theorem_with_a_deliberately_long_name_to_force_wrapping_of_the_message : True := trivial
theorem short_but_native : 2 + 2 = 4 := by decide +native
#print axioms a_theorem_with_a_deliberately_long_name_to_force_wrapping_of_the_message
#print axioms short_but_native
```
Pasar la salida por `python3 scripts/axioms_gate.py --min 0`. Esperado: `exit 0` (ninguna de las dos se rechaza si la
segunda se parte; si no se parte, alargar el nombre a más de 21 caracteres, como aquí no hace falta, o añadir un
espacio de nombres).

**E5 (A9) — variables de sección.**
```lean
import SNFCert.Cert.Cmd
section
variable (M : Matrix (Fin 2) (Fin 3) ℤ)
#snf_cert "SNFCert/Cert/testdata/target_rect.txt" target M as SecVar
end
```
Esperado: rechazo (la igualdad `M = …` no es decidible para una variable). Si acepta, mirar el enunciado.

**E6 (A9) — HIT de caché con `.cert` corrupto.** Copiar una entrada válida de `tests/golden/`, cambiar un entero de
`D` en el `.cert` dejando el `.in` intacto, y ejecutar `#bc_auto … check`. Esperado: error del precheck (o del kernel
con `snfCert.precheck false`), sin teorema.

## 7. Lo que no revisé

* El cuerpo de los ocho informes de contexto, salvo la tabla de `A6_audit2_fixes.md` y los encabezados de las dos
  auditorías GPT: no verifiqué uno por uno todos sus hallazgos "arreglados".
* `SNFCert/Sparse/Soundness.lean` (líneas 1–299), `SNFCert/BC/Model.lean` (la definición de `BCModel` frente al
  artículo es de otro revisor), `SNFCert/Lib/{Examples,GroupTabTests,TestSmall,TestS5,TestS6,TestDataDep}.lean`,
  `experiments/downstream`, `scripts/snf_py.py`, `scripts/julia/snf_oracle.jl`, la mayor parte de `docs/spec/formats.md`.
* El recuento "31 negative tests" de `TRUST.md`.
* Rendimiento: no medí nada.
* `ci/github-actions-ci.yml` solo por `grep`.
* `#bc_cert`/`#bc_auto` bajo `debug.skipKernelTC` (solo probé `#snf_cert`; usan el mismo `addDecl`).
* E6 (HIT de caché con `.cert` corrupto) no se ejecutó.

## Apéndice — experimentos Lean ejecutados (2 de los 3 permitidos)

Archivos en `/private/tmp/claude-501/-Users-juancagc-Final-CAFM-Lean/9edd8f4d-542a-4d27-9a3e-f66929386649/scratchpad/A/`
(`Exp1.lean`, `Exp1.out`, `Exp2.lean`, `Exp2.out`, `s3_underscore.txt`, `g1.txt`). `lake env lean`, 13 s y 2 s.

**X1 (`Exp1.lean`, importa `SNFCert.Cert.Cmd`).**

| experimento | resultado |
|---|---|
| E3: `s3.txt` con la primera fila de `A` terminada en `0_0` | **aceptado**: `#snf_cert: Und : 10×7, free rank 0, torsion [2]` → A8 confirmado |
| E1: `debug.skipKernelTC true` + `snfCert.precheck false` sobre `s3_badU.txt` | **aceptado**: `#snf_cert: BadSkip : 10×7, free rank 0, torsion [2]`; `'BadSkip' depends on axioms: [propext, Classical.choice, Quot.sound]` → A3 confirmado |
| control: lo mismo sin `skipKernelTC` | rechazado: ``the kernel rejected the check `T·V = D` `` (correcto) |
| E5: `target M` con `variable (M : Matrix (Fin 2) (Fin 3) ℤ)` | rechazado (correcto), con mensaje poco claro: `(kernel) declaration has free variables 'SecVar'` |
| E2: `example (as : List Nat) : as = as := rfl` | **error**: `unexpected token 'as'; expected '_' or identifier` → A4 confirmado |

**X2 (`Exp2.lean`, importa solo `Mathlib.Tactic`).** Control de E2: el mismo `example (as : List Nat)` compila. Salida
de `#print axioms` para un teorema con axiomas estándar + hecho nativo (partida en 4 líneas), con `admit`
(`[propext, sorryAx, Classical.choice, Quot.sound]`, una línea, el gate **sí** lo detecta) y sano. Gate sobre
"nativo compuesto + sano + línea de aviso de `sorry`": `axioms_gate: 1 declarations audited`, `exit 0` → A1 confirmado
con salida real, incluido el detector de `sorry` que no casa.

En el caso de `BadSkip` el enunciado aceptado resulta ser verdadero (la `A` y la torsión `[2]` de S₃ son correctas; lo
corrupto es `U`), pero el kernel no comprobó nada: con el mismo par de opciones un certificado con `D` o `T` falsos
entraría igual (no ejecutado; se sigue de que no hay ninguna comprobación activa).
