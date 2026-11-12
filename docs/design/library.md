# Diseño: de proyecto de curso a biblioteca Lean usable (`SNFCert`)

Escrito el 5 nov 2026 por Claude (asistido por IA; las decisiones marcadas **[TÚ]** son de la estudiante).
Etiquetas: **HECHO** (existe en el repo, con ruta), **MEDIDO** (un comando que corrí), **LEÍDO** (de una fuente nombrada),
**PROPUESTA** (diseño, no existe), **NO VERIFICADO**. (Estado al escribir el diseño, 2026-11-04. A 2026-11-05 ya existen `#snf_cert`, `FinGroupTable.IsGroupTab`, `bc_of_check`, `#bc_cert` y `#bc_auto`; ver `docs/reports/F4_bc_cert_auto.md`. Las secciones de diseño siguen siendo propuestas históricas salvo las notas de estado.)

---------------------------------------------------------------------------------------------------------------------------------

Nota al 12 nov: estado canónico en [STATUS.md](../STATUS.md); los nombres y rutas de la API propuesta abajo
son bocetos, no declaraciones existentes. El CI actual tiene 14 gates (la medición de 9 citada abajo es histórica).

## Estado a 6 nov 2026 (`master` 103a96d) — nota añadida por la tarea Docs-B6; el resto del documento es el diseño del 4–5 nov
Etiquetas como arriba. «HECHO» = fusionado en `master` con informe; lo que dicen los informes sobre `lake build`/axiomas es de segunda mano (el único chequeo conjunto anotado es el de `docs/design/project_map.md` §6: los 9 gates de `scripts/ci.sh` pasaron en `46d5d37`).

| fase / producto | estado | dónde |
|---|---|---|
| F0 licencia | **HECHO**: `LICENSE` (MIT). Repo público, nombre del paquete: **sin decidir** (D-L4, D4 de `next_steps.md`; `README.md` dice que el repo aún no es público) | `LICENSE`, `README.md` |
| F1 empaquetado | **HECHO** (PR #23): bibliotecas `SNFCertCore < Pres < BC < Scale` y `Examples/Research/Audit`; `scripts/ci.sh`; capas comprobadas por `scripts/check_layers.py` (hecho A3: queda 1 violación conocida Roadmap→Examples, `BridgeS3`). Docs generadas con doc-gen4 (`docbuild/`): no probado | `docs/reports/F1_packaging.md`; `project_map.md` §3 |
| F2 P1 (`#snf_cert`) | **HECHO** (PR #22) + L6 `target`/`strict` (PR #26) + A5 formatos frontera (PR #32). Sin `target`, el teorema habla de la matriz **del archivo** | `TRUST.md` §3c–3d |
| F3 P2-entrada (`FinGroupTable.IsGroupTab`, `bc_of_check`) | **HECHO** (PR #21) | `SNFCert/Lib/GroupTab.lean`, `BCGeneric.lean` |
| F4 oráculo (`#bc_cert`, `#bc_auto`) | **HECHO** (PR #25), con A2 (PR #29) y A6 (PR #39). (Hecho A3: `.cert`/`.group` y caché como dependencias de Lake, con gates estático y de recompilación) | `F4_bc_cert_auto.md`, `A2_cache_validate.md`, `A6_audit2_fixes.md` |
| Proyecto consumidor externo | **HECHO** (PR #34, A4), por `require` de ruta; por URL de git: no probado | `experiments/downstream/`, `A4_downstream.md` |
| F5 escala | **parcial** (PR #24, R9): `BC₂(A₅)` desde el modelo; el límite genérico de `#bc_cert` sigue en orden ≈ 12; S₅/S₆ solo tienen certificados de matrices de Julia | `R9_a5_fast.md`, `TRUST.md` §4 punto 6 |
| F6 P3: puente Teorema 5.2 ↔ `BCModel` | **parcial**: el puente **general** modelo ↔ definición abstracta de R7 está probado (`bridge_general`, PRs #27–#38: B1, B3, B4, B6a–B6c). **No hecho**: L11/L12 (Lema 5.1, matriz de bloques de Julia) y un comando o teorema de usuario del tipo `presIso_of_check` (la herramienta genérica `cokerEquivOfCert` existe en `SNFCert/Roadmap/PresentedIso.lean`, pero solo se usó con datos para S₃ en `PsiS3`) | `B6c_assembly.md`; `next_steps.md` §2 (B7) |
| Corolarios concretos (hecho al 12 nov) | A₅/D₅/D₇: `thm52_A5_iso_BCModel`, `thm52_D5_iso_BCModel`, `thm52_D7_iso_BCModel`; S₄/C₂×S₃/A₅: `BC2_S4_abstract`, `BC2_C2S3_abstract`, `BC2_A5_abstract` | `SNFCert/Thm52CrossMore.lean`, `SNFCert/AbstractExamples.lean` |
| F7 release | **no hecho** (docs finales, `CHANGELOG`, etiquetas, Reservoir; depende de D-L4) | – |

Dos afirmaciones de este documento que **ya no son ciertas** y que se corrigen más abajo con una nota local: (i) «completitud de la enumeración de subgrupos/caracteres sigue abierta» (§1, §10.2): probada en general en B3/B4; (ii) «independencia del orden de `GroupEnum` sin hacer» (§10.2): probada **solo como isomorfismo abstracto** (`BCModel_enum_independent`), no para matriz o certificado.

## 0. Resumen

1. **Objetivo.** Que otra persona, con un grupo `G` y una matriz `A` (o solo el grupo), pueda obtener en Lean un teorema del tipo
   «la presentación `A` define el mismo grupo que `BC_n(G)`, y ese grupo es `ℤ^f × Π ℤ/dᵢ`», sin entender el interior del proyecto
   y sin tener que confiar en nuestros scripts.
2. **Ya tenemos la arquitectura correcta** (productor no confiable → certificado → verificador con teorema de corrección). Falta la
   *forma de biblioteca*: API estable, entrada cómoda de grupos, un comando/tactic que lea un certificado, empaquetado, CI, docs, licencia.
   (Hecho: entrada por tabla, comandos, empaquetado, CI local y MIT; estabilidad y publicación siguen pendientes.)
3. **Tres productos con tres niveles de ambición**, para no mezclar lo que se puede entregar en semanas con lo que son meses:
   - **P1 `SNFCert.Core`**: cualquier matriz entera + certificado SNF ⇒ grupo. Independiente de Burnside. (Casi listo: §3.)
   - **P2 `SNFCert.BC`**: «dado un grupo finito `G` y `n`, ¿es `A` la matriz de `BC_n(G)`?» para grupos pequeños (|G| ≲ 50 hoy).
   - **P3 `SNFCert.BC.Scale`**: lo mismo para grupos grandes vía Teorema 5.2 (hecho: puente de la definición abstracta ↔ `BCModel`; pendiente: Lema 5.1 y forma fuerte de (5.2)).
4. **Julia ↔ Lean.** Recomiendo que el *contrato* sea un **formato de archivo versionado** (§6) y encima tres conveniencias, de menor a mayor
   acoplamiento (§7): (A) Julia escribe el archivo, Lean lo lee con un comando; (B) un comando Lean que *invoca* a Julia y cachea el resultado
   (el patrón de `bv_decide`/`bv_check`); (C) Julia como «director» que lanza `lake` para verificar. **No** recomiendo FFI Lean↔libjulia ni confiar
   en la salida del oráculo. Invariante: **el enunciado del teorema se construye en Lean desde las entradas del usuario, nunca desde la salida
   del oráculo**; si el oráculo miente o falla, el resultado es un error de elaboración, no un teorema falso.
5. **Plan por fases** (§9): F0 decisiones y licencia → F1 empaquetado y CI → F2 `Core` + comando `#snf_cert` → F3 entrada de grupos por tabla
   + teorema genérico `bc_of_check` → F4 oráculo Julia ↔ Lean → F5 escala (R9) → F6 puente Teorema 5.2 + verificador de isomorfismo de
   presentaciones → F7 documentación y release v0.1/v0.5/v1.0. F0–F4 caben razonablemente antes del 9 dic *si se acota*; F5–F6 son trabajo futuro con evidencia ya en el repo.
6. **Spikes que hay que hacer primero** (§8): cinco experimentos de ≤ 1 día que deciden las opciones de §7 (el principal: ¿puede un comando de Lean leer un
   archivo y producir un teorema por `decide +kernel` sin pasar por Python?).

---------------------------------------------------------------------------------------------------------------------------------

## 1. Qué significa «funcional y completa» (criterios de aceptación por versión)

| versión | criterio verificable | contenido |
|---|---|---|
| **v0.1** «Core usable» | un proyecto externo hace `require` y prueba `Coker A ≃ …` para su matriz en < 10 líneas, con CI verde | P1: `Certificate`, `SparseCertificate`, teoremas de corrección, comando `#snf_cert`, formato de archivo v1, docs de API, TRUST.md |
| **v0.5** «BC pequeño» | el mismo proyecto, dando `G` como tabla o generadores de permutaciones y `n`, obtiene `BC_n(G) ≃ …` para |G| ≤ ~24 en < 10 min | P2: `GTab` con `IsGroup` decidible, `bc_of_check` genérico, exportador Julia `group → tabla`, oráculo (§7B) |
| **v1.0** «completa» | v0.5 + verificador de isomorfismo de presentaciones + grupos de tamaño de A₅/S₅ vía Teorema 5.2 + tutorial + estabilidad de API documentada | P3 (F5–F6) |

«Completa» **no** incluye: demostrar que `BCModel` es la definición del paper (es la lectura de la estudiante; ver §10), ni probar la completitud de la
enumeración de subgrupos/caracteres (sigue abierto en los informes C7/C8/C9). *[Nota 6 nov: la completitud de subgrupos y caracteres ya está probada en general (B3/B4); lo que sigue siendo lectura de la estudiante es que la formalización R7 del artículo, a la que `BCModel` es ahora isomorfo por `bridge_general`, diga lo que dice el artículo. Ver «Estado» arriba.]*

## 2. Historias de usuario (lo que debe poder hacer alguien ajeno)

| id | historia | producto |
|---|---|---|
| U1 | «Tengo una matriz entera `A` y su SNF de OSCAR/Sage/Magma/Mathematica. Quiero un teorema Lean `Coker A ≃ ℤ^f × Π ℤ/dᵢ`.» | P1 |
| U2 | «Tengo el grupo `G` (generadores de permutaciones) y `n`. Quiero un teorema Lean `BC_n(G) ≃ …` sin escribir nada de Lean.» | P2 (+oráculo) |
| U3 | «Tengo `G`, `n` y una matriz `A` que calculé con mi propio código. Quiero verificar que `A` es *exactamente* la matriz de relaciones de `BC_n(G)`.» | P2 |
| U4 | «Mi matriz `A` presenta (creo) el mismo grupo que `BC_n(G)` pero con otros generadores (p. ej. Teorema 5.2). Quiero un certificado de isomorfismo.» | P2/P3 (verificador de presentaciones) |
| U5 | «Quiero usar sólo la parte SNF en mi propio proyecto, sin la parte Burnside.» | P1 como paquete separado |
| U6 | «Soy desarrollador de Julia: quiero llamar `certify(G, n)` desde Julia y recibir un `.lean` que compila.» | exportador Julia |

## 3. Estado actual: qué se puede reutilizar y qué no

**HECHO y reutilizable ya (P1):**
- `SNFCert/Core.lean`, `Torsion.lean`: Teoremas 1 y 2 para cualquier matriz rectangular entera.
- `SNFCert/Checker.lean`: `Certificate`, `check`, `sound`. Enunciados protegidos (CLAUDE.md regla 2).
- `SNFCert/Sparse/*`, `SparseInstances`, `Sparse/Bridge`, `SparseSmall`: verificador disperso (S₆ ≈ 12 s en el kernel según C1; MEDIDO por C1/C10).
- Formato de texto de certificados (`A (m x n)`, `U`, `V`, `D`, `Uinv`, `Vinv`) y `scripts/export_snf*.py`.
- `NegativeTests*.lean`: pruebas de que certificados corruptos se rechazan.

**HECHO (P2; empaquetado desde F1):** `SNFCert/BC/*` (`GroupEnum`, `GTab`, `Sym`, `relationRows`, `BCModel`), `Presentation`, `PresentedLattice`; pruebas por grupo
(`BC2S3`, `BC2S4`, `BC2C2S3`) escritas a mano + etapas generadas (`Stage/*`).

**Obstáculos concretos para un tercero (todos leídos en el repo):**
1. (Estado al escribir el diseño; hoy ya hay `LICENSE` MIT y `scripts/ci.sh`.) No había `LICENSE` (MEDIDO: `ls LICENSE*` vacío), ni CI (`.github` no existe), ni tags, ni docs generadas, ni API declarada estable.
2. Un grupo entra por `GroupEnum G` sobre un grupo de Mathlib, con completitud y ausencia de duplicados probadas por `decide +kernel`
   (`SNFCert/BC/Groups.lean`). (Hecho: `FinGroupTable` y `#bc_cert`/`#bc_auto` permiten entrada por archivo de tabla.)
3. Cada resultado es un archivo hecho a mano con el patrón de `BC2S3.lean` (datos generados por Python → `denseRows … = Data.A` → cuatro conjuntos → `check`). (Hecho: teorema genérico `bc_of_check` en `SNFCert/Lib/BCGeneric.lean`.)
4. El kernel calcula `relationRows` él mismo; S₄ tarda ≈ 136 s con etapas generadas; A₅ no se alcanza (R1 estima 1–1.5 h). *[Nota 6 nov: R9 (PR #24) lo logró con definiciones rápidas probadas iguales: `BC2_A5`.]*
5. El repo era una sola `lean_lib` (hecho F1: varias bibliotecas; `lakefile.toml` tiene ahora los agregados por defecto `SNFCert` y `SNFCertTests`).
6. Dependencia de versión: Mathlib fijado a `v4.35.0` (`lakefile.toml`); cualquier proyecto externo debe usar exactamente esa versión de Mathlib o actualizar la nuestra.
7. El oráculo Julia vive en otro repositorio de la estudiante (`combinatorial-burnside-groups` @ `055d1b5`, `~/Groups/bc`), con rutas absolutas en `scripts/gen_cert.jl` (`const BC = "/Users/juancagc/Groups/bc"`).

## 4. Arquitectura propuesta (PROPUESTA)

Un repositorio, varias `lean_lib` (cada una con su `roots` y sus imports permitidos; un chequeo de CI prohíbe imports hacia arriba):

```
SNFCert.Core        Core, Torsion, Checker, Sparse/*        — depende sólo de Mathlib.  (P1)
SNFCert.Cert        formato de archivo v1, parser en Lean, comando #snf_cert, tactics de ayuda
SNFCert.Pres        Presentation, PresentedLattice, verificador de isomorfismo de presentaciones   (P2/P3)
SNFCert.BC          GroupEnum/GTab, Sym, relaciones, BCModel, bc_of_check, Declarative, SideCondition   (P2)
SNFCert.BC.Scale    Roadmap/Thm52*, puente a BCModel, certificados por bloques [H,Y]   (P3, futuro)
SNFCert.Examples    S3, S4, C2xS3, A5… (datos generados) — NO es dependencia de las anteriores
SNFCert.Research    Modular/*, Spike/*, Toy, NegativeTests de investigación  — fuera del paquete publicado
```
**[TÚ] D-L1**: ¿un solo paquete con varias libs (más fácil de mantener, un `require` trae todo pero `lake build SNFCert.Core` basta) o dos paquetes
(`snfcert` y `snfcert-bc`)? Recomiendo **un paquete**, publicado con `defaultTargets = ["SNFCert.Core", "SNFCert.BC"]` y `Research`/`Examples` fuera del defecto.

### 4.1 API pública mínima (PROPUESTA; los nombres no existen todavía)
Los enunciados que la estudiante debe aprobar (regla del curso):

```lean
-- P1 -----------------------------------------------------------------------------------------------
namespace SNFCert
/-- Certificado disperso: A (m×n), U, V, Uinv, Vinv, T = U*A, d. -/
structure SparseCert (m n : ℕ) where  ...
theorem SparseCert.group (c : SparseCert m n) (h : c.check = true) :
    Nonempty (Coker (c.toMat A) ≃+ (Fin c.freeRank → ℤ) × Π i : Fin c.torsion.length, ZMod (c.torsion.get i))
-- comando: lee el archivo en tiempo de elaboración, el enunciado sale de los DATOS del archivo
#snf_cert "certs/mymatrix.txt" as myMatrixGroup      -- genera `theorem myMatrixGroup : Nonempty (Coker … ≃+ …)`

-- P2 -----------------------------------------------------------------------------------------------
/-- Tabla de multiplicación con axiomas de grupo decidibles. -/
structure GTab ... ; def GTab.IsGroup (T : GTab) : Prop  -- instance : Decidable T.IsGroup
def GTab.toGroup (T : GTab) (h : T.IsGroup) : Type -- el grupo que presenta la tabla (o `Group` sobre `Fin T.size`)
theorem bc_of_check (T : GTab) (hT : T.IsGroup) (n : ℕ) (c : SparseCert _ _)
    (hA : c.A = denseRows _ (T.relationRows n)) (h : c.check = true) :
    Nonempty (BCModel n T ≃+ ℤ^f × Π ZMod d)
#bc_cert group := "g.txt" n := 2 cert := "g_n2.cert" as BC2_G       -- U3: la matriz la pone el usuario
#bc_auto group := "g.txt" n := 2 as BC2_G                           -- U2: invoca al oráculo (§7B), cachea

-- U4 -----------------------------------------------------------------------------------------------
theorem presIso_of_check (A B M Φ X Y) (h : checkPresIso A B M Φ X Y = true) : Nonempty (Coker A ≃+ Coker B)
```
Decisiones **[TÚ]**: D-L2 nombres y forma exacta de estos enunciados; D-L3 si `BCModel` se define sobre `GTab` (con `IsGroup`) o se mantiene sobre
`GroupEnum` de un grupo de Mathlib y se *construye* el grupo de Mathlib desde la tabla (esto cambia `BCModel`/`GroupEnum`, que están marcados `REVIEW:`;
cualquier cambio exige re-pasar las pruebas `BC2_*` y una nueva auditoría tipo C10).

## 5. Entrada de grupos (U2/U3)

Hoy: `GroupEnum` sobre un grupo de Mathlib. Propuesta (PROPUESTA):
- Formato de grupo `group v1`: (a) tabla de Cayley (lista de listas de índices) **o** (b) generadores como permutaciones de `1..k` (formato de GAP/OSCAR).
- Lean decide `IsGroup` (O(|G|³); aceptable hasta |G| ≈ 100 en el kernel — NO VERIFICADO, es el primer chequeo del spike S4).
- Para (b), la clausura se calcula por una función Lean estructural con prueba de completitud (existe la lógica de clausura en `GTab.closure`, C2/R1);
  alternativa: el exportador Julia da la tabla ya cerrada y Lean sólo verifica los axiomas (más barato para el kernel, menos código).
- `label` (imágenes de permutación para imprimir símbolos en formato oráculo) pasa a ser opcional.

## 6. Contrato de formatos (PROPUESTA; v1 formaliza lo que ya existe)

**Certificado SNF `cert v1`** (boceto histórico; hecho: la cabecera implementada es `CERT 1`, no `SNFCERT 1`;
`certs/*.txt` incluye archivos heredados sin versión. Véase `docs/spec/formats.md`):
```
SNFCERT 1
title <libre>
A <m> <n> | U <m> <m> | V <n> <n> | D <m> <n> | Uinv … | Vinv …     (denso)  ó  (disperso: filas de pares col:val)
```
Cambios sobre hoy: cabecera con versión, bloques `Uinv/Vinv` obligatorios, variante dispersa estándar (hoy el disperso es un `.lean` generado), `T = U*A` opcional.
**Formato de grupo `group v1`** y **de consulta `query v1`**: `{ group: …, n: 2 }` más, opcionalmente, las filas de relaciones que el usuario afirma.
Se publica una especificación (`docs/spec/formats.md`) y archivos *dorados* (`tests/golden/*`) que todos los productores y consumidores deben pasar.

**Qué entrega cada parte y qué verifica Lean:**

| artefacto del oráculo | quién lo verifica | cómo |
|---|---|---|
| SNF (`U,V,D,Uinv,Vinv`) | kernel | `U·A·V = D`, `U·Uinv = 1`, `V·Vinv = 1`, `D` diagonal (HECHO) |
| matriz `A` afirmada por el usuario | kernel | `A = denseRows n (relationRows …)` (hecho: genérico desde F3, `bc_of_check`) |
| literales por etapas (para escala) | kernel | `cómputo = literal` (hecho para S₄, C₂×S₃ y A₅; generadores `StageGen.lean` y `StageGenF.lean`) |
| iso. de presentaciones `M, Φ, X, Y` | kernel | identidades enteras (HECHO a mano para S₃ en `PresentedIso`/`PsiS3`) |

## 7. El pipeline Julia ↔ Lean (lo que preguntaste)

### 7.1 Patrones que ya existen en el ecosistema (para no inventar)
- **`bv_decide`** (Lean core): ejecuta un solver SAT externo (CaDiCaL) y comprueba la prueba LRAT con un verificador con teorema de corrección;
  existe `bv_check`, que **lee una prueba ya guardada en disco** y se salta el solver (LEÍDO en la
  [documentación de `Std.Tactic.BVDecide`](https://lean-lang.org/doc/api/Std/Tactic/BVDecide.html)). Es exactamente nuestro patrón de «oráculo + certificado + verificador», incluida la versión con caché.
  *Matiz:* `bv_decide` usa `ofReduceBool` (confía en el compilador); nuestras reglas lo prohíben, así que copiamos la idea, no el mecanismo.
- **`polyrith`** (Mathlib) llama a Sage y devuelve un guion de táctica que se re-comprueba [memoria, NO VERIFICADO en esta sesión].
- **`hex`/`smith`** (Lean FRO): el productor está en Lean y corre en el intérprete; el kernel comprueba el resultado (LEÍDO y medido en C3). Requiere
  `precompileModules` y sólo funciona bajo `lake build`.

### 7.2 Opciones
| | idea | dirección | confianza | fricción | veredicto |
|---|---|---|---|---|---|
| **A** | Julia escribe `cert v1`; Lean lo lee con `#snf_cert`/`#bc_cert` | Julia → archivo → Lean | oráculo fuera de la base de confianza; el enunciado sale de los datos del archivo | el usuario corre dos programas | **base obligatoria** |
| **A′** | Julia escribe directamente un `.lean` (hoy: `export_snf*.py`) | Julia → `.lean` | igual, pero la generación de texto Lean queda en la cadena (el kernel igual re-comprueba) | más sencillo de depurar; archivos enormes, `maxHeartbeats 0` | mantener como camino de respaldo y para datos muy grandes |
| **B** | un comando Lean **invoca** `julia` (`IO.Process`) en tiempo de elaboración, guarda el certificado en caché (`.lake/snfcert-cache/<hash>.cert` + opcionalmente copiado al repo del usuario), y luego actúa como A | Lean → Julia → archivo → Lean | igual que A. Si Julia falla ⇒ error. El hash incluye entradas y versión del oráculo | `lake build` ya no es hermético si no hay caché; Julia+OSCAR (15 s de arranque, MEDIDO: `using Oscar` = 15.2 s con `--project=~/Groups/bc`) | **opcional** (`#bc_auto`), con modo `check` que exige caché (como `bv_check`) para CI |
| **C** | Julia como director: `certify(G, n; verify=true)` escribe el `cert`, genera un proyecto/archivo Lean y ejecuta `lake build` | Julia → Lean | igual | útil para desarrolladores Julia (U6), pruebas de regresión | **conveniencia** |
| **D** | Lean usa Julia en *tiempo de ejecución* por FFI (libjulia embebido) | Lean ↔ Julia | amplía la base de confianza y la fragilidad de compilación | muy alta | **no** |
| **E** | confiar en la salida de Julia para construir el *enunciado* | – | rompe el invariante | – | **prohibido** |

### 7.3 El invariante que lo hace seguro (para TRUST.md)
Dado `#bc_auto group := "g.txt" n := 2 as T`:
1. Lean lee `g.txt` y construye `G` (o falla). **El enunciado `BCModel 2 G ≃+ ℤ^f × Π ZMod d` se construye con `f`, `d` leídos del certificado, pero la prueba obliga a que
   `A = relationRows(G)` y a que `U·A·V = D`.** Un oráculo que miente produce `f,d` incompatibles con `G` ⇒ el kernel rechaza (se prueba con pruebas negativas, como en `NegativeTests*`).
2. Lo que el usuario debe confiar: el kernel, Mathlib, la lectura de `BCModel` frente al paper (`REVIEW:`), y que *su* `g.txt` describe el grupo que quiso. Lo que **no**: Julia, OSCAR, Python, el formato.

### 7.4 Preguntas de investigación (cada una es un spike de ≤ 1 día; ver §8)
- ¿Un `elab`/`macro` de Lean puede leer un archivo (`IO.FS.readFile`) y emitir una declaración cuya prueba sea `by decide +kernel` sobre los datos leídos, sin `maxRecDepth` ni explosión de memoria para la matriz de S₆ (591×259)? Alternativa: emitir `Lean.Expr` de listas con constructores `Int.ofNat/negSucc` (C1 mostró que los literales `-1` cuestan resolución de clases).
- ¿Funciona `IO.Process.output` dentro del servidor de Lean (VS Code) y bajo `lake build`? ¿Qué entorno hereda (`PATH`, `JULIA_PROJECT`)?
- ¿Cómo se hace hermético en CI sin Julia (caché versionada en el repo del usuario)?
- ¿Julia arrancando 15 s por consulta es aceptable? (agrupar varias consultas por llamada; servidor persistente es excesivo.)
- ¿Puede el oráculo producir también los **literales por etapas** (hoy los produce `StageGen`, que es Lean) para acelerar el kernel? Necesario sólo en F5.

## 8. Spikes (hacer antes de comprometerse con §4–§7)

| id | pregunta | entrega | criterio de éxito | tamaño |
|---|---|---|---|---|
| S1 | `#snf_cert "file"` lee un `cert v1` y genera el teorema de P1 | `experiments/L1/`, medición | S₄ y S₆ pasan; tiempos ≈ los de C1; enunciado = datos del archivo; certificado corrupto ⇒ error | 1 día |
| S2 | un comando invoca `julia --project=… script.jl` y recoge la salida | `experiments/L2/` | funciona en `lake build` y en el editor; caché por hash; error legible si falta Julia | 0.5 día |
| S3 | `GTab` con `IsGroup` decidible y `toGroup` | `experiments/L3/` | S₃, S₄ aceptados; una tabla no asociativa rechazada; tiempo para |G|=24, 48, 120 | 1 día |
| S4 | `bc_of_check` genérico: reemplaza `BC2S3.lean` a mano | `experiments/L4/` | `BC2_S3` reproducido por el teorema genérico sin archivo ad hoc | 1–2 días |
| S5 | exportador Julia `export_group(G)` → `group v1` (tabla) y `certify(G,n)` → `cert v1` con el paquete `BurnsideC.jl` existente | `scripts/julia/` | produce lo que S1/S3 leen para S₃, S₄, C₂×S₃; nada en el repo de Julia cambia (read-only: va como diff en `docs/patches/julia/` o en un wrapper) | 1 día |

## 9. Plan por fases

| fase | contenido | depende de | tamaño | salida verificable |
|---|---|---|---|---|
| **F0** decisiones | D-L1…D-L8 (§11); elegir licencia OSI (p. ej. Apache-2.0 o MIT; Reservoir exige licencia OSI) **[TÚ]**; política de versiones | – | 0.5 día | `LICENSE`, `docs/design/decisions.md` |
| **F1** empaquetado | dividir `lean_lib`s; mover `Roadmap/Modular/Spike` a `Research`; `README` con inicio rápido; CI (GitHub Actions: `lake build`, `#print axioms` como puerta, grep de `sorry/native_decide`, pruebas Python); docs con doc-gen4 | F0 | 1–2 días | `lake build` verde por librería; CI verde |
| **F2** P1 | API de `Core` (enunciados protegidos, ver §4.1), `cert v1`, `#snf_cert`, tutorial U1 | S1 | 2–3 días | proyecto de ejemplo externo (`examples/standalone/`) que hace `require` desde git |
| **F3** P2-entrada | `GTab.IsGroup`, `bc_of_check`, formato `group v1`, tutorial U3 | S3, S4 | 3–4 días (+ reauditoría si cambia `BCModel`) | `BC2_S3/S4/C2S3` reproducidos por el teorema genérico |
| **F4** oráculo | exportador Julia (S5), `#bc_auto` (S2), modo `check` con caché, U2 y U6 | S2, S5, F3 | 3 días | tutorial U2 de punta a punta en una máquina con Julia/OSCAR; en CI sin Julia con caché |
| **F5** escala | R9 (HECHO a 6 nov, PR #24: estructuras rápidas con igualdad demostrada), generación por etapas parametrizada, límites documentados | R9 | variable, riesgo alto | tabla de tamaños alcanzables |
| **F6** P3 *(parcial a 6 nov, ver «Estado»)* | puente Teorema 5.2 ↔ `BCModel` (R7 + L10–L12 de R4), certificados por bloques `[H,Y]`, `presIso_of_check` genérico | R7, R4 | semanas (≈ 1 500–2 000 líneas según R4) | A₅, S₅ certificados contra la definición |
| **F7** release | docs finales, `TRUST.md`, `CHANGELOG`, etiquetas `v0.1.0`/`v0.5.0`, publicación en Reservoir (repositorio público, `lake-manifest.json` en la raíz, licencia OSI, ≥ 2 estrellas, etiquetas `v…`; LEÍDO en [los criterios de inclusión de Reservoir](https://reservoir.lean-lang.org/inclusion-criteria)) | F1–F4 | 1 día | página en Reservoir |

**Relación con el curso.** Progress check 25 nov: F0, F1 y los spikes S1–S5 son alcanzables y *demostrables* («aquí está el spike que lee un certificado y produce el teorema»). 9 dic: F2–F4 si
los spikes salen bien; F5–F6 como trabajo futuro con las piezas ya fusionadas (R7, R9, C9) como evidencia. El write-up debe describir la biblioteca como **diseño + spikes + v0.x**, no como producto terminado.

## 10. Riesgos y huecos que no se cierran con empaquetado

1. **La brecha de significado** (que `BCModel` es la definición del paper): se hereda. *[Nota 6 nov: tras B6c la brecha se desplaza a la formalización R7 (`Thm52Sym/Rel/Conj.lean`), a la que `BCModel` es isomorfo en general; no desaparece.]* Debe aparecer en `TRUST.md` como supuesto del usuario #1, con las comprobaciones cruzadas (3 implementaciones) como evidencia, no como prueba.
2. **Completitud de la enumeración** (subgrupos, caracteres) sin demostrar; independencia del orden de `GroupEnum` (C9 T4) sin hacer. *[Nota 6 nov: completitud **probada en general** (B3 caracteres, B4 subgrupos); independencia del orden **probada como isomorfismo abstracto** (`BCModel_enum_independent`, B6c). Sigue abierto: independencia de la *matriz* y del certificado exportado respecto del orden, y que la tabla de un archivo sea el grupo pretendido.]*
3. **Escala**: el kernel es el límite; el usuario con |G| = 60 puede no obtener un resultado en tiempo razonable. Hay que fijar y publicar cotas honestas (hecho: A₅ alcanzado por la ruta especializada R9, `BC2_A5`; el límite genérico sigue en orden ≈ 12).
4. **Mantenimiento**: fijar Mathlib a un tag implica que cada subida de Mathlib puede romper cosas; coste continuo (política: subir sólo con CI verde).
5. **Cambiar `BCModel`/`GroupEnum` (D-L3)** invalida las pruebas `BC2_*` y las auditorías C8/C10: presupuestar reauditoría.
6. **Reservoir** exige repositorio público y ≥ 2 estrellas (LEÍDO): no es inmediato; un `require` desde git funciona sin Reservoir.
7. **El oráculo Julia** es un repositorio aparte y de solo lectura aquí: su evolución (parches de R2) no está aplicada. Hay que fijar el commit y probar con él.
8. **Autoría y uso de IA**: el curso exige que todo lo escrito por IA sea explicable y registrado en `NOTES.md`; una biblioteca pública debe declarar esa procedencia en `README`/`TRUST.md`.

## 11. Decisiones que te tocan **[TÚ]**
- **D-L1** un paquete con varias libs (recomendado) o dos paquetes.
- **D-L2** enunciados públicos de §4.1 (nombres, forma de `bc_of_check`, `presIso_of_check`).
- **D-L3** `BCModel` sobre `GTab` con `IsGroup` (cambio grande, mejor entrada) vs. conservar `GroupEnum` y construir el grupo de Mathlib desde la tabla (cambio pequeño).
- **D-L4** licencia (OSI) y si el repositorio será público (necesario para Reservoir y para que otros lo usen).
- **D-L5** alcance para el 9 dic: ¿F0–F3, F0–F4 o sólo spikes + diseño?
- **D-L6** ¿publicar P1 (`Core`) como paquete independiente además de la biblioteca completa?
- **D-L7** formato canónico del oráculo: texto (`cert v1`) vs. JSON; recomiendo texto por continuidad con `certs/*.txt`.
- **D-L8** ¿el wrapper Julia vive en el repo de Julia (tú lo gestionas) o aquí bajo `scripts/julia/`? (Esta sesión no puede escribir en `~/Groups`.)

## 12. Qué no verifiqué
- En esta sesión de diseño no se verificó S1 (hecho después: `SNFCert/Cert/TestS6.lean`; certificado de matriz solamente).
- En esta sesión de diseño no se midió S2 (hecho después: `experiments/L2/` y F4; caché/timeout probados en `SNFCert/Lib/TestBCAutoCache.lean`).
- Costes de `IsGroup` por kernel para |G| > 24 (S3).
- El comportamiento exacto de `polyrith` (sólo [memoria]); detalles de `bv_check` más allá de su documentación.
- Que `hex` sea reutilizable como dependencia; C3 lo midió y la recomendación sigue siendo no depender de él.
- (6 nov) Nada de lo marcado «HECHO» arriba lo reconstruí: es lo que dicen los informes y el PR; la tarea Docs-B6 no corrió Lean.
