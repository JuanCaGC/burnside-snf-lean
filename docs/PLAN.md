# Plan del proyecto (escrito el 4 nov 2026; entrega final 9 dic, progress check 25 nov)

Estado vigente: [STATUS.md](STATUS.md) (12 nov 2026). Este plan conserva las decisiones y el calendario originales;
las notas «hecho» distinguen lo completado de lo que aún debe revisar el estudiante.

## 1. El feedback del profesor, traducido a tareas
Tu resumen: *"poner en Lean la prueba, la conexión con matrices, algo como dado grupo y matrices, verificar;
statements míos y la prueba puede ser automatizada; después pensar en cómo hacerla rápido; revisar la librería
u otras librerías a ver si ya hay algo parecido"*. Mi lectura (confírmala con él en la próxima ocasión):

| lo que dijo | qué significa para el proyecto | tarea |
|---|---|---|
| "la conexión con matrices… dado grupo y matrices, verificar" | Hoy Lean prueba "el grupo presentado por la matriz `A` es …", pero `A` viene de Julia. Hay que definir `BC_n(G)` **dentro de Lean** y que sea Lean quien construya la presentación; Julia/Python solo aportan un certificado SNF no confiable. | **C2** (hecho: modelo, puente general y corolarios abstractos) |
| "statements míos" | Las *definiciones y enunciados* los revisas y apruebas tú (`docs/spec/bc_definition.md`, 5 decisiones D1–D5 al final). | tú |
| "la prueba puede ser automatizada" | `decide +kernel` + agentes. Cada pieza escrita por IA se documenta en `NOTES.md` y debes poder explicarla. | todas |
| "cómo hacerla rápido" | Hoy S₄ tarda ≈34 s y C₂×S₃ ≈57 s (matrices densas). Las matrices son muy ralas (S₆: 0.8 %), así que un checker disperso debería ser órdenes de magnitud más rápido. | **C1** (hecho: verificador disperso, incluidos certificados de matrices de S₅/S₆) |
| "revisar la librería / otras" | Hecho en lo esencial (§2). (Hecho: sonda y mediciones en `docs/reports/C3_hex_probe.md`.) | **C3** |

## 2. ¿`leanprover/hex` ya hace lo que quiere este proyecto? ¿Puedo confiar en el autor?
Detalle y fuentes en `docs/related_work.md`. Resumen verificado leyendo el código (commit `84fc884` de `kim-em/hex-dev`):

* `leanprover/hex` es un **agregador** de librerías de álgebra computacional verificada (Lean FRO, Kim Morrison,
  Apache-2.0). La parte de **Smith normal form** (`HexSmith`, `HexSmithTheory`) **existe pero no está publicada**:
  vive en el monorepo de desarrollo `kim-em/hex-dev` (snapshot leído el 4 nov 2026) y los repos `leanprover/hex-smith*`
  están vacíos.
* Lo que tiene es *casi exactamente* lo nuestro: `IsSNF` con inversas por un solo lado (la misma decisión que
  tomamos), certificado en listas `SmithWitness` + `checkSmithList` con soundness, el teorema
  `SmithQuotient A r factors : (ℤᵐ/rowspan A) ≃ ℤ^(m−r) × ⨁ ℤ/dᵢ` (= nuestro Teorema 2) y una tactic `smith` que
  calcula el SNF y entrega la prueba al kernel. Un truco que nos sirve: el certificado incluye `T = U·A`
  (así se verifican dos productos, no tres).
* **No** tiene nada de grupos de Burnside, presentaciones desde un grupo, ni importación desde Julia. Esa parte
  (el vínculo grupo→matriz) sigue siendo la contribución original, y es justo lo que pide el profesor.
* **Confianza.** En Lean no se confía en el autor sino en (a) los *enunciados* que uses (los lees), (b) `#print axioms`
  y (c) que no haya `sorry`/`native_decide`. Kim Morrison es mantenedor veterano de Lean/Mathlib y `leanprover` es la
  organización oficial; **pero** ~27 de ~46 commits los hizo un agente automático (`claude`), el código SNF no está
  publicado (puede cambiar), y fija Lean `v4.35.0-rc3` + otro commit de Mathlib. En el código que leí:
  0 `sorry`, 0 `native_decide`, 0 `axiom`; `@[extern]` solo en `HexArith` (con cuerpo de referencia en Lean).
  (Hecho C3: compila con nuestro toolchain, axiomas estándar; el informe corrige el conteo de `implemented_by` a 2.)
  **Veredicto:** úsalo como *verificación cruzada independiente* y fuente de diseño; no como cimiento único de tu
  entrega. Mantén tu propio checker (lo entiendes y lo defiendes oralmente).
* Otras: Mathlib solo tiene SNF *existencial* (`Submodule.smithNormalForm`); Isabelle (AFP `Smith_Normal_Form`,
  Divasón–Thiemann 2022) tiene exactamente el patrón "certificado externo + chequeo"; Coq (CoqEAL, 2016);
  Lean `NormalForms` (Ji, 2026) solo matrices cuadradas no singulares ⇒ no nos sirve.

## 3. Dónde estamos
Probado en Lean, `lake build` sin `sorry`, axiomas estándar: Teorema 1 y 2 (cokernel de una matriz rectangular),
`Certificate.sound`, y los conúcleos de las matrices de Julia. (Hecho: `BC2_S3`, `BC2_S4`, `BC2_C2S3`,
`BC2_A5` desde el modelo; `bridge_general` los transfiere a la definición abstracta. El verificador disperso
certifica también las matrices de S₅/S₆, sin enlace al modelo. Auditorías C5/C8/C10 y Codex realizadas.)
**Falta**: revisión del estudiante de los enunciados y entrega final; Lema 5.1 y forma fuerte de (5.2), entre los huecos de STATUS §4.
Datos nuevos (ya generados con Julia, en `certs/`): A₅, D₅, D₇, S₅ (142×68), S₆ (591×259) con inversas, y la lista
canónica de símbolos de la definición directa para S₃, S₄, C₃, C₂×S₃ (`certs/oracle/`), que servirá de oráculo.
Observación: esos tamaños de Julia son 11 símbolos / 24 relaciones para S₃, 107 / 270 para S₄ y 68 / 150 para C₂×S₃.
El modelo Lean impone (C) para todo elemento: 11 / 26, 107 / 542 y 68 / 163, respectivamente; A₅: 209 / 2939.

## 4. Hoja de ruta
(Hecho al 12 nov: C1/C2/C3/C5; resultados desde el modelo para S₃/S₄/C₂×S₃/A₅, relaciones declarativas,
puente general y cruces de matrices de Julia con el modelo para S₃/S₄/C₂×S₃/A₅/D₅/D₇. Los plazos siguientes
son el plan original; siguen pendientes la revisión y exposición del estudiante.)
* **4–5 nov (créditos, §5)**: sesiones C1, C2, C3, C5 (y C6). Yo preparo todo; tú: GitHub + entorno de la nube (ya no se usa).
* **5–12 nov**: revisar ramas/PRs con calma; decidir D1–D5; integrar C1 (checker rápido) y C5 (auditoría).
* **12–25 nov**: BC₂(S₃) *desde la definición* completo en Lean (Tier 1 de la spec) + comparación con el oráculo;
  S₄ si el checker rápido está integrado; informe hex (C3); esqueleto del write-up.
* **25 nov – progress check**. Mostrar: (a) teorema general + checker (hecho), (b) tres certificados reales
  (hecho) + más escala, (c) `BC_2(S_3)` definido y calculado en Lean desde la definición, con test diferencial
  contra Julia, (d) comparación con hex.
* **25 nov – 9 dic**: S₄ y C₂×S₃ desde la definición; stretch (una de): enunciado declarativo de las relaciones +
  prueba de que la lista ejecutable es exactamente eso, o acuerdo Teorema 5.2 ⇔ definición directa en un caso;
  write-up final (3–10 págs) con la sección de confianza; cierre de NOTES.md.

## 5. Cómo gastar los 100 USD de créditos (vencen el 5 nov 2:59 AM EST)
Los créditos solo aplican a **sesiones en la nube**. Tu plan es Pro y *extra usage* está desactivado: no habrá cargos
sorpresa, pero cuando se acaben los créditos las sesiones en la nube pasarían a consumir el límite de tu plan.
Por eso conviene dejar de lanzar cosas cuando el saldo esté bajo.

| id | qué hace | salida | riesgo | costo (muy aproximado) |
|---|---|---|---|---|
| **C1** (hecho: verificador disperso, incluidos certificados de matrices de S₅/S₆) | checker disperso + `T=U·A`; escala a S₅/S₆ (`tasks/C1_fast_checker.md`) | rama + informe de tiempos | bajo | medio |
| **C2** (hecho: modelo, puente general y corolarios abstractos) | `BC_n(G)` en Lean + tests contra Julia + S₃ de punta a punta (`tasks/C2_bc_model.md`) | rama + informe | **alto** (pero es lo más valioso) | **el mayor** |
| **C3** | sonda de hex: compilar, medir, `#print axioms`, puente de enunciados (`tasks/C3_hex_probe.md`) | informe (+ proyecto sonda) | medio (puede ser un resultado negativo limpio) | medio |
| **C5** | auditoría independiente + tests de mutación (`tasks/C5_audit.md`) | informe + `NegativeTests.lean` | bajo | bajo |
| **C6** | borrador LaTeX del write-up (`tasks/C6_writeup_draft.md`) — opcional | `paper/writeup.tex` | bajo | bajo |

No sé cuánto cuesta realmente cada sesión; las cifras relativas son una suposición. Orden: C1 primero (prueba que el
entorno funciona), luego C2, C3, C5 en paralelo, C6 solo si sobra. Yo no recibo avisos de las sesiones en la nube:
las revisas en la app (o me dices y las leo desde sus ramas). Detenerlas: desde la app.

Lo que necesitas hacer tú (no puedo hacerlo desde aquí): (1) autorizar la creación del repo privado en GitHub (lo creo
yo con `gh`), (2) darle acceso a Claude Code web y (3) configurar el entorno de red de la nube (ya no se usa; `scripts/cloud_bootstrap.sh` sigue en el repo).

## 6. Decisiones tuyas (antes de fiarte de C2)
D1 modelo computacional + tests diferenciales (por defecto) vs. definición abstracta en Mathlib (stretch);
D2 relación (C) para todo `g` (por defecto) vs. generadores; D3 caracteres como funciones a `ZMod D`, `D` = exponente
de `G`; D4 mantener `Θ₂` como en (4.2) del paper; D5 grupos y `n`: S₃ → S₄ → C₂×S₃, `n=2`. Y: ¿hex solo como
verificación cruzada (recomendado) o como dependencia?

## 7. Riesgos
* La red del entorno en la nube puede bloquear la caché de Mathlib o la descarga de Lean ⇒ la primera sesión lo dirá.
* C2 podía no terminar (riesgo original; hecho: los tres tiers, ver STATUS §3). Sigue pendiente la revisión humana.
* Una definición de `BC_n(G)` que "coincide en números" no prueba fidelidad al paper: la fidelidad se defiende leyendo
  la definición contra el paper (tu parte) y con el oráculo símbolo por símbolo (la parte de Julia).
* Todo lo escrito por agentes debe pasar por tu revisión antes de entrar en la entrega (el curso lo exige).
