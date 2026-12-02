# STATUS — hoja canónica de estado (qué está probado y qué no)

**Fecha:** 2 dic 2026 (actualiza la del 22 nov). `master` de GitHub está en `b8e5b8f` (subido el 2 dic; las fuentes Lean son las de `a6182d0`): las fuentes Lean son las de `4e4174f` más cuatro ediciones solo de comentarios; el resto de lo añadido es documentación y la reescritura del informe. Escrita por Claude (IA) leyendo el código; el estudiante
la revisa. **Regla:** todo documento vivo (`README.md`, `TRUST.md`, `docs/guide/`, `paper/writeup.tex`, comentarios)
debe coincidir con esta hoja. Si el código cambia, se cambia primero aquí. Los informes de `docs/reports/` son
históricos y pueden decir otra cosa: vale esta hoja.

«Probado» aquí significa: compila en `lake build`, sin `sorry` ni `native_decide`, y `#print axioms` da solo
`propext`, `Classical.choice`, `Quot.sound` (o un subconjunto).

## 1. Objeto y convención

* Artículo: Tschinkel–Yang–Zhang, *Combinatorial Burnside groups*, arXiv:2112.12801. El objeto de Lean es el grupo
  de la **versión v1 de arXiv (dic. 2021), en grado `n ≥ 1`**, con símbolos `(H, Y, β)` donde `H ≠ 1`.
* Fuera de alcance: `n = 0` (el cociente de Lean es `0`; el artículo trata el grado cero aparte; **decisión del estudiante, 28 nov 2026: se deja fuera y se declara como límite**) y el sector de `H`
  trivial de la versión de 2024 (según la auditoría de Codex del 10 nov; no comprobado por Claude).
* Relaciones: (C) conjugación, (V) anulación (leída por **posiciones**), (4.1), (4.2) con el término `Θ₂`.
  La relación (4.3) del artículo no se impone (el artículo la da como consecuencia; nadie lo ha comprobado aquí).
* Convención de matrices: columnas = generadores, **filas = relaciones**; `Coker A = ℤⁿ / rowSpan A`.

## 2. Las tres capas

| capa | qué es | enunciados principales |
|---|---|---|
| 1. Certificados | `U·A·V = D` con inversas enteras ⇒ `Coker A ≃+ ℤ^r × Π ℤ/dᵢ` | `coker_equiv_pi_zmod`, `coker_equiv_free_prod_torsion`, `Certificate.sound`, `SparseCertificate.sound` |
| 2. Modelo ejecutable | `BCModel n E`: `BC_n(G)` calculado desde la tabla de un `GroupEnum` (todos los símbolos, (C) para todo `g`) | `BC2_S3`, `BC2_C2S3`, `BC2_S4`, `BC2_A5`, `BC2_C3_generic` |
| 3. Definición abstracta y puente | `FreeSym G n ⧸ relBC true` con subgrupos de Mathlib y caracteres en `Circle` | `theorem52`, `bridge_general`, `abstract_of_model`, `BC2_*_abstract` |

## 3. Qué está probado

**Capa 1.** Teoremas 1 y 2 (`SNFCert/Core.lean`, `Torsion.lean`); verificador denso y disperso con corrección;
comandos `#snf_cert` (con `target`, `strict`), `#bc_cert`, `#bc_auto`.

**Certificados de matrices de Julia** (presentación del Teorema 5.2; el teorema habla de **la matriz**):

| grupo | matriz | conúcleo | ¿ligado a `BCModel` en Lean? |
|---|---|---|---|
| S₃ | 10×7 | ℤ/2 | sí (`thm52_S3_iso_BCModel`) |
| S₄ | 54×32 | (ℤ/2)³ | sí (`thm52_S4_iso_BCModel`) |
| C₂×S₃ | 59×42 | (ℤ/2)⁵×ℤ/4 | sí (`thm52_C2S3_iso_BCModel`) |
| A₅ | 45×26 | (ℤ/2)³ | sí (`thm52_A5_iso_BCModel`) |
| D₅ | 26×16 | (ℤ/2)² | sí (`thm52_D5_iso_BCModel`; tabla leída de `data/crossmore/`) |
| D₇ | 50×29 | (ℤ/2)²×ℤ/4 | sí (`thm52_D7_iso_BCModel`; ídem) |
| S₅ | 142×68 | (ℤ/2)⁶×ℤ/4 | **no** (solo la matriz) |
| S₆ | 591×259 | (ℤ/2)³¹×(ℤ/4)³×ℤ/8 | **no** (solo la matriz) |

Los «sí» son isomorfismos de grupos obtenidos porque los dos lados se calcularon por separado y dan el mismo grupo;
no hay un teorema general que conecte la matriz de Julia con `BCModel`.

**Capa 2: `BC₂(G)` desde la definición (modelo)**, `n = 2`:

| teorema | grupo | símbolos × filas del modelo |
|---|---|---|
| `BC2_S3` | ℤ/2 | 11 × 26 |
| `BC2_C2S3` | (ℤ/2)⁵×ℤ/4 | 68 × 163 |
| `BC2_S4` | (ℤ/2)³ | 107 × 542 |
| `BC2_A5` | (ℤ/2)³ | 209 × 2939 |
| `BC2_C3_generic` | ℤ | 5 símbolos |

Pruebas del modelo (no son enunciados sobre `BC_n(G)`): para C₃×C₃ y C₂×C₄ (`n = 2`, 64 y 68 símbolos) el kernel comprueba tabla de grupo,
conteo de caracteres, equivalencia de las dos descripciones de la condición de `Θ₂` y filas en rango (`SNFCert/BC/AuditC8.lean`, 22 nov).
No prueban el **signo** de `Θ₂` (no hay oráculo de Julia para esos dos grupos; ver `docs/reports/audit_2026_11_22.md`).

**Capa 3.**
* Definición abstracta `Sym`, `FreeSym`, `relBC` para todo `G` finito y todo `n` (`Roadmap/Thm52Sym/Rel/Conj.lean`).
* Lema de Weisner (`lemma_2_1`, `lemma_2_1'`), inversión de Möbius (`Psi_Phi`, `Phi_Psi`), `lemmaB`.
* **Teorema 5.2**: `theorem52 : FreeSym ⧸ relBC true ≃ₗ[ℤ] FreeSym ⧸ relBC false` (BC ≅ BC′), inducido por `Ψ`
  (`theorem52_mk`, `theorem52_symm_mk`).
* `BCprime_decomp`: descomposición de `BC′` por clases `[H, Y]` (**forma débil** de (5.2)).
* **Lema 5.1 y forma fuerte de (5.2)** (22 nov, `SNFCert/Roadmap/Lemma51*.lean`, solo axiomas estándar): `lemma51 : Blk n [H,Y] ≃ₗ[ℤ] B_n(H)/(C_{(H,Y)})`
  (para `H ≤ Y ≤ C_G(H)`, `H ≠ 1`), `BCprime_strong : BC′_n(G) ≃ ∏_{[H,Y]} B_n(H)/(C_{(H,Y)})` y `BC_strong : BC_n(G) ≃ ∏_{[H,Y]} B_n(H)/(C_{(H,Y)})`
  (producto sobre las clases que contienen símbolos, finito). **Con el `B_n(H)` operativo** (`RelB`: (V), (D), (B) para entradas no nulas; la prueba del Lema 5.1 y
  `bn_quotient` de Julia, no el (B) impreso del paper: informe R4 E1–E2). Esa elección fue **aprobada por el estudiante el 22 nov 2026** (packet R154, R155 y R156); contrastada con KPT [7]: coincide con su subsistema `k = 2`; las relaciones `k ≥ 3` de KPT para `B_n` quedan sin comparar.
* Dualidad de Pontryagin para «β genera H^∨»; completitud de caracteres (B3) y subgrupos (B4) del modelo.
* **Puente general** `bridge_general`: `FreeSym G n ⧸ relBC true ≃+ BCModel n E` para todo `GroupEnum E` y todo `n`;
  `bridge_general_prime`, `abstract_of_model`, `BCModel_enum_independent`.
* Corolarios abstractos (`SNFCert/AbstractExamples.lean`, `BridgeGeneral.lean`): `BC2_S3_abstract_general`,
  `BC2_S4_abstract`, `BC2_C2S3_abstract`, `BC2_A5_abstract` y sus versiones `BCprime2_*`.
* `DpCerts`: la fórmula de §6.2 para `p ∈ {5,7,11,13,17,19,23,29,31}`, **solo para la presentación `Q_p`**
  (no para `BC₂(D_p)`), y `Q5_iso_D5`.
* Modular (`SNFCert/Modular/`, material de investigación): formato de certificados, criterio de Norton, instancias
  `(2,2,2)` y `(3,2,2)`.

## 4. Qué NO está probado

1. Que la definición abstracta de Lean (`Sym`, `relBC`, `theta`) es la del artículo: es lectura humana (`REVIEW:`).
   **Revisión guiada del estudiante, terminada el 2 dic 2026** (`docs/reports/guided_statement_review_2026_11_11.md`, rama `codex/review-statements-2026-11-11`; veredicto por entrada, con alcance y fecha, en `docs/guide/research/review_packet.md`):
   las **160 entradas numeradas** del packet y las **14 filas** de su Apéndice A llevan la aprobación escrita del estudiante sobre la **descripción matemática** de cada enunciado o definición:
   11 nov, los símbolos del modelo (M1); 16 nov, la relación (B2) con (4.1) y `Θ₂` (M3) y el cociente `ℤᴺ/rowSpan` (M4); 22 nov, el `B_n(H)` operativo, `(C_{(H,Y)})` y `B_n(H)/(C_{(H,Y)})` (R154–R156);
   28 nov, dejar `n = 0` fuera y mantener `strict`; y el 2 dic todo lo demás: (C) y (V) (M2), los enumeradores (M5), la definición abstracta (M6, M7), el diccionario modelo ↔ abstracto (M8),
   los lemas que igualan (4.2) con `relB2` (M9), el enunciado del puente general (M10), `Certificate.sound` y los tipos de certificado (M11), los comandos y el grupo desde una tabla (M12–M14),
   la completitud de caracteres y subgrupos (M15), el Lema 5.1 completo, las entradas agrupadas por archivo (lectura declarativa, lemas de `#snf_cert`, Pontryagin, puentes de (C), (V), (4.1), `Ψ`/`Φ`, ejemplos concretos de S₃, S₄, C₂×S₃, A₅, D₅, D₇),
   la presentación `Q_p` de la fórmula de `D_p` y la parte modular.
   **Lo que esas aprobaciones NO son:** no son sobre las pruebas de Lean; no cubren la corrección del código del elaborador de los comandos ni de los archivos de datos; la parte de `Q_p` y la modular son material de investigación (la presentación `Q_p` viene de un informe teórico de IA sin revisar);
   y la `μ` de `Subgroup G` que usa `Phi` no está probada igual a la del artículo (la coincidencia sobre `[K,H]` no se formalizó). Cada bloque se aprobó tras una explicación guiada y, en varios, tras ejecutar las funciones del modelo sobre S₃ y C₃×C₃ o imprimir axiomas (registro en el archivo de revisión guiada).
2. **Ligar las matrices por bloques de Julia a `B_n(H)/C_{(H,Y)}`** (L12): el Lema 5.1 y la forma fuerte de (5.2) están probados en abstracto desde el 22 nov,
   pero no se ha dado, para ningún grupo, la identificación de las matrices de Julia (clases `[H,Y]`, estabilizadores y su acción sobre `Ĥ`) con `BnQuot`.
   Por eso S₅ y S₆ siguen siendo solo teoremas sobre matrices de Julia.
3. La fórmula de `D_p` para todo `p` y para `BC₂(D_p)`; el resto de la tabla del §6; Prop. 6.2, (6.1), la estructura
   de anillo.
4. `n = 0` (excluido por decisión del estudiante, 28 nov 2026) y el sector trivial de 2024 (§1).
5. Independencia de la **matriz** o del certificado respecto del orden de enumeración (solo del grupo).
6. Unicidad de los factores invariantes (con `strict` se prueba la cadena de divisibilidad, no la unicidad). **Decisión del estudiante, 28 nov 2026:** se mantiene `strict` como está y se declara la diferencia: Lean garantiza `Coker A ≃ ℤ^r × Π ℤ/dᵢ` con `d₀ ∣ d₁ ∣ …`, pero no que esa lista sea *la* forma normal de Smith canónica (otra lista con la misma cadena no queda excluida por el teorema).
7. Para un grupo leído de un archivo (`#bc_cert`, `#bc_auto`): que la tabla es la del grupo que el usuario quiere.
\1\n9. Si las relaciones con `k ≥ 3` de Kontsevich–Pestun–Tschinkel [7] cambian `B_n(H)` (el `B_n(H)` operativo coincide con su caso `k = 2`, derivado a mano), y qué significa el (B) literal de §3 del artículo (pregunta a los autores, sin respuesta).

Idea guardada para atacar 2 sin el Lema 5.1: OQ-A11 en `docs/guide/research/open_questions.md`.

## 5. Evidencia que no es prueba

* Tres implementaciones independientes de la definición directa coinciden: Julia (`bc_direct`), el modelo de Lean y
  `scripts/bc_direct_indep.py` (tercer oráculo; 23 de 23 valores, hasta A₆; 11 casos en el CI).
* Auditorías: C5, C8, C10 (sesiones de Claude distintas), dos de GPT/Codex (nov. 4–5), revisión de Claude y auditoría
  de Codex del 10–11 nov (`docs/reports/review_2026_11/`).

## 6. Comprobaciones

* `lake build` (≈ 2 min en caliente; en frío, medido el 2 dic 2026 en el Mac del estudiante desde un clon limpio de `master` `b8e5b8f` (sin `.lake`): caché de Mathlib 46 s y `lake build` 2046 s (≈ 34 min, 9253 trabajos, con swap en uso), seguido de `lake env lean SNFCert/Axioms.lean` sin errores; una medición anterior en una máquina en la nube de 4 núcleos dio ≈ 6 min). `bash scripts/ci.sh`: **14 gates** (build, tokens prohibidos,
  axiomas, suites de Python, capas, cobertura del packet REVIEW, tercer oráculo, dependencias de datos, tests de
  caché de `#bc_auto`, test de axiomas de `target`, test de kernel desactivado, proyecto downstream, test negativo
  del gate downstream, test de recompilación por archivos de datos).
* 2 dic 2026, en la máquina del estudiante, sobre `master` `a6182d0` (con la máquina libre): `bash scripts/ci.sh` termina con **ALL GATES PASSED (14 de 14)** en 332 s en total: `lake build` con éxito (9070 trabajos, 199 s; recompiló los módulos afectados por las ediciones de comentarios y reutilizó el resto de la caché, así que **no** es una compilación en frío), gate de axiomas 248 declaraciones (236 con exactamente los tres axiomas estándar, 12 con un subconjunto), y los otros 12 gates (palabras prohibidas, suites de Python, capas, cobertura del packet, tercer oráculo, dependencias de datos, `bc_auto`, `target-axiom`, `kernel-off`, proyecto downstream y su prueba negativa, reconstrucción por datos).
  Antes, el mismo día, sobre las fuentes anteriores (`4e4174f`): `lake build` con éxito y `lake env lean SNFCert/Axioms.lean` (28 s), y una primera CI de 14 de 14. **Compilación en frío**: medido el 2 dic 2026 en el Mac del estudiante desde un clon limpio de `master` `b8e5b8f` (sin `.lake`): caché de Mathlib 46 s y `lake build` 2046 s (≈ 34 min, 9253 trabajos, con swap en uso), seguido de `lake env lean SNFCert/Axioms.lean` sin errores. `SNFCert/Axioms.lean` imprime 59 líneas `depends on axioms`: 53 con exactamente `propext, Classical.choice, Quot.sound` y 6 solo con `propext` (pruebas negativas de certificados corruptos y un lema de etapa), ninguna con `sorryAx` ni `Lean.ofReduceBool`.
* Toolchain: Lean `v4.35.0`, Mathlib `v4.35.0`.
* Julia: `JuanCaGC/combinatorial-burnside-groups`; `main` de origen en `b13a14c` (17 nov: aritmética exacta en `cokernel_group`, corrección M2 en
  `bc/REPORT.md`, registros crudos de agentes fuera del árbol). Los certificados de `certs/` se generaron con `055d1b5`; el grupo que
  presentan no depende de las mejoras posteriores. Medidas de comportamiento numérico: `docs/reports/numerical_analysis_julia_snf.md`.

## 7. Vocabulario fijo

| usar | no usar |
|---|---|
| «modelo» / `BCModel` | «la definición» a secas cuando se habla del código ejecutable |
| «definición abstracta» / `FreeSym ⧸ relBC true` | «R7» sin explicar (es el nombre de una tarea) |
| «certificado de la matriz de Julia» | «`BC₂(S₅)` probado» |
| «Teorema 5.2 (BC ≅ BC′)» y «Lema 5.1 y forma fuerte de (5.2) en abstracto» | «Teorema 5.2 completo» sin aclarar que las matrices de Julia no están ligadas a los bloques `B_n(H)/(C_{(H,Y)})` (L12) |
| «probado desde el modelo» + «transferido a la definición abstracta» | «probado desde el artículo» |
