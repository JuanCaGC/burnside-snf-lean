# Plan de los siguientes pasos (escrito el 5 nov 2026; **actualizado el 5–6 nov 2026 sobre `master` 103a96d**; progress check 25 nov, entrega final 9 dic)

Nota de estado (12 nov): manda [STATUS.md](../STATUS.md). Las fechas y decisiones originales se conservan;
las notas locales actualizan lo completado. El CI actual tiene 14 gates, no los 9 de la medición histórica citada abajo.

Etiquetas: **ESTIMADO** (mi estimación, no medida), **LEÍDO** (de un informe o archivo del repo, con su ruta), **TÚ** (decisión o trabajo de la estudiante),
**HECHO** (fusionado en `master`; el número de PR sale de `git log --merges`), **ABIERTO** (no hecho o no fusionado).
Un «HECHO» significa «fusionado y con informe»; lo que dice cada informe sobre `lake build` y axiomas es *de segunda mano* para este documento (lo único que se midió en conjunto es lo que anota `docs/design/project_map.md` §6: los 9 gates de `scripts/ci.sh` pasaron en `46d5d37`).
Regla de trabajo: tareas de ≤ 1 sesión (≈ 0.5–2 días de reloj), cada una con rama propia, informe en `docs/reports/<id>.md`,
`bash scripts/ci.sh` verde antes de fusionar. Sin crédito de nube: todo en sesiones locales.

**Resumen de la actualización (6 nov).** La pista B, que el 5 nov se planeaba terminar a finales de noviembre y «condicionalmente» (B6 general), **ya está fusionada**: B1–B4, B6a–B6c; el puente `bridge_general : (FreeSym G n ⧸ relBC true) ≃+ BCModel n E` vale para todo `GroupEnum` y todo `n` (`docs/reports/B6c_assembly.md`). La pista A (A2, A4, A5, A6, L6) también. Lo que falta es, sobre todo, **trabajo tuyo** (leer los `REVIEW:`, decidir D4, correr `lake build` en tu máquina, ensayar la charla) y algunas tareas opcionales. Las wave 1–4 del plan original ya no describen el trabajo pendiente (§5).

## 0. Restricciones que ordenan el plan
* El Mac tiene 24 GB: **máximo 2 sesiones pesadas de Lean a la vez** (A₅ llegó a 9–10 GB por proceso). Las tareas de documentación no cuentan.
* Calendario (hoy ≈ 5–6 nov): ≈ 19 días hasta el 25 nov, ≈ 33 hasta el 9 dic. Congelar código el **2 dic**; 3–8 dic solo write-up y ensayo de defensa.
* Lo que más fortalecía el paper y la defensa (completitud de subgrupos y caracteres, independencia del grupo respecto del orden, puente de `BCModel` con la definición abstracta) **ya está probado en general** (B3, B4, B6c). Lo que sigue abierto en esa línea es *leer* (tú): que la formalización R7 diga lo que dice el artículo (`docs/design/project_map.md` §2, primer punto).

## 1. Pista A — endurecer la biblioteca (tareas pequeñas, bajo riesgo)
| id | tarea | estado (6 nov) | evidencia |
|---|---|---|---|
| **L6** | `#snf_cert … target <matriz>` + modo `strict` | **HECHO** (PR #26) | `docs/reports/L6_target_matrix.md`; `TRUST.md` §3c |
| **A2** | `#bc_auto`: validar antes de publicar en la caché; *timeout* del oráculo | **HECHO** (PR #29) | `docs/reports/A2_cache_validate.md` |
| **A3** | `.cert`/`.group` como dependencias de Lake | **HECHO**: `input_file`/`input_dir` + `needs`; gates estático y de recompilación. Los consumidores externos deben declarar sus propios datos (`TRUST.md` §3d (iii)) | `docs/reports/A3_lake_deps.md` |
| **A4** | Proyecto consumidor externo (`experiments/downstream/`, `require` por ruta) | **HECHO** (PR #34), y arreglado por A6 (el gate ya no oculta un `lake build` fallido). `require` por URL de git: no probado | `docs/reports/A4_downstream.md` |
| **A5** | Casos frontera del formato y tabla «qué garantiza cada comando» | **HECHO** (PR #32) | `TRUST.md` §3d; `docs/reports/A5_format_edge.md` |
| **A6** (nueva) | Correcciones de la segunda auditoría Codex (timeout con *pipes*, gate downstream, axiomas en `target`, bytes publicados, mensajes de test, celdas de TRUST) | **HECHO** (PR #39) | `docs/reports/A6_audit2_fixes.md`; `docs/reports/GPT_audit_round2.md` |
| **F1, F4** | Empaquetado; `#bc_cert`/`#bc_auto` | **HECHO** (PR #23, #25) | `docs/reports/F1_packaging.md`, `F4_bc_cert_auto.md` |

## 2. Pista B — de «el modelo ejecutable» a «el grupo del artículo» (F6 troceado)
Detalle de origen: `docs/reports/R7_thm52_lean.md` §3, `docs/reports/R4_formal_roadmap.md` §7, `docs/reports/C9_bc_foundations.md` T4.

| id | tarea | estado (6 nov) | resultado (nombre Lean) | informe |
|---|---|---|---|---|
| **B1** | Dualidad de Pontryagin para `Sym.gen` | **HECHO** (PR #27) | `commonKernel_trivial_iff_closure_eq_top`, `gen_iff_closure_eq_top` (`Roadmap/Pontryagin.lean`) | `B1_pontryagin.md` |
| **B2** | Puente concreto S₃ | **HECHO** (PR #30) | `bridge_S3`, `BC2_S3_abstract` (`Roadmap/BridgeS3.lean`) | `B2_s3_bridge.md` |
| **B3** | Caracteres: `T.chars` completo | **HECHO** (PR #28) | `toCircle_surjective`, `chars_bridge` (`Roadmap/CharBridge.lean`) | `B3_char_bridge.md` |
| **B4** | Subgrupos: completitud de `T.subgroups` | **HECHO** (PR #33), en general; no hizo falta el plan B por grupo concreto | `subgroups_complete`, `mem_subgroups_iff` (`Roadmap/SubgroupBridge.lean`) | `B4_subgroups.md` |
| **B5** | Independencia del orden de enumeración | **HECHO solo como isomorfismo abstracto**: corolario de B6c, `BCModel_enum_independent`. **ABIERTO** (y no pretendido): que la matriz o el certificado exportado no dependan del orden | `Roadmap/BridgeGeneral.lean` | `B6c_assembly.md` («What the final theorem does NOT cover», punto 2) |
| **B6** | Puente `FreeSym ⧸ relBC true ≃ BCModel n E` | **HECHO en general** (no solo concreto): B6a símbolos (PR #35), B6b-1 (V),(4.1),(4.2) sin Θ₂ (PR #37), B6b-2 (C) y Θ₂ (PR #36), B6c ensamblaje (PR #38) | `symbolsEquiv`, `colEquiv`, `map_relBC_eq_rowSpan`, `abstractEquivGeneral`, **`bridge_general`**, `bridge_general_prime`, `abstract_of_model` | `B6a_symbols.md`, `B6b1_relations.md`, `B6b2_conj_theta.md`, `B6c_assembly.md` |
| **B7** (opc.) | L11 (Lema 5.1, `B_n(H)` operacional) y L12 (matriz de bloques de Julia) | **ABIERTO**: Lema 5.1 y forma fuerte de (5.2). (Hecho B7-cross: cruces concretos adicionales A₅/D₅/D₇ en `SNFCert/Thm52CrossMore.lean`; no resuelven el puente general de matrices) | – | – |

Lo que **no** cubre el puente (de `B6c_assembly.md` y `TRUST.md` §4 punto 3): (a) que R7 (`Thm52Sym/Rel/Conj.lean`, docstrings `REVIEW:`) lea bien el artículo; (b) `theorem52` es un enunciado de R7; (c) el teorema es sobre el tipo `G` de Lean del `GroupEnum` (para grupos de archivos externos no se comprueba que sea el grupo pretendido); (d) `n = 0` es cierto pero no es un enunciado sobre el artículo; (e) los certificados exportados (`Data/*.lean`, instancias `*_group`) se atan al modelo por sus propios chequeos por grupo, no por `bridge_general`; (f) la auditoría Codex sobre `fb24192` precedía B6a–B6c (hecho después: auditorías del 10–11 nov en `docs/reports/review_2026_11/`; no sustituyen la revisión del estudiante).

## 3. Pista C — teoría de representaciones modular (recomendación de tu asesor)
Sin cambios: **TÚ** pregunta al profesor qué espera exactamente (R8 §7 y `docs/guide/research/` tienen preguntas listas). Estado: R6 y R8 fusionados (PR #20), con Norton en matrices explícitas e instancias pequeñas `(2,2,2)`, `(3,2,2)` en el kernel; `(3,2,3)` (312×128) fue un resultado negativo por tamaño (`TRUST.md` §4 punto 5). Tareas candidatas solo si responde: **C-a** instancia `(3,2,3)` en Lean; **C-b** factores de composición con caracteres de Brauer para `(p,r,n)` pequeños; **C-c** nota de 2 páginas «qué se sabe y qué se certificó». No hay respuesta registrada en el repo.

## 4. Pista D — entregables (TÚ, con ayuda mía)
| id | tarea | quién | estado y fecha |
|---|---|---|---|
| D1 | Leer (4.2) del artículo contra `relB2` (`SNFCert/BC/Model.lean`) **y ahora también contra R7** (`Thm52Sym/Rel/Conj.lean`, `theta`), y firmar los `REVIEW:` | TÚ | **ABIERTO**, antes del 25 nov. El puente movió la lectura de `BCModel` a R7 pero no la elimina. (Hecho: packet en `docs/guide/research/review_packet.md` y gate `scripts/review_packet_check.py`; la firma del estudiante sigue pendiente) |
| D2 | Actualizar `paper/writeup.tex` | yo propongo borrador, TÚ reescribes | borrador actualizado a `master` `9d5124f` (PR #31) y de nuevo a `103a96d` (tarea Docs-B6, ver `docs/reports/docs_b6.md`); sigue **sin compilar** y en inglés. 25 nov primera versión tuya; 8 dic final |
| D3 | Guion del progress check + demo de 5 min (`#snf_cert`, `#bc_cert`, A₅, **y ahora `bridge_general`**) | TÚ; yo preparo el *script* | guion en `docs/guide/research/progress_check_outline.md` y kit `demo/README.md` (hecho); **ABIERTO** ensayo cronometrado, 22 nov |
| D4 | Decidir: repo público (hoy privado), nombre del paquete, `n = 0`, modo estricto Smith | TÚ | **ABIERTO**, 15 nov. Las decisiones siguen siendo tuyas; ver `docs/design/decisions.md` |
| D5 (nueva) | Correr `lake build` y `lake env lean SNFCert/Axioms.lean` **en tu máquina** y guardar tiempos | TÚ | **ABIERTO**, 12 nov (`progress_check_outline.md` §0). Hasta entonces «compila» es de segunda mano |

## 5. Calendario restante (reemplaza las «olas» del 5 nov)
Las olas 1–3 del plan original (L6, A2, B1–B4, A4, A5) y gran parte de la 4 (B6) **ya están fusionadas** en `master` el 6 nov.

| fechas | trabajo de Lean (≤ 2 sesiones pesadas) | tú |
|---|---|---|
| **6–12 nov** | A3 y packet hechos; auditorías del 10–11 nov disponibles en `docs/reports/review_2026_11/` | D5 (`lake build`, `Axioms.lean`); empezar D1 (leer `REVIEW:` de `Model.lean`, `Char.lean`, `Group.lean`, `Thm52*`) |
| **12–17 nov** | opcional: B7 (L11) si hay margen; nada obligatorio | D4 (15 nov); terminar D1; preguntar al profesor (pista C) |
| **17–24 nov** | congelar lo que entre al progress check; solo correcciones | elegir diapositivas, ensayar dos veces cronometrado (D3), probar en vivo cada comando de la demo en tu máquina (18 nov) |
| **25 nov** | **progress check**: S₃ de punta a punta (`BC2_S3` + `bridge_general` + `BC2_S3_abstract_general`) + puente general + A₅ (`BC2_A5`) + `#snf_cert … target` + huecos honestos | – |
| **25 nov–2 dic** | solo lo que el profesor pida; congelar código el **2 dic** | primera versión del write-up (tu texto) |
| **3–8 dic** | nada nuevo en Lean | write-up final, ensayo de defensa, `NOTES.md` cerrado; entrega 9 dic |

## 6. Riesgos y qué hacer si fallan
* **Lectura (D1) no hecha a tiempo**: es el riesgo principal ahora. Si no se alcanza a leer todo, decir exactamente qué `REVIEW:` leíste y cuáles no (`open_questions.md` OQ-A1); no decir «revisado» en general.
* **Nadie ha reconstruido todo en tu máquina**: hasta D5, las afirmaciones «compila, axiomas estándar» son de informes y del gate de CI de una sesión (`project_map.md` §6).
* **Memoria**: no lanzar una tercera sesión pesada. Si el Mac se satura, pausar las tareas opcionales.
* **Opcional B7** (auditorías posteriores ya disponibles): si al 17 nov no están encaminadas, no empezarlas; el progress check no las necesita.
* Toda afirmación de los informes de sesiones es *no verificada* hasta que se reconstruya y corra `scripts/ci.sh` en `master` en tu máquina. Las auditorías Codex son salidas de otra IA, sin verificar por nosotros.

## 7. Qué NO se hace (y se dice en el write-up)
Pipeline automático de Julia a gran escala (la F4 genérica llega a orden ≈ 12; A₅ va por la ruta especializada de R9; S₅/S₆ solo tienen certificados de matrices de Julia); P3 «completa» (B7: Lema 5.1 y forma fuerte de (5.2), abiertos); que R7 sea la definición del artículo (lectura tuya); independencia de la *matriz* respecto del orden de enumeración; convención gradada `n = 0` (fuera de alcance documentado: `n ≥ 1`).
