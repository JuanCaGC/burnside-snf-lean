# Guion: progress check (25 nov 2026, 10 min) y write-up (9 dic 2026, 3 páginas)

> **Estado (2 dic 2026): documento histórico.** La hoja canónica es [`docs/STATUS.md`](../../STATUS.md). Este archivo se escribió el 5–6 nov y se tocó por última vez el 12 nov: **no recoge el Lema 5.1 y la forma fuerte de (5.2) (22 nov) ni las decisiones del 22–28 nov** (`B_n(H)` operativo, `n = 0`, `strict`) y conserva filas históricas; si dice otra cosa, vale STATUS.

**Actualización 22 nov 2026 (rama `claude/integration-2026-11-22`; escrita por Claude, IA).** Lo que cambió desde el 12 nov y cómo afecta a la charla:

* **Revisión de enunciados (tuya, con asistencia de Codex):** hay constancia escrita de tres aprobaciones con fecha: descripción matemática de los símbolos (11 nov), de (B2) con `Θ₂` (16 nov) y del cociente `ℤᴺ/rowSpan` (16 nov); (C), (V), (4.1) las entendiste pero **no hay aprobación explícita registrada**. Registro: `docs/reports/guided_statement_review_2026_11_11.md`. En la diapositiva 9 («qué falta») di el estado real: *tres de los bloques de definición revisados; faltan (C)/(V)/(4.1) formales, los enumeradores, `Certificate.sound`, el puente y R7*. Esas aprobaciones son sobre descripciones matemáticas, no sobre las pruebas de Lean.
* **Ejemplos preparados y ejecutados** que sirven de pizarra: `docs/reports/guided_s3_n2_2026_11_16/README.md` (la matriz 26×11 de S₃ entera, con 11 símbolos y 26 filas: C=16, V=4, B2=6), `guided_bc_s3_2026_11_17/README.md` (la misma S₃ por bloques del Teorema 5.2: 10×7) y `guided_matrix_growth_2026_11_17/README.md` (tamaño de `A` al crecer `n` y `|G|`). Para la diapositiva 1 usa el primero.
* **Julia:** `main` del repositorio público ya contiene la aritmética exacta y la limpieza (17 nov). Para una pregunta de «¿y si Julia se equivoca?»: medida del comportamiento numérico (`docs/reports/numerical_analysis_julia_snf.md`: sin desbordamientos en 42 llamadas, comprobación módulo `p` 20 de 20) y que la ruta con certificado cubre las 8 matrices del Teorema 5.2.
* **Lema 5.1 en Lean (22 nov, nuevo, sin revisar por ti ni por otra IA):** `lemma51`, `BCprime_strong`, `BC_strong` (`SNFCert/Roadmap/Lemma51*.lean`; informe `docs/reports/lemma51_plan.md`). Solo axiomas estándar y CI 14/14, con la lectura operativa de `B_n(H)` (`RelB`, packet R154) que aprobaste el 22 nov (frente al (B) impreso; coincide con el subsistema `k = 2` de KPT; las relaciones `k ≥ 3` de KPT quedan sin comparar). No lo presentes como «Teorema 5.2 completo»: sigue sin estar ligado a las matrices de Julia (L12). Para la diapositiva 9 («qué falta») sustituye «Lema 5.1 y forma fuerte de (5.2): no iniciado» por «probado en abstracto; falta ligarlo a las matrices de Julia».
* **Pruebas nuevas:** C₃×C₃ y C₂×C₄ (`n=2`) en `SNFCert/BC/AuditC8.lean` (hallazgo F1 de C8). No prueban el signo de `Θ₂`; no digas «Θ₂ está validado» para esos grupos.
* **Checklist redatado (hoy es 22 nov; quedan 3 días):**

| día | qué | ref. |
|---|---|---|
| dom 22 nov | `lake build` y `lake env lean SNFCert/Axioms.lean` **en tu máquina** sobre `claude/integration-2026-11-22`; anota tiempos | OQ-A2 |
| dom 22 – lun 23 | Responder (sí/no/matiz) por escrito a la aprobación de (C), (V), (4.1) y decidir qué más cubres antes del 25 (`Certificate.sound`: ya lo entendiste en el intercambio 22–24) | OQ-A1 |
| lun 23 nov | Ensayo cronometrado #1 con `demo/run_all.sh` (re-medir tiempos en tu Mac); decidir qué diapositivas recortas | D3 |
| mar 24 nov | Ensayo #2; repasar `docs/guide/research/defensa_preguntas.md` P4–P9; leer lo que dices sobre IA en voz alta (regla del curso) | – |
| mié 25 nov | Progress check | – |

Principio: **solo se afirma lo que está probado en Lean (y compilado por ti), o computado con el comando a la mano, y se dice cuál de las dos es.**
Cada viñeta lleva el id de `results_table.md` (`RT-A1`, `RT-B3`, …) o de `open_questions.md` (`OQ-A1`, …) para que puedas abrir la fuente si te preguntan.
Todo lo "PROVED-Lean" depende de que corras tú `lake build` antes (ver §0): yo no pude en esta sesión.
**Actualización D2 (5 nov 2026, `master` `9d5124f`):** diapositivas y demo reordenadas para incluir L6, A2, F4, R9/A5, R7, B1, B2, B3 y la auditoría GPT. No se corrió Lean ni LaTeX al editar; los nombres de Lean se comprobaron con `grep` (V16 de `results_table.md`).

**Actualización Docs-B6 (5–6 nov 2026, `master` `103a96d`):** el puente general `bridge_general` (B1, B3, B4, B6a–B6c), A2/A4/A5/A6 y la segunda auditoría Codex ya están en `master`; la diapositiva 7 pasa de «S₃ de punta a punta» a «puente general + S₃ como caso particular», la 9 se reescribe (qué falta ahora) y la sección 1.1 se corrige. Fechas: hoy ≈ 5–6 nov; congelar código el 2 dic. No corrí Lean ni LaTeX; los nombres de Lean se comprobaron con `grep`/`scripts/check_tex_names.py` (V17 de `results_table.md`).

Qué lleva IA (regla del curso y de `CLAUDE.md`): **todas** las pruebas en Lean, los exportadores, los modelos y estos guiones los escribió IA a partir de tus enunciados;
tú respondes por los *enunciados* y debes poder explicar cada paso. Dilo tú primero, no esperes a que te lo pregunten.

---

## 0. Lista de comprobación antes del 25 nov

| fecha límite | qué | por qué | ref. |
|---|---|---|---|
| 12 nov | `bash scripts/cloud_bootstrap.sh && lake build` (módulos pesados de uno en uno si falla por memoria); `lake env lean SNFCert/Axioms.lean`; guarda tiempos de **tu** máquina | todo "PROVED-Lean" de la charla depende de esto; solo así puedes decir "los axiomas son `propext, Classical.choice, Quot.sound`" | OQ-A2 |
| 15 nov | Leer los `REVIEW:` de `Model.lean`, `Char.lean`, `Group.lean` con la lista de C8 §8.5 y marcar cuáles aprobaste; decidir D1–D5 (`docs/PLAN.md` §6) | "statements míos" es lo que pidió el profesor | OQ-A1 |
| 12 nov | Además: `lake env lean SNFCert/Roadmap/BridgeGeneral.lean` (imprime los axiomas de `bridge_general` al final del archivo, según `B6c_assembly.md`) | el centro de la charla ahora es este teorema; solo tu máquina puede decir «compila» | OQ-A2 |
| 15 nov | Leer los `REVIEW:` de `Thm52Sym.lean`, `Thm52Rel.lean`, `Thm52Conj.lean` (R7) además de los de `BC/` | tras `bridge_general` la lectura se desplaza a R7: es lo que queda de «statements míos» | OQ-A1 |
| 18 nov | Correr en vivo, una vez, cada comando de la sección 3 (demo) y anotar cuánto tarda en tu máquina | no leer números de otra máquina | – |
| 20 nov | Elegir qué entra de §1 (no todo cabe en 10 min) y ensayar cronometrado dos veces | – | – |
| 22 nov | Reunirte con el profesor con las preguntas de `open_questions.md` §A (la de (4.3) y la de `B_n`) y §C.4 | si te dice que la dirección modular es la prioridad, se reordena la charla (ver §1, diapositiva 9) | C.4 |

---

## 1. Charla de 10 minutos (9 diapositivas + 1 opcional + 1 de reserva)

Suma de los tiempos de la tabla ≈ 9:45 con la opcional (9:15 sin ella); las diapositivas 8–9 (y la opcional) son "recortables" si vas justo; preguntas fuera del reloj.
Cambios respecto a la versión del 5 nov por la mañana (D2): la 7 incluye el puente general (Docs-B6); el verificador y los comandos van juntos (4); la antigua 5 se acorta; A₅, F4 y C9 entran en 6; la teoría abstracta (R7/B1/B3/B2) es la 7 nueva; las auditorías se juntan en la 8; lo modular baja a opcional.

| # | min | contenido | qué estado de las afirmaciones | si preguntan |
|---|---|---|---|---|
| 1 | 0:45 | **Problema.** Grupo de Burnside combinatorial `BC_n(G)` [PDF §4]: generadores = símbolos `(H,Y,β)`, relaciones (C),(V),(B2). Ejemplo en la pizarra: `G=S₃`, `n=2`: 11 símbolos → matriz de relaciones **26×11 en Lean** (24×11 en `bc_direct` de Julia, 10×7 en la ruta del Teorema 5.2: tres matrices distintas, el mismo grupo) → `BC₂(S₃)=ℤ/2` | definiciones = [PDF]; los 11 símbolos = oráculo de Julia y Lean (RT-C4, V7) | `docs/paper_notes/08_ejemplo_paso_a_paso.md`; defensa P6 |
| 2 | 0:30 | **Idea y arquitectura.** Un grupo abeliano finitamente presentado es el cokernel de una matriz entera; la forma normal de Smith lo lee. **"Julia busca, Lean certifica"**: el SNF lo calcula software no confiable; Lean solo comprueba `U·A·V=D` y `U·Uinv=1`, `V·Vinv=1` | arquitectura = `CLAUDE.md`, `TRUST.md` | ¿por qué no calcular SNF en Lean? → verificar es mucho más barato; Mathlib solo tiene SNF existencial (`docs/related_work.md` §2) |
| 3 | 1:15 | **Teoremas 1 y 2 en Lean**: `U A V = D` con `U,V` unimodulares ⇒ `ℤⁿ/rowspan A ≃ Π ℤ/\|dⱼ\|` ⇒ `ℤ^{libre} × Π ℤ/dᵢ`. Esquema en 5 pasos (`NOTES.md` "Proof sketches"): (a) P unimodular no cambia el rowspan, (b) `rowSpan(B·Q)` = imagen, (c) `x↦xV` automorfismo, (d) rowspan de diagonal = producto de `(dⱼ)`, (e) `quotientPi` + `Int.quotientSpanEquivZMod`. **Detalle importante**: unimodular se certifica con `U·Uinv=1`, no con `det` | RT-A1, RT-A2: PROVED-Lean. C5 auditó que el enunciado dice lo que dice | ¿por qué inversas por un lado? `det U · det Uinv = 1`. ¿rectangular y de rango deficiente? `diagEntry` rellena con 0 ⇒ generador libre; `NegativeTests` lo prueba (RT-A5) |
| 4 | 1:15 | **El verificador y los comandos.** `Certificate.check`/`sound`; versión **dispersa** (`T=U·A`): S₆ 591×259 en 11.6 s. Comando `#snf_cert "f" as T`; **L6**: `#snf_cert "f" target M as T` hace que el teorema hable de **tu** matriz `M` (el kernel prueba `A_archivo = M`; un certificado válido de *otra* matriz se rechaza), y `strict` añade la cadena de divisibilidad (`SmithDiag`) | RT-A3, RT-A4, **RT-A10, RT-A11**: PROVED-Lean (enunciados) + tests `#guard_msgs`. Tiempos de C1 (RT-A7) y de L6 (S₄ con `target` ≈1.5 s kernel + ≈3 s elaborador) MEASURED en máquinas cargadas, **re-mídelos tú** | ¿por qué `decide +kernel` y no `native_decide`? → regla 1 de `CLAUDE.md`. ¿y si el productor miente? → la auditoría GPT encontró justo este hueco (la matriz la decidía el archivo) y L6 lo cierra; defensa P4–P5 |
| 5 | 0:45 | **Certificados reales** (tabla RT-B1 a RT-B8: S₃…S₆) y comparación con el paper (RT-D2 a RT-D5). **Qué NO dice**: son teoremas sobre *la matriz*; que esa matriz sea `BC_n(G)` es la capa 2. Una frase del incidente S₆-en-vez-de-C₂×S₃ (Julia lo detectó por aserción; Lean no podía) | PROVED-Lean (enunciados sobre `toMat … A`); valores del paper [PDF], recalculados con `bc52.py` (V3–V5) y `verify_certs.py` (V9) | `NOTES.md` (el incidente) |
| 6 | 1:45 | **Cerrar el hueco: `BC_n(G)` dentro de Lean.** `BCModel n E` definido por `symbols`, `relC`, `relV`, `relB2` (con Θ₂) sobre un grupo de Mathlib; **`BC2_S3`, `BC2_C2S3`, `BC2_S4` y ahora `BC2_A5` desde la definición** (RT-C1 a RT-C3, **RT-C16**; A₅ con la matriz propia 2939×209, no la 45×26 de Julia). Cómo: cómputo por etapas en el kernel + certificado disperso; R9 lo acelera con definiciones nuevas *probadas iguales* (el conjunto de filas, no la lista: `rows_mem`). C9: limpiar filas, forma declarativa y condición lateral de (B2) son teoremas (RT-C6 a RT-C8). **Comandos**: `#bc_cert`/`#bc_auto` (F4): el grupo viene de un archivo, el kernel *recalcula* `relationRows`, Julia/Python solo dan `U,V,D`; A2: caché validada | PROVED-Lean (RT-C1–C3, RT-C16: según informes, build parcial en R9; RT-C17 F4). Lo que sigue siendo *código a leer*: lista de símbolos y spec = paper (RT-C9). A₅: 791 CPU-s en 26 módulos (R9, MEASURED en máquina cargada) | ¿cómo sabes que tu definición es la del paper? → leída contra [PDF §4] (V1; auditoría GPT también), Θ₂ incluido; tests diferenciales (oráculo, Python independiente). ¿escala? → límite genérico de `#bc_cert` orden ≈12–16 (RT-C17); A₅ por etapas |
| 7 | 1:30 | **Teoría abstracta y puente general.** R7: Teorema 5.2 (primera mitad) para la definición *abstracta* (subgrupos de Mathlib, caracteres a `Circle`): `Ψ∘Φ=id`, `Lema B`, `theorem52`. B1: "β genera `H^∨`" ⇔ núcleo común trivial (Pontryagin). B3/B4: los caracteres y los subgrupos del modelo son *todos* los del grupo (`toCircle_surjective`, `subgroups_complete`). B6a–B6c: **`bridge_general : (FreeSym G n ⧸ relBC true) ≃+ BCModel n E`** para todo `GroupEnum` y todo `n` (cadena: símbolos `symbolsEquiv`, columnas `colEquiv`, relaciones (C),(V),(4.1),(4.2) con Θ₂, ensamblaje `map_relBC_eq_rowSpan`); corolarios: cualquier isomorfismo certificado del modelo pasa al `BC_n(G)` abstracto (`abstract_of_model`), y dos enumeraciones dan modelos isomorfos (`BCModel_enum_independent`). **S₃ de punta a punta** es el caso particular `BC2_S3_abstract_general` = ℤ/2 (antes B2 `bridge_S3`) | RT-I1 a RT-I4 y **RT-I7 a RT-I10**: PROVED-Lean según informes (cada tarea compiló sus archivos; yo comprobé que los nombres existen). Lo que **no** dice: R7 = artículo (lectura tuya), `theorem52` es de R7, el tipo `G` de Lean es el grupo pretendido, `n=0` no es sobre el artículo, los certificados exportados no se atan por este teorema, independencia del orden solo del *grupo* (`B6c_assembly.md`, «What the final theorem does NOT cover») | ¿qué significa «el modelo es el grupo del artículo»? → el modelo es isomorfo a la formalización R7 del artículo; que R7 diga lo que dice el artículo es una lectura (REVIEW), no un teorema. Defensa P9 |
| 8 | 0:45 | **Evidencia independiente y auditorías** (no es prueba): C5, C8 (Python independiente, 19 configuraciones; hallazgo F1: Θ₂ casi invisible), C10, y la **auditoría GPT/Codex** (otra IA): ningún camino a un enunciado falso en los verificadores; hallazgos: matriz decidida por el archivo (→L6), caché envenenada (→A2), `n=0` (`BC₀=ℤ` en el paper, `BCModel 0 E` trivial), `IsGroupTab` no es "un grupo con nombre". 185 tests de `bc52.py` (V2), 63/63 acuerdos Teorema 5.2 ⇔ definición directa (RT-C14) | COMPUTED / AUDIT (RT-H1, RT-H2, **RT-H7**); la auditoría GPT usa sus propias etiquetas y no la re-verificamos | `OQ-A4`; informes `GPT_audit_library.md` y `GPT_audit_round2.md`. Segunda ronda Codex (otra IA, sin re-verificar; revisó `fb24192`, **antes** del puente B6): sin ruptura de soundness; hallazgos sobre *timeout* con *pipes*, gate downstream, axiomas en `target`, caché; A6 los reprodujo y arregló (`A6_audit2_fixes.md`). **El puente B6 no tiene auditoría por otra IA** |
| 9 | 0:45 | **Qué falta (honesto)** — ver §2.1: lectura de R7 contra el artículo (tuya, D1); `theorem52` es de R7; que el tipo `G` de Lean sea el grupo pretendido (tablas de archivos externos); independencia de la *matriz* respecto del orden (solo el grupo está probado); L11/L12 (Lema 5.1, bloques de Julia: no iniciado); `n=0`; S₅, S₆ solo para la matriz de Julia, sin enlace con el modelo (D₅, D₇ y A₅ sí están ligados como isomorfismo de grupos, `thm52_*_iso_BCModel`, sin teorema general); escala (`#bc_cert` genérico hasta orden ≈ 12, A₅ por ruta especializada, S₅ no); A3 (Lake no ve los `.cert`) no fusionado; B6 sin auditoría independiente. Decisiones tuyas abiertas: repo público, `n=0`, modo estricto, pregunta al profesor (teoría modular) | – | `docs/design/project_map.md` §2; `TRUST.md` §4 |
| 10 | 0:30 (opcional) | **Matemática alrededor y dirección modular.** Fórmula de `BC₂(D_p)` confirmada 5≤p≤113 pero **no probada**; Conjetura 4.2 *tal como está impresa* falla para `C₃`, `S₃` con los valores del propio paper (V10). **Modular**: Norton en Lean sobre matrices (R8: `norton_mat`, instancias `(2,2,2)` y `(3,2,2)` en el kernel, RT-G11) y certificados Python de que `B_n` es Steinberg mod 2/3 (RT-G5, RT-G6) | RT-F1, RT-F7: COMPUTED; RT-G11: PROVED-Lean (instancias pequeñas) + COMPUTED; RT-G5–G6: COMPUTED | no afirmar nada sobre `p≥5` más allá de "falla Q1" (RT-G9) |
| (R) | – | Reserva: `hex` (C3): biblioteca SNF no publicada con el mismo diseño; compila con nuestra toolchain y acepta nuestros certificados; solo contraste | MEASURED (RT-H5) | `docs/related_work.md` |

### 1.1 Lo que NO debes decir (y por qué)

* "Lean verifica `BC_n(G)` para S₅/S₆." **No**: S₅ y S₆ son solo teoremas sobre la matriz del Teorema 5.2 (RT-B7, RT-B8); para D₅ y D₇ la matriz de Julia está además ligada al modelo como isomorfismo de grupos (`thm52_D5_iso_BCModel`, `thm52_D7_iso_BCModel`). Desde la definición: S₃, S₄, C₂×S₃ y **A₅** (RT-C1 a RT-C3, RT-C16). Y "desde la definición" significa `BCModel` (el modelo ejecutable); desde el 6 nov `bridge_general` lo ata a la formalización R7 del artículo, pero la lectura de R7 sigue siendo tuya (RT-C9, RT-I10).
* "Teorema 5.2 está formalizado." **Matiz**: la *primera mitad* (`BC ≃ BC′`) está en Lean para la **definición abstracta** (`theorem52`, RT-I1) y, desde B6c, el modelo es isomorfo a ella para todo `GroupEnum` y `n` (`bridge_general`, `bridge_general_prime`, RT-I10). Falta el Lema 5.1 (`B_n(H)`, L11) y la matriz de bloques de Julia (L12), así que decir "Teorema 5.2 ⇒ las matrices de Julia presentan `BC_n(G)`" **no** está probado en Lean (solo para S₃, S₄, C₂×S₃ hay un cruce abstracto, `Thm52Cross`).
* "Los caracteres/subgrupos del modelo son completos." **Sí, en general** (B3 `toCircle_surjective`, B4 `subgroups_complete`, RT-I3/RT-I7). Cuidado con la frase de más: el *conjunto de listas de índices* depende de la enumeración; lo independiente es el conjunto de subgrupos representados tras transportar índices (2.ª auditoría Codex, A6).
* "Lean prueba que `BC_n(G)` es independiente del orden." Solo el **grupo**, como isomorfismo abstracto (`BCModel_enum_independent`); no la matriz ni el certificado exportado.
* "El puente está auditado." B6a–B6c no tienen auditoría por otra IA; solo su informe y el gate de CI de una sesión.
* "`#snf_cert` prueba un teorema sobre tu matriz." Solo **con `target`** (L6). Sin `target` es la matriz del archivo.
* "`BC_0`": fuera de alcance (`n≥1`); el modelo da el grupo trivial donde el paper tiene `ℤ`.
* "La fórmula de `D_p` está probada / se refuta la Conjetura 4.2." **No**: la primera está reducida a S1–S5 (`OQ-B1`); la segunda: la lectura literal entera es falsa con valores que el propio paper imprime; la versión corregida es una conjetura nuestra (`OQ-B4`).
* "Los axiomas son estándar" **sin haber corrido tú `#print axioms`**.
* Cualquier tiempo de otra máquina como si fuera tuyo. C1/C7/R1 midieron en un contenedor de 4 núcleos, ≈3× más lento que tu Mac (C1 §2).
* "La IA lo demostró": las pruebas son de IA, los enunciados los revisas tú. Sé específico sobre *cuáles* revisaste (`OQ-A1`).
* Nada de la dirección modular como "resultado" más allá de lo marcado COMPUTED: es exploración (R6 se llama "prototype; exploratory").

### 1.2 Preguntas probables y respuesta corta

| pregunta | respuesta | dónde |
|---|---|---|
| ¿Qué asume Lean? | Kernel, Mathlib, los *enunciados* (`check`, `S3_group`, `BCModel`, `toMat`), y los 3 axiomas estándar. Los exportadores y Julia **no** se asumen: el kernel re-chequea todo | `NOTES.md` "Trust"; `SNFCert/Axioms.lean` |
| ¿Qué pasa si Julia se equivoca? | Un dato malo hace `check = false`; no se puede probar algo falso. Lo que Lean no ve es si la matriz es la correcta (capa 2) | RT-A3, RT-A5 |
| ¿Cómo sabes que la matriz de Julia es `BC_n(G)`? | Para S₃, S₄, C₂×S₃: no hace falta, Lean construye su propia matriz (RT-C1 a RT-C3) y además prueba que ambos grupos son isomorfos (RT-C10). Para el resto: paper + Julia + evidencia computacional | RT-C10, RT-C14 |
| ¿Qué es Θ₂ y por qué importa? | Término extra de (B2) [PDF (4.2)]; el Teorema 5.2 lo elimina vía Möbius. Si se pone mal, la matriz cambia pero casi ningún cokernel pequeño lo nota (informe C8, F1) | `OQ-A4` |
| ¿Por qué `H̄ = ker(b₁−b₂)` y la condición `bᵢ ∈ ⟨b₁−b₂⟩`? | Para caracteres de un grupo abeliano finito, `b\|_{ker δ}=0 ⇔ b∈⟨δ⟩` (dualidad). Probado en Lean para el modelo (`side_condition_iff`, RT-C8) | glosario §2 |
| ¿Qué es (V) exactamente? | Anula si dos *posiciones* tienen `bᵢ+bⱼ=0`; el §6.5 del paper obliga esa lectura (R4 E3) | glosario §2 |
| ¿Hay trabajo parecido? | `hex` (SNF verificada, no publicada, sin grupos de Burnside); Isabelle `Smith_Normal_Form`; CoqEAL; ninguno conecta con `BC_n(G)`. Lo original: puente grupo→matriz y cokernel rectangular con inversas por un lado | `docs/related_work.md` §4 |
| ¿Escala? | Disperso: S₆ en 12 s. Desde la definición: S₄ ≈ minutos con etapas; A₅ ≈ 1–1.5 h *estimado* (CONJETURA de R1); S₅ ≈ un día *estimado* | RT-A7, RT-A8, RT-H6 |
| ¿Por qué BC₂(S₃)=ℤ/2 y no ℤ? | Ver el cálculo a mano en `docs/paper_notes/08_ejemplo_paso_a_paso.md`; la matriz 26×11 de Lean tiene cokernel ℤ/2 (informe C2; V7 lo recalcula en Python) | RT-C1 |
| ¿Cuál es la contribución tuya? | Enunciados y revisión (`OQ-A1`), decisiones D1–D5, selección de los grupos y el análisis de confianza; Julia (`JuanCaGC/combinatorial-burnside-groups`) y las notas `docs/paper_notes/` son tuyos (con IA, etiquetado) | – |
| ¿Qué demostró la auditoría GPT? | Ningún camino a un enunciado falso en los verificadores; hallazgos de significado (la matriz la decide el archivo → L6; cadena de Smith → `strict`; caché envenenada → A2; `n=0`). Es otra IA con sus propias etiquetas; no la re-verificamos | `GPT_audit_library.md`; RT-H7 |
| ¿Qué es lo que cierra el puente S₃? | `bridge_S3`: los dos retículos de relaciones (abstracto y modelo) coinciden, 11 símbolos ↔ 11 columnas; solo S₃, `n=2` | RT-I4; B2 |
| ¿Qué dice exactamente `bridge_general`? | Para todo grupo finito dado por un `GroupEnum E` y todo `n`, `FreeSym G n ⧸ relBC true ≃+ BCModel n E`: el grupo abstracto de R7 (símbolos con subgrupos de Mathlib y caracteres a `Circle`; relaciones (C),(V),(4.1),(4.2) con Θ₂) es el cokernel de la matriz de relaciones que calcula el modelo. El isomorfismo lleva cada símbolo al vector de su pareja en el modelo | RT-I10; `B6c_assembly.md` |
| ¿Entonces ya no hay que confiar en `BCModel`? | Se desplaza la confianza: hay que leer R7 (`Thm52Sym/Rel/Conj.lean`) contra el artículo; `BCModel` queda probado equivalente a R7. No es un teorema sobre el artículo mismo | `TRUST.md` §4 gap 3 |
| ¿Y la teoría de representaciones? | Exploración con certificados Python (+ Norton en Lean); resultados COMPUTED; pregunta abierta Q1 | `open_questions.md` §C |

---

## 2. Write-up final de 3 páginas (9 dic)

Los borradores existentes: `paper/writeup.tex` (C6, actualizado por D2 a `master` `9d5124f` y por Docs-B6 a `103a96d`: ≈650 líneas de LaTeX, 23 `\todo`, **sin compilar** por falta de TeX; en inglés; **cortar, no añadir**: hoy supera las 10 páginas, y Docs-B6 le añadió texto) y `docs/reports/*`. Para 3 páginas la prioridad es: §1 problema, §2 teoremas, §3 trust (capas 1–2–3 en una tabla) y la lista corta de lo no probado. El texto debe ser tuyo; abajo, la estructura y qué entra.

| § | páginas | contenido | de dónde | qué NO poner |
|---|---|---|---|---|
| Título + resumen | 0.15 | 3 frases: qué se verificó (cokernel + definición), con qué (Lean/Mathlib, certificados), qué queda abierto | – | "primera verificación formal de…" (no verificado) |
| 1 Problema | 0.4 | `BC_n(G)` [PDF §4] con (C),(V),(B2); ejemplo `BC₂(S₃)=ℤ/2`; por qué SNF; "Julia busca, Lean certifica" (diagrama de 4 cajas) | glosario §1–§2; `NOTES.md` | la geometría birracional más allá de una frase |
| 2 Teorema y verificador | 0.7 | Enunciados de Teoremas 1–2 y `Certificate.sound`; esquema en 5 pasos; por qué inversas por un lado; verificador disperso y una tabla de 3–4 tiempos (indicar máquina) | RT-A1 a RT-A4, RT-A7 | detalles de rendimiento (R1) |
| 3 Certificados y cierre del hueco | 0.9 | Tabla de RT-B1 a RT-B8 (una línea cada uno); `BCModel`, lista de definiciones `REVIEW:`; teoremas `BC2_S3/S4/C2S3/A5`; comandos con `target` (una línea); puente S₃ (B2, una frase); pruebas diferenciales (oráculo, Python independiente); el incidente S₆ como motivación | RT-B, RT-C1 a RT-C8 | los 17 `\todo`, la tabla de etapas |
| 4 Confianza y límites | 0.5 | Dos capas (cokernel/certificado ✔; definición = paper: leída, no demostrable); lista corta de lo no probado (ver §2.1); papel de la IA | `docs/reports/C5`, `C7` "NOT proved", `C8` §8 | listas de 11 ítems: comprimir a 5 |
| 5 Contexto y trabajo futuro | 0.25 | `hex`, Isabelle, CoqEAL en 3 líneas; futuro: Teorema 5.2 en Lean (L3–L12), dirección modular | `related_work.md`; R4 §7; R6 | resultados de R3/R5 salvo 1 frase |
| Referencias | 0.1 | paper (arXiv:2112.12801), Mathlib, `hex`, Divasón–Thiemann (verificar la cita) | – | referencias "de memoria" sin comprobar (C6 las marca con `\todo`) |

Control: ≈ 3 páginas; si sobra espacio, la prioridad para añadir es la prueba de un paso (p. ej. por qué `rowSpan(P*B)=rowSpan B`), no más tablas.

### 2.1 Declaración de límites (borrador en inglés, para el §4 del write-up; edítala)

> *What is proved.* For each certificate in Table X, Lean checks `U A V = D`, `U Uinv = 1`, `V Vinv = 1` and `D` diagonal, and from this derives `Coker(A) ≅ ℤ^f × ⨁ ℤ/dᵢ` (Theorems 1–2, `Certificate.sound`). For `G ∈ {S₃, S₄, C₂×S₃, A₅}` and `n = 2`, `BC₂(G)` is the group `BCModel 2 E` defined in Lean from relations (C), (V), (B2), and its isomorphism type is proved in the kernel.
>
> *What is not proved.* (i) That `BCModel` is the group of the paper: the definition was read against §4 of arXiv:2112.12801 and tested against two independent implementations, but this is a human check. (ii) That the *matrix and certificate* do not depend on the order of the element list: the enumeration of subgroups and characters is proved complete and the group `BCModel n E` is proved independent of the enumeration up to isomorphism, but nothing is claimed about the particular matrix or Smith form. (iii) That Julia's Theorem-5.2 matrices for S₅, S₆ present `BC₂(G)`: this needs Lemma 5.1 and the block matrix, not formalised (the first half of Theorem 5.2, `BC ≃ BC′`, is; the cross-check with the model exists, as a group isomorphism computed on both sides, for S₃, S₄, C₂×S₃, A₅, D₅, D₇, with no general theorem behind it). (iv) That the abstract definition formalised in Lean (Mathlib subgroups, `Circle`-valued characters, for which Theorem 5.2 is proved) is the definition of the paper: `BCModel` is proved isomorphic to it for every enumerated finite group and every `n` (`bridge_general`), so the reading to be checked by hand is that of the abstract definition; `theorem52` is a statement of that formalisation. (v) Degree `n = 0`: the model gives the trivial group while the paper has `BC₀(G) = ℤ`; all results are for `n ≥ 1`. (vi) Relation (4.3) of the paper (vanishing under partial sums) is not imposed in the model; it was observed not to change the relation lattice in the 25 cases tested.
>
> *Assistance.* The Lean proofs, exporters, scripts and first drafts of this document were produced by an AI assistant (Claude) from statements written and reviewed by the author; each statement is listed in Appendix X with the date it was reviewed.

(Adaptar: el "25 cases" es de R4 §5.2; "GAP-derived data" = oráculo de Julia/GAP, C2. Cambia "reviewed" por lo que realmente hayas revisado — `OQ-A1`.)

---

## 3. Demostraciones en vivo (opcionales; todas deterministas, ninguna necesita red)

Elige una y cronométrala en tu máquina antes. Tiempos entre paréntesis = los que midieron otras sesiones o yo en este contenedor (V*); **no los cites como tuyos**.
**D2 no pudo correr ninguno de los comandos de Lean** (la tarea prohibía correr Lean); las líneas con `lake` están copiadas de los archivos de prueba que ya viven en el repositorio (`SNFCert/Cert/TestTarget.lean`, `SNFCert/Lib/TestBCCmd.lean`, `docs/guide/library/tutorial_U2.md`) y de los informes; compruébalas el 18 nov.

```bash
# (a) el teorema y la auditoría de axiomas (Lean; requiere `lake exe cache get` y `lake build` previos)
lake env lean SNFCert/Axioms.lean                      # lista #print axioms de todos los teoremas
# (b) BC_2(S_3) = Z/2 desde la definición (Lean, ≈ 20 s en el contenedor de C2)
lake env lean SNFCert/BC/BC2S3.lean
# (b') el puente S3 abstracto -> modelo (B2): imprime los axiomas de bridge_S3 al final (informe B2: ≈14 s CPU en máquina cargada)
lake env lean SNFCert/Roadmap/BridgeS3.lean
# (b'') BC_2(A5) desde la definición (R9: `lake build SNFCert.BC.BC2A5` ≈ 45 s con las etapas ya construidas; las etapas cuestan ≈ 800 CPU-s, no las reconstruyas en vivo)
lake build SNFCert.BC.BC2A5
# (b''') el puente general (B6c): el archivo termina con `#print axioms` de `bridge_general` y compañía (NO lo corrí; B6c informa «unos segundos» sobre sus dependencias, MEASURED por esa sesión)
lake env lean SNFCert/Roadmap/BridgeGeneral.lean
# (c) valores del paper en Python (sin Lean; < 1 s cada uno, V3–V5)
python3 -B scripts/bc52.py S6 2 3                      # (Z/2)^31 x (Z/4)^3 x Z/8 ; (Z/2)^5 x Z/4
# (d) un certificado re-chequeado con enteros de Python y SNF propio (sin Lean; < 1 s, V9)
python3 -B -I docs/guide/research/verify_certs.py certs/s6_n2.txt
# (e) suite de pruebas de bc52 (185 comprobaciones, ≈ 21 s, V2)
python3 -B -I scripts/test_bc52.py --all
```

**Los dos comandos nuevos, en vivo** (son las pruebas del repositorio; los mensajes `info:` salen pegados en los `#guard_msgs` de esos archivos, así que sabes qué esperar):

```bash
# (f) #snf_cert con `target` (L6): el teorema habla de TU matriz. Archivo de prueba: SNFCert/Cert/TestTarget.lean (≈ 6 s según L6)
lake env lean SNFCert/Cert/TestTarget.lean
# la línea clave del archivo (positiva) y su gemela negativa (certificado válido de otra matriz, rechazado con la primera entrada distinta):
#   #snf_cert "SNFCert/Cert/testdata/s3.txt" target (SparseMat.toMat 10 7 Data.Sparse.S3.A) as S3_t
#   -> info: #snf_cert: S3_t : 10×7, free rank 0, torsion [2] (matrix checked against the target)
# (g) #bc_cert y #bc_auto (F4): el grupo viene de un archivo, el kernel recalcula la matriz del modelo. Archivo de prueba: SNFCert/Lib/TestBCCmd.lean (≈ 11 s en `lake build` según F4)
lake env lean SNFCert/Lib/TestBCCmd.lean
#   #bc_cert group "tests/golden/S3.group" n 2 cert "tests/golden/S3.cert" as S3_cert
#   -> info: #bc_cert: S3_cert : BC_2(S3) ≃+ ℤ^0 × Π ℤ/dᵢ with d = [2]; A is 26×11 (certificate `tests/golden/S3.cert`, …)
#   #bc_auto group "tests/golden/S3.group" n 2 check as S3_auto      # `check`: no arranca ningún proceso, usa la caché de tests/golden/cache
# (h) un archivo propio de 6 líneas para mostrar en pantalla (créalo fuera de SNFCert/, p. ej. demo.lean; NO lo corrí):
#     import SNFCert.Cert.Cmd
#     import SNFCert.Data.Sparse.S3
#     open SNFCert SNFCert.Sparse
#     #snf_cert "SNFCert/Cert/testdata/s3.txt" target (SparseMat.toMat 10 7 Data.Sparse.S3.A) as S3_t
#     #check S3_t        -- el enunciado: Nonempty (Coker (SparseMat.toMat 10 7 …) ≃+ …)
#     #print axioms S3_t -- propext, Classical.choice, Quot.sound
lake env lean demo.lean
```

Si solo puedes mostrar una cosa en Lean: (b) más `#print axioms SNFCert.BC.BC2_S3` (la última línea de `BC2S3.lean` ya lo imprime); si quieres mostrar L6: (f) con el caso negativo (cambia una entrada del `target` y enseña el mensaje).
Orden recomendado de la demo de 5 minutos de `next_steps.md` (D3): (f) → (g) → (b'') → (b''') (el puente general, solo `#print axioms` y el enunciado de `bridge_general` en pantalla). Recordatorio: en esta sesión no se corrió ninguno de estos comandos.
