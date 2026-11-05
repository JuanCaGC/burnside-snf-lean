# Guion: progress check (25 nov 2026, 10 min) y write-up (9 dic 2026, 3 páginas)

Principio: **solo se afirma lo que está probado en Lean (y compilado por ti), o computado con el comando a la mano, y se dice cuál de las dos es.**
Cada viñeta lleva el id de `results_table.md` (`RT-A1`, `RT-B3`, …) o de `open_questions.md` (`OQ-A1`, …) para que puedas abrir la fuente si te preguntan.
Todo lo "PROVED-Lean" depende de que corras tú `lake build` antes (ver §0): yo no pude en esta sesión.

Qué lleva IA (regla del curso y de `CLAUDE.md`): **todas** las pruebas en Lean, los exportadores, los modelos y estos guiones los escribió IA a partir de tus enunciados;
tú respondes por los *enunciados* y debes poder explicar cada paso. Dilo tú primero, no esperes a que te lo pregunten.

---

## 0. Lista de comprobación antes del 25 nov

| fecha límite | qué | por qué | ref. |
|---|---|---|---|
| 12 nov | `bash scripts/cloud_bootstrap.sh && lake build` (módulos pesados de uno en uno si falla por memoria); `lake env lean SNFCert/Axioms.lean`; guarda tiempos de **tu** máquina | todo "PROVED-Lean" de la charla depende de esto; solo así puedes decir "los axiomas son `propext, Classical.choice, Quot.sound`" | OQ-A2 |
| 15 nov | Leer los `REVIEW:` de `Model.lean`, `Char.lean`, `Group.lean` con la lista de C8 §8.5 y marcar cuáles aprobaste; decidir D1–D5 (`docs/PLAN.md` §6) | "statements míos" es lo que pidió el profesor | OQ-A1 |
| 18 nov | Correr en vivo, una vez, cada comando de la sección 3 (demo) y anotar cuánto tarda en tu máquina | no leer números de otra máquina | – |
| 20 nov | Elegir qué entra de §1 (no todo cabe en 10 min) y ensayar cronometrado dos veces | – | – |
| 22 nov | Reunirte con el profesor con las preguntas de `open_questions.md` §A (la de (4.3) y la de `B_n`) y §C.4 | si te dice que la dirección modular es la prioridad, se reordena la charla (ver §1, diapositiva 9) | C.4 |

---

## 1. Charla de 10 minutos (9 diapositivas + 1 de reserva)

Suma de los tiempos de la tabla ≈ 9.5 min; las diapositivas 8–9 son "recortables" si vas justo; preguntas fuera del reloj.

| # | min | contenido | qué estado de las afirmaciones | si preguntan |
|---|---|---|---|---|
| 1 | 0:45 | **Problema.** Grupo de Burnside combinatorial `BC_n(G)` [PDF §4]: generadores = símbolos `(H,Y,β)`, relaciones (C),(V),(B2). Ejemplo en la pizarra: `G=S₃`, `n=2`: 11 símbolos → matriz de relaciones 26×11 en Lean (10×7 en la ruta del Teorema 5.2) → `BC₂(S₃)=ℤ/2` | definiciones = [PDF]; los 11 símbolos = oráculo de Julia y Lean (RT-C4, V7) | `docs/paper_notes/08_ejemplo_paso_a_paso.md` (ejemplo completo a mano) |
| 2 | 0:45 | **Idea**: un grupo abeliano finitamente presentado es el cokernel de una matriz entera; la forma normal de Smith lo lee. **"Julia busca, Lean certifica"**: el SNF lo calcula software no confiable; Lean solo comprueba `U·A·V=D` y que `U`,`V` son unimodulares | arquitectura = `CLAUDE.md`, `NOTES.md` | ¿por qué no calcular SNF en Lean? → verificar es mucho más barato que calcular; Mathlib solo tiene SNF existencial (`docs/related_work.md` §2) |
| 3 | 1:30 | **Teoremas 1 y 2 en Lean**: `U A V = D` con `U,V` unimodulares ⇒ `ℤⁿ/rowspan A ≃ Π ℤ/\|dⱼ\|` ⇒ `ℤ^{libre} × Π ℤ/dᵢ`. Esquema en 5 pasos (`NOTES.md` "Proof sketches"): (a) P unimodular no cambia el rowspan, (b) `rowSpan(B·Q)` = imagen, (c) `x↦xV` automorfismo, (d) rowspan de diagonal = producto de `(dⱼ)`, (e) `quotientPi` + `Int.quotientSpanEquivZMod`. **Detalle importante**: unimodular se certifica con `U·Uinv=1`, no con `det` | RT-A1, RT-A2: PROVED-Lean. C5 auditó que el enunciado dice lo que dice (RT-A1) | ¿por qué inversas por un lado? `det U · det Uinv = 1`. ¿rectangular y de rango deficiente? `diagEntry` rellena con 0 ⇒ generador libre; `NegativeTests` lo prueba (RT-A5) |
| 4 | 1:00 | **El verificador**: `Certificate.check` y `Certificate.sound`; versión **dispersa** (`T=U·A`, listas de pares) | RT-A3, RT-A4: PROVED-Lean. Tiempos de C1: S₄ 0.4 s, S₆ (591×259) 11.6 s vs denso ≈34 s / inviable (RT-A7, MEASURED en el contenedor, **re-mídelos tú**). Pruebas negativas: un dato corrompido ⇒ `check = false` (RT-A5) | ¿por qué `decide +kernel` y no `native_decide`? → regla 1 de `CLAUDE.md`: `native_decide` añade un axioma |
| 5 | 1:15 | **Resultados con certificados reales** (tabla RT-B1 a RT-B8: S₃, S₄, C₂×S₃, A₅, D₅, D₇, S₅, S₆ → los grupos) y comparación con el paper: coinciden en S₃…S₆, A₅ (RT-D2 a RT-D5, V3–V4). **Qué NO dice**: son teoremas sobre *la matriz*; que esa matriz sea `BC_n(G)` es la capa 2 | PROVED-Lean (enunciados sobre `toMat … A`); valores del paper [PDF], re-calculados por mí con `bc52.py` (V3–V5) y con un chequeo propio de los certificados (V9) | el incidente S₆-en-vez-de-C₂×S₃ (`NOTES.md`): Julia lo detectó por aserción; Lean no podía |
| 6 | 1:45 | **Cerrar el hueco: `BC_n(G)` dentro de Lean.** `BCModel n E` definido por `symbols`, `relC`, `relV`, `relB2` (con Θ₂) sobre un grupo de Mathlib; **teoremas `BC2_S3`, `BC2_C2S3`, `BC2_S4` desde la definición** (RT-C1 a RT-C3). Cómo: cómputo por etapas en el kernel + certificado disperso. C9: la limpieza de filas no cambia el retículo, relaciones declarativas, condición lateral de (B2) para todo grupo (RT-C6 a RT-C8) | PROVED-Lean. Lo que sigue siendo *código a leer*: la lista de símbolos (subgrupos, `Y`, caracteres) y la correspondencia spec = paper (RT-C9) | ¿cómo sabes que tu definición es la del paper? → leída contra [PDF §4] línea por línea (V1; R4 §6.3), incluido el signo `+Θ₂`; test diferencial contra el oráculo de Julia (V7) y tres implementaciones (Julia, Python, Lean) que coinciden |
| 7 | 1:00 | **Evidencia independiente** (no es prueba): auditorías C5 y C8 (sin bug de soundness; sin desacuerdo entre implementaciones; debilidad conocida: Θ₂ casi invisible en los cokernels de la tabla), 185 tests de `bc52.py` (V2), 63/63 acuerdos Teorema 5.2 ⇔ definición directa (RT-C14) | COMPUTED | hallazgo F1 del informe C8: `OQ-A4` |
| 8 | 0:45 | **Qué falta (honesto)** — ver §2.1: Teorema 5.2 solo parcialmente formalizado (Möbius/Weisner y casos S₃, S₄, C₂×S₃: RT-C10 a RT-C12); A₅/S₅/S₆ solo para la matriz de Julia; completitud de la enumeración de subgrupos; (4.3) | – | `open_questions.md` §A |
| 9 | 0:45 (opcional) | **Matemática alrededor**: la fórmula de `BC₂(D_p)` del paper está confirmada para 5≤p≤113 pero **no probada**; la Conjetura 4.2 *tal como está impresa* falla para `C₃`, `S₃` con los propios valores del paper [PDF p.8] (V10); `B_n((ℤ/2)^r)=0` para `n>r` probado a mano (RT-E2). **Dirección modular**: certificados de que `B_2(𝔽₂²), B_3(𝔽₂³), B_4(𝔽₂⁴)` son Steinberg mod 2 y `B_3(𝔽₃²), B_4(𝔽₃³) ≅ St⊗det` mod 3 (RT-G5, RT-G6, V8) | RT-F1, RT-F7, RT-E2: COMPUTED / PROVED-papel; RT-G*: COMPUTED (certificados Python; el criterio de Norton sí es teorema en Lean, RT-G4) | no afirmar nada sobre `p≥5` más allá de "falla Q1" (RT-G9) |
| (R) | – | Diapositiva de reserva: `hex` (C3): existe una biblioteca SNF no publicada con el mismo diseño; compila con nuestra toolchain y acepta nuestros certificados; la usamos solo como contraste | MEASURED (RT-H5) | `docs/related_work.md` |

### 1.1 Lo que NO debes decir (y por qué)

* "Lean verifica `BC_n(G)` para S₅/S₆/A₅." **No**: A5…S6 son solo teoremas sobre la matriz del Teorema 5.2 (RT-B4 a RT-B8). Desde la definición solo S₃, S₄, C₂×S₃ (RT-C1 a RT-C3).
* "Teorema 5.2 está formalizado." **No**: se formalizó Möbius/Weisner, y se prueba la isomorfía *como grupos abstractos* para tres grupos (RT-C10 a RT-C12); L3–L12 (≈1500–2000 líneas, estimación de R4) faltan.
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
| ¿Y la teoría de representaciones? | Exploración con certificados Python (+ Norton en Lean); resultados COMPUTED; pregunta abierta Q1 | `open_questions.md` §C |

---

## 2. Write-up final de 3 páginas (9 dic)

Los borradores existentes: `paper/writeup.tex` (C6: 10 págs., en inglés; **cortar, no añadir**) y `docs/reports/*`. El texto debe ser tuyo; abajo, la estructura y qué entra.

| § | páginas | contenido | de dónde | qué NO poner |
|---|---|---|---|---|
| Título + resumen | 0.15 | 3 frases: qué se verificó (cokernel + definición), con qué (Lean/Mathlib, certificados), qué queda abierto | – | "primera verificación formal de…" (no verificado) |
| 1 Problema | 0.4 | `BC_n(G)` [PDF §4] con (C),(V),(B2); ejemplo `BC₂(S₃)=ℤ/2`; por qué SNF; "Julia busca, Lean certifica" (diagrama de 4 cajas) | glosario §1–§2; `NOTES.md` | la geometría birracional más allá de una frase |
| 2 Teorema y verificador | 0.7 | Enunciados de Teoremas 1–2 y `Certificate.sound`; esquema en 5 pasos; por qué inversas por un lado; verificador disperso y una tabla de 3–4 tiempos (indicar máquina) | RT-A1 a RT-A4, RT-A7 | detalles de rendimiento (R1) |
| 3 Certificados y cierre del hueco | 0.9 | Tabla de RT-B1 a RT-B8 (una línea cada uno); `BCModel`, lista de definiciones `REVIEW:`; teoremas `BC2_S3/S4/C2S3`; pruebas diferenciales (oráculo, Python independiente); el incidente S₆ como motivación | RT-B, RT-C1 a RT-C8 | los 17 `\todo`, la tabla de etapas |
| 4 Confianza y límites | 0.5 | Dos capas (cokernel/certificado ✔; definición = paper: leída, no demostrable); lista corta de lo no probado (ver §2.1); papel de la IA | `docs/reports/C5`, `C7` "NOT proved", `C8` §8 | listas de 11 ítems: comprimir a 5 |
| 5 Contexto y trabajo futuro | 0.25 | `hex`, Isabelle, CoqEAL en 3 líneas; futuro: Teorema 5.2 en Lean (L3–L12), dirección modular | `related_work.md`; R4 §7; R6 | resultados de R3/R5 salvo 1 frase |
| Referencias | 0.1 | paper (arXiv:2112.12801), Mathlib, `hex`, Divasón–Thiemann (verificar la cita) | – | referencias "de memoria" sin comprobar (C6 las marca con `\todo`) |

Control: ≈ 3 páginas; si sobra espacio, la prioridad para añadir es la prueba de un paso (p. ej. por qué `rowSpan(P*B)=rowSpan B`), no más tablas.

### 2.1 Declaración de límites (borrador en inglés, para el §4 del write-up; edítala)

> *What is proved.* For each certificate in Table X, Lean checks `U A V = D`, `U Uinv = 1`, `V Vinv = 1` and `D` diagonal, and from this derives `Coker(A) ≅ ℤ^f × ⨁ ℤ/dᵢ` (Theorems 1–2, `Certificate.sound`). For `G ∈ {S₃, S₄, C₂×S₃}` and `n = 2`, `BC₂(G)` is the group `BCModel 2 E` defined in Lean from relations (C), (V), (B2), and its isomorphism type is proved in the kernel.
>
> *What is not proved.* (i) That `BCModel` is the group of the paper: the definition was read against §4 of arXiv:2112.12801 and tested against two independent implementations, but this is a human check. (ii) That the enumeration of subgroups and characters in the model is complete, and that the model does not depend on the order of the element list; both are validated against GAP-derived data and by an independent Python implementation, but not proved. (iii) That the matrices for A₅, D₅, D₇, S₅, S₆ present `BC₂(G)`: this requires Theorem 5.2 of the paper, which is only partly formalised (Möbius inversion, Weisner's lemma, and the cases S₃, S₄, C₂×S₃). (iv) Relation (4.3) of the paper (vanishing under partial sums) is not imposed in the model; it was observed not to change the relation lattice in the 25 cases tested.
>
> *Assistance.* The Lean proofs, exporters, scripts and first drafts of this document were produced by an AI assistant (Claude) from statements written and reviewed by the author; each statement is listed in Appendix X with the date it was reviewed.

(Adaptar: el "25 cases" es de R4 §5.2; "GAP-derived data" = oráculo de Julia/GAP, C2. Cambia "reviewed" por lo que realmente hayas revisado — `OQ-A1`.)

---

## 3. Demostraciones en vivo (opcionales; todas deterministas, ninguna necesita red)

Elige una y cronométrala en tu máquina antes. Tiempos entre paréntesis = los que midieron otras sesiones o yo en este contenedor (V*); **no los cites como tuyos**.

```bash
# (a) el teorema y la auditoría de axiomas (Lean; requiere `lake exe cache get` y `lake build` previos)
lake env lean SNFCert/Axioms.lean                      # lista #print axioms de todos los teoremas
# (b) BC_2(S_3) = Z/2 desde la definición (Lean, ≈ 20 s en el contenedor de C2)
lake env lean SNFCert/BC/BC2S3.lean
# (c) valores del paper en Python (sin Lean; < 1 s cada uno, V3–V5)
python3 -B scripts/bc52.py S6 2 3                      # (Z/2)^31 x (Z/4)^3 x Z/8 ; (Z/2)^5 x Z/4
# (d) un certificado re-chequeado con enteros de Python y SNF propio (sin Lean; < 1 s, V9)
python3 -B -I docs/guide/research/verify_certs.py certs/s6_n2.txt
# (e) suite de pruebas de bc52 (185 comprobaciones, ≈ 21 s, V2)
python3 -B -I scripts/test_bc52.py --all
```

Si solo puedes mostrar una cosa en Lean: (b) más `#print axioms SNFCert.BC.BC2_S3` (la última línea de `BC2S3.lean` ya lo imprime).
