# Guía de matemática y resultados — panorama (≈2 páginas)

> **Estado vigente (12 nov 2026):** la hoja canónica es [`docs/STATUS.md`](../../STATUS.md). Este archivo se escribió antes (5–6 nov) y conserva filas históricas; si dice otra cosa, vale STATUS.

Para Juan Camilo, que defiende el proyecto en NYU Courant (progress check **25 nov 2026**, entrega **9 dic 2026**) y además explora la dirección de teoría de
representaciones modulares. Estado del repo: `master` @ `8321a1f` (2026-11-05). Escrita por una sesión de IA; todo lo que afirma lleva su fuente o dice `NO VERIFICADO`.

| archivo | para qué |
|---|---|
| **`README.md`** (este) | panorama, qué está probado y qué no, línea de tiempo de las tareas |
| [`glossary.md`](glossary.md) | cada objeto matemático/técnico: definición corta + dónde aparece |
| [`results_table.md`](results_table.md) | una tabla con **todos** los resultados, su estado, dónde están y cómo se comprobó; al final, las 16 verificaciones propias (V1–V16; V16 = existencia de nombres tras D2) |
| [`open_questions.md`](open_questions.md) | lo que NO está demostrado, ordenado; incluye la sección de teoría de representaciones modulares y preguntas para el profesor |
| [`progress_check_outline.md`](progress_check_outline.md) | guion de 10 min (25 nov) y esquema del write-up de 3 páginas (9 dic) |
| [`defensa_preguntas.md`](defensa_preguntas.md) | las 15 preguntas más probables de la defensa, con respuesta corta y archivo/declaración (D2) |
| [`review_packet.md`](review_packet.md) | **paquete de revisión (D1)**: las 134 líneas `REVIEW:` con qué comprobar en cada una, orden de lectura, comparación (4.2) del paper vs `relB2`, preguntas para los autores | 
| [`verify_certs.py`](verify_certs.py) | script mío (no confiable): re-chequea certificados `certs/*.txt` con enteros de Python y un SNF propio |

## 1. ¿Qué es `BC_n(G)`?
Para un grupo finito `G` y `n ≥ 1`, Tschinkel–Yang–Zhang (arXiv:2112.12801 §4) definen un grupo abeliano `BC_n(G)`, invariante equivariante birracional
(versión combinatoria del grupo de Burnside de Kresch–Tschinkel). **Generadores**: símbolos `(H,Y,β)` con `H ≤ G` abeliano ≠ 1, `H ≤ Y ≤ Z_G(H)`,
`β = (b₁,…,b_r)`, `1 ≤ r ≤ n`, caracteres no triviales de `H` que generan `H^∨`. **Relaciones**: (C) conjugación, (V) anulación si `bᵢ+bⱼ=0`,
(B2) blow-up `(H,Y,β) = (H,Y,β₁)+(H,Y,β₂) [+ (H̄,Y,β|_{H̄})]` (el término `Θ₂`, entre corchetes, solo si ningún `bᵢ ∈ ⟨b₁−b₂⟩`).
Resultado principal del paper (Teorema 5.2): una inversión de Möbius da `BC_n(G) ≅ ⨁_{[H,Y]} B_n(H)/(C_{(H,Y)})`, que es lo que Julia calcula.
Valores: `BC₂(S₃)=ℤ/2`, `BC₂(S₄)=(ℤ/2)³`, `BC₂(C₂×S₃)=(ℤ/2)⁵×ℤ/4` (el último distingue dos acciones de `C₂×S₃` sobre superficies racionales, [PDF §6.5]).

## 2. ¿Qué compra la forma normal de Smith?
`BC_n(G)` es un grupo abeliano **finitamente presentado**: `ℤ^{#símbolos}/rowspan(A)`, con `A` la matriz de relaciones. Si `U·A·V = D` con `U,V` unimodulares y `D` diagonal,
entonces `Coker A ≅ ℤ^{libre} × ⨁ ℤ/dᵢ`: el grupo se *lee* de `D`. Calcular `D` es trabajo de OSCAR/Python (no confiable); **verificar** que `U·A·V=D`, `U·Uinv=1`, `V·Vinv=1` es barato y
lo hace el kernel de Lean. Eso es el **Teorema 1/2** (`SNFCert/Core.lean`, `Torsion.lean`) y `Certificate.sound` (`Checker.lean`).

## 3. "Julia busca, Lean certifica": dos capas de confianza
```
Julia/OSCAR (no confiable) → certs/*.txt → exportadores Python (no confiables) → SNFCert/Data/*.lean → kernel de Lean
```
* **Capa 1 (cerrada):** dada una matriz `A` concreta, su grupo es el que dice el certificado. Teoremas de Lean, sin `sorry`, solo axiomas estándar *(según los informes; ver §4)*.
* **Capa 2 (el hueco, ver `CLAUDE.md`):** que `A` sea de verdad la matriz de relaciones de `BC_n(G)`. Las tareas C2/C7/C9 la cierran **para `S₃`, `S₄`, `C₂×S₃` (n=2)**: definen `BCModel n E`
  dentro de Lean y prueban `BC2_S3`, `BC2_S4`, `BC2_C2S3` *desde la definición*. *Actualización 12 nov:* también `BC2_A5` desde el modelo; las matrices de Julia de `A₅, D₅, D₇` están ligadas al modelo como isomorfismo de grupos (`thm52_*_iso_BCModel`); para `S₅, S₆` solo hay capa 1 (teorema sobre la matriz de Julia). «Desde la definición» aquí significa desde el **modelo** `BCModel`; `bridge_general` lo transfiere a la definición abstracta.
  Lo que ningún programa decide: que la definición de Lean *sea* la del paper — es tu lectura (los docstrings `REVIEW:`). Yo comprobé contra el PDF (4.1), (4.2) con su signo, (V), (O), (C) y los símbolos.

## 4. Qué está PROVED en Lean, qué COMPUTED, qué CONJECTURE
Etiquetas: **PROVED-Lean** (teorema en `SNFCert/`), **PROVED-papel** (prueba escrita a mano en un informe), **COMPUTED** (un programa lo dice), **CONJECTURE**, **READ** (de una fuente). Nota: en este contenedor **no hay Lean**, así que
no re-ejecuté `lake build`; verifiqué con `grep` que cada declaración citada existe y que no hay `sorry`/`native_decide`/`axiom`, y que "solo axiomas estándar" es de segunda mano → córrelo tú antes del 25 nov.

| PROVED-Lean | PROVED-papel | COMPUTED | CONJECTURE / abierto |
|---|---|---|---|
| Teoremas 1–2, checker + soundness, checker disperso; 8 certificados (S₃…S₆, A₅, D₅, D₇, C₂×S₃) *de la matriz*; `BC2_S3/S4/C2S3` *desde la definición*; limpieza/forma declarativa/condición lateral del modelo (C9); Möbius + Weisner (Lema 2.1); S₃,S₄,C₂×S₃: modelo ≅ matriz del Teo. 5.2; criterio de Norton | `BC_n(D_p)≅B_n(ℤ/p)/(−1)`; `B_n((ℤ/2)^r)=0` para `n>r`; reducción a un problema cíclico para `GL₂(𝔽_p)`; la fórmula de `D_p` ⇐ S1–S5 | valores de `BC_n(G)` de todo el §6 del paper (re-calculados por mí, V3–V5); tabla de 256 grupos; Teo. 5.2 ⇔ definición directa en 63 casos; certificados modulares (Steinberg, Norton); fórmulas de `B₂(𝔽_p²)` | fórmula de `BC₂(D_p)`; Conjetura 4.2 (la versión literal entera **es falsa**: `C₃`, `S₃`, `C₇`…); lazo con curvas modulares `X₁(p)`; Teorema 5.2 completo en Lean; (4.3) |

Detalle fila por fila: [`results_table.md`](results_table.md). Lo que **no** está probado: [`open_questions.md`](open_questions.md).

## 5. Línea de tiempo de las tareas (todas fusionadas en `master` el 2026-11-04)
No existe la tarea C4. Cada una es una sesión de IA con informe en `docs/reports/`; detalle y rutas en `results_table.md`.

| tarea | resultado en una línea |
|---|---|
| **C1** checker rápido | checker disperso con `T=U·A`: S₄ 0.4 s, C₂×S₃ 0.8 s, S₆ (591×259) 11.6 s (el denso, ≥34–57 s o inviable); 8 certificados |
| **C2** `BC_n(G)` en Lean | modelo `SNFCert/BC/`, símbolos = oráculo de Julia; `BC2_S3` probado; S₄ y C₂×S₃ bloqueados por memoria del kernel |
| **C3** sonda `hex` | `hex` (SNF verificada, no publicada) compila con nuestra toolchain y acepta nuestros certificados; solo verificación cruzada |
| **C5** auditoría | sin bug de soundness; debilidades de *significado* (hueco A↔`BC_n(G)`); `NegativeTests.lean` |
| **C6** borrador LaTeX | `paper/writeup.tex`, 10 págs., 17 `\todo`; hay que recortarlo y reescribirlo |
| **C7** paso E | `BC2_C2S3` y `BC2_S4` probados desde la definición, con cómputo por etapas |
| **C8** auditoría del modelo | tercera implementación (Python): sin desacuerdos; hallazgo medio: `Θ₂` casi invisible en los cokernels; lectura (V) por posiciones |
| **C9** fundamentos | limpieza de filas, relaciones declarativas, condición lateral: ahora teoremas; no se intentó la independencia del orden |
| **R1** rendimiento Lean | build completo 235 s en 8 GB; checks densos 115/177 s → ~20 s; estimaciones para A₅/S₅ son conjeturas |
| **R2** revisión de Julia | OSCAR no instalable en la nube; `bc` reproducido sin OSCAR; 6 parches (S₉: 171→36 s); ningún resultado erróneo |
| **R3** exploración | `bc52.py` (185 tests), 256 grupos; Conj. 4.2 literal falla en 7 tipos de grupo; patrones con curvas modulares (CONJECTURE) |
| **R4** hoja de ruta Teo. 5.2 | leyó el paper: 16 erratas/lagunas; Möbius/Weisner y casos S₃,S₄,C₂×S₃ en Lean; ≈1500–2000 líneas restantes (estimación) |
| **R5** problemas abiertos | dihedral reducido a S1–S5; `B_n((ℤ/2)^r)=0` si `n>r`; reducción del módulo `GL₂` a un problema cíclico; fórmulas de `B₂(𝔽_p²)` |
| **R6** certificados modulares | `scripts/modcert/` + `SNFCert/Modular/`: acción, series de composición, Steinberg `p=2,3`, Norton en Lean; `B₃(𝔽₃²)⊗𝔽₃ ≅ B₄(𝔽₃³)⊗𝔽₃ ≅ St⊗det` (cada uno con su `GL`) |

## 6. Cómo se hizo esta guía y sus límites
* Leí `CLAUDE.md`, `README.md`, `NOTES.md`, `docs/PLAN.md`, `docs/spec/`, `docs/related_work.md`, `docs/paper_notes/` (las partes que citan los informes), todos los informes C*/R* y el PDF del paper (descargado hoy con `curl`; los informes C8, R3 y R5 dicen que a ellos arXiv les respondió 403, R4 y R6 sí lo leyeron).
* Verificación propia: 15 comprobaciones (V1–V15) ejecutadas aquí, listadas con comando y resultado al final de `results_table.md`. Todas coinciden con los informes.
* **No pude**: correr Lean/`lake`, Julia, ni las corridas largas (p. ej. `glmult` hasta p=61); no leí los papers que los informes citan de memoria (Steinberg, Humphreys, Parker, KPT…). Esas afirmaciones llevan `NO VERIFICADO`.
* Un aviso de etiqueta: los informes R5/R6 llaman "Problema 6.1" a la estructura de `GL_r(𝔽_p)`-módulo; el texto del paper dice **estructura de anillo** (ver `glossary.md`).
