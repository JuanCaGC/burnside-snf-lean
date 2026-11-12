# Problemas abiertos y huecos: lo que NO está demostrado

Recopilado de todos los informes (`docs/reports/`), `NOTES.md`, `CLAUDE.md` y del PDF del paper. Cada ítem: qué falta, siguiente paso concreto,
tamaño aproximado y de dónde sale. **Los tamaños son estimaciones** (las de los informes están marcadas "(informe)"; el resto son mías y pueden estar
equivocadas por un factor 2–3). Etiquetas de procedencia como en `glossary.md`: [PDF], [repo], [estándar].

Los ids de fila de este documento llevan prefijo `OQ-`; los de `results_table.md`, `RT-`.

Orden: primero lo que más vale **para el curso** (progress check 25 nov, entrega 9 dic), luego lo que más vale **para investigación**,
luego la sección pedida sobre **teoría de representaciones modulares**. Un ítem puede aparecer en dos listas (con la referencia cruzada).

Leyenda de valor: ★★★ imprescindible / muy rentable, ★★ útil, ★ opcional.

---

## A. Para el curso (ordenado por valor / esfuerzo)

| # | qué falta | siguiente paso concreto | tamaño | valor curso | fuente |
|---|---|---|---|---|---|
| OQ-A1 | **Que tú hayas leído y aprobado los enunciados.** Las definiciones `REVIEW:` (`SNFCert/BC/{Group,Char,Model}.lean`, `Presentation.lean`, `Declarative.lean`) y los enunciados `BC2_S3`, `BC2_S4`, `BC2_C2S3`. Es lo que el profesor pidió ("statements míos") y lo único que ni Lean ni los agentes pueden cerrar | Leer en este orden (C8 §8.5): `Model.lean:113–134` (`relB2`), `85–101` (`relC`,`relV`), `54–78` (símbolos), `Char.lean:76–93`, `Group.lean:148–174`, luego el enunciado `BC2S3.lean:52`. **Ya comprobé contra el PDF** (V1 en `results_table.md`): (4.1), (4.2) con el signo `+Θ₂`, mismo `Y`, condición "algún `bᵢ ∈ ⟨b₁−b₂⟩`", (V), (O), (C), la definición de símbolo. Te quedan: los `Char`/`Group` (subgrupos, `Y`, centralizador, que `chars` = todos los homomorfismos a `ℤ/D`), y decidir D1–D5 de `docs/PLAN.md` §6 | 3–5 h | ★★★ | C8 §8; R4 §6.3; PLAN §6 |
| OQ-A2 | **Correr tú `lake build` y `#print axioms`** en el commit final y guardar tiempos. En este informe todo lo "PROVED-Lean" es de segunda mano (no hay Lean en el contenedor de esta sesión) | `bash scripts/cloud_bootstrap.sh`; `lake build` (módulos pesados de uno en uno: `SNFCert.Instances`, `SNFCert.InstancesC2S3`, `SNFCert.BC.Stage.S4`, luego `lake build`); `lake env lean SNFCert/Axioms.lean`. Tras R1 un `lake build` limpio debería caber en 8 GB (235 s) | 30–60 min | ★★★ | R1 §0.6; CLAUDE.md |
| OQ-A3 | **Write-up** (`paper/writeup.tex`, 10 págs., 17 `\todo`): reescribirlo con tus palabras, recortar (la cuota está agotada), párrafo de asistencia de IA, re-medir tiempos, re-correr `python3 -I scripts/check_tex_names.py`. Corregir las 6 frases obsoletas listadas en C6 ("Inconsistencies"): `NOTES.md` línea 9 y C8 F5 (S₄/C₂×S₃ ya están probados por C7), C2 "Step E blocked", `related_work.md` "(in progress)" y "0×implemented_by" (C3 encontró 2), docstring `Model.lean:70` (`H != [1]` vs `[T.one]`, C8 F4), dos relatos distintos del incidente S₆/C₂×S₃ en `NOTES.md` | Ver `progress_check_outline.md` §2 para un esquema de 3 páginas | 1–2 días tuyos | ★★★ | C6; C8 F4 |
| OQ-A4 | **Cobertura de Θ₂** (C8 F1, MEDIO): casi todos los cokernels de la tabla de la spec no distinguen `BC_n` de `BC′_n`; un signo equivocado de Θ₂ solo lo detectan C₃×C₃ y C₂×C₄ (n=2), que **no tienen oráculo de Julia** | (a) añadir a `SNFCert/BC/Tests.lean` los tests de C₃×C₃ n=2 que C8 propone (`AuditC8.lean` ya da el grupo); (b) correr `python3 -B scripts/audit_bc_py.py mutants` y `theta` (no los corrí) y citar la salida; (c) pedirle a Julia el volcado de relaciones de C₃×C₃/C₂×C₄ o guardar el log de `scripts/theta_check.jl` (hoy **no hay log en el repo**, C6) | 2–4 h | ★★ | C8 F1; NOTES "Theta_2 check"; C6 |
| OQ-A5 | **Hueco `colOf`** (C2 desv. 6, C8 F2): un símbolo faltante haría desaparecer un término sin error | Citar `chunks_inRange` (S₄, C₂×S₃) y `rowsInRangeOK` (S₃) junto a los teoremas `BC2_*` en el texto; opcional: hacer que `colOf` devuelva `Option` | 1–2 h (citar) / 1 día (cambiar) | ★★ | C2, C7, C8 F2 |
| OQ-A6 | **Completitud** de `GTab.subgroups` y `GTab.chars` e **independencia del orden** de `GroupEnum` (C9-T4). Hoy se prueba que lo *encontrado* es subgrupo/carácter (`subgroups_spec`, `symbol_spec`), no que se encuentre *todo*. Evidencia: coinciden con GAP vía oráculo y C8 los contó con dos algoritmos | Un lema: todo subgrupo es join de cíclicos + punto fijo de `joinStep`; para `chars`: un homomorfismo queda determinado por sus valores en `greedyGens`. C9 da el plan | > 1 día (informe) | ★ (mejora real de la confianza, pero stretch) | C7 "NOT proved" 1–3; C9 T4 |
| OQ-A7 | **Qué grupos se prueban desde la definición:** S₃, S₄, C₂×S₃ y A₅ (n=2; A₅ desde R9, `BC2_A5`, actualizado por Docs-B6). S₅, S₆ están certificados solo para la matriz del Teorema 5.2; D₅, D₇ (y A₅) además ligados al modelo como isomorfismo de grupos (`thm52_*_iso_BCModel`, 12 nov) | Opción corta: *decirlo así* (tabla B de `results_table.md`). Opción media: `BC₂(A₅)` desde la definición: 209 símbolos, 2939 filas, **≈1–1.5 h de kernel (CONJETURA de R1, ajuste con dos puntos)**. Opción larga: L10–L12 de R4 (puente Teorema 5.2 ⇒ matrices de Julia) | media: 1 día (generar por etapas + esperar); larga: semanas | ★★ | R1 §0.8; R4 §7.3 |
| OQ-A8 | **Comparar con `hex`** (el profesor pidió revisar librerías): ya hecho en C3; falta decidir si se menciona como verificación cruzada y si se integra el puente `SmithQuotient ⇒ Teorema 2` (hoy solo en `experiments/hexprobe/`, fuera del build) | Párrafo en el write-up + decisión (recomendado: no depender de `hex`) | 1 h | ★★ | C3 §0; `related_work.md` |

### Actualización D2 (2026-11-05, `master` `9d5124f`): qué cambió en esta sección
* **OQ-A3 (write-up):** `paper/writeup.tex` ya refleja `master` (capas 1–3, comandos, auditorías, lista (N1)–(N15) de lo no probado, actualizada por Docs-B6 a `103a96d` con el puente general); sigue siendo un *esqueleto*: 23 `\todo`, nada compilado (no hay TeX en la sesión que lo actualizó). Tu tarea sigue siendo reescribirlo y recortarlo a 3–10 páginas. Informe: `docs/reports/D2_writeup_update.md`.
* **OQ-A6 (completitud):** *(actualizado por Docs-B6)* caracteres (B3: `toCircle_surjective`, `chars_bridge`, RT-I3) y subgrupos (B4: `subgroups_complete`, `mem_subgroups_iff`, RT-I7) están probados en general. Independencia del orden: probada solo como isomorfismo abstracto del grupo (`BCModel_enum_independent`, RT-I10); sigue abierto que la matriz o el certificado exportado no dependan del orden.
* **OQ-A7 (qué grupos desde la definición):** ahora **S₃, C₂×S₃, S₄ y A₅** (`BC2_A5`, R9; RT-C16). S₅ y mayores, no. Para `S₃` además hay puente completo desde la definición abstracta (B2; RT-I4).
* **OQ-A4 / A5:** sin cambios; la auditoría GPT leyó (C),(V),(4.1),(4.2) y el signo de Θ₂ contra el paper (§4) sin hallar discrepancia para `n≥1` (READ por esa IA, no re-verificado): no sustituye tu lectura (OQ-A1).
* **Nuevo OQ-A9 — alcance `n = 0`:** `BCModel 0 E` es trivial pero el paper tiene `BC₀(G)=ℤ` (auditoría GPT). Decidir si se documenta como fuera de alcance (recomendado, ya dicho en el docstring de `bc_of_check`) o si se añade un envoltorio con `BC₀=ℤ`. Decisión D4 de `docs/design/next_steps.md`.
* **Nuevo OQ-A10 — qué matriz es qué:** `26×11` (modelo de Lean, `relationRows`) ≠ `24×11` (`bc_direct` de Julia) ≠ `10×7` (Teorema 5.2, `certs/`): grupos isomorfos, matrices distintas. Tener la frase lista para la defensa (ver `defensa_preguntas.md`, P6).
* **OQ-B9 (Teorema 5.2 formalizado):** primera mitad **hecha en Lean para la definición abstracta** (`theorem52`, RT-I1) y, desde B6c, el modelo es isomorfo a ella para todo `GroupEnum` y todo `n` (`bridge_general`, RT-I10; actualizado por Docs-B6). Faltan L11/L12 (Lema 5.1 y matriz de bloques de Julia, no iniciados). El "más barato siguiente: L6" de esa fila ya está hecho (`lemmaB`).
* **Sección C (modular):** R8 enchufó Norton a matrices explícitas y verificó instancias pequeñas en el kernel (RT-G11); la frase "no está enchufado a ninguna matriz concreta" de C.1 es anterior a R8. Las preguntas de C.4 siguen vigentes (la 7 se responde parcialmente: el pegamento ya está, +150–250 líneas ya gastadas).

### OQ-A11 (idea guardada el 2026-11-12): representantes de clases de conjugación, camino a S₅/S₆ sin el Lema 5.1

**Problema.** `BCModel` lista **todos** los símbolos `(H, Y, β)` e impone (C) para todo `g ∈ G`: S₄ 107 símbolos,
A₅ 209, S₅ 749. Por eso los teoremas «desde la definición» llegan hasta A₅, y S₅/S₆ son solo teoremas sobre la
matriz de Julia (presentación del Teorema 5.2). El camino «oficial» para cerrarlo es el Lema 5.1 + (5.2) fuerte
(semanas).

**Idea (opción 1).** La relación (C) solo dice «un símbolo = su conjugado». Entonces:
1. quedarse con **un símbolo por órbita de conjugación** y reescribir (V), (4.1), (4.2) en esos representantes;
2. probar **una vez** un lema general de presentaciones: eliminar generadores que una relación identifica con
   otro generador no cambia el cociente (`ℤ^S/⟨R, s − s′⟩ ≅ ℤ^{S/∼}/⟨R̄⟩`);
3. con eso, `BCModel n E ≅ modelo reducido`, y un certificado de la matriz reducida es un teorema sobre `BC_n(G)`.

Tamaño estimado: días, no semanas. Es además el primer paso natural hacia el Lema 5.1 / (5.2) fuerte.

**Lo que NO está comprobado.**
* Cuánto se ahorra en S₅ (no se contaron las órbitas) ni si la matriz reducida de S₆ cabe en el kernel.
* Cómo se comporta el término `Θ₂` al reescribir: `(H̄, Y, β|_{H̄})` puede no ser un representante y hay que
  conjugarlo; el lema del paso 2 debe cubrir ese caso.
* Los enunciados nuevos (modelo reducido, lema de eliminación) serían del estudiante: llevarían `REVIEW:`.

**Experimento barato relacionado (sin probar).** Ejecutar `#bc_auto` directamente sobre la tabla de S₅ (749
símbolos, sin reducción) con el camino por etapas de A₅. S₆ es casi seguro demasiado grande.

**Estado:** nada implementado. No es para antes de la entrega salvo decisión expresa del estudiante.

### Pregunta al autor / al profesor que desbloquea trabajo del curso (no se puede resolver con código)
* (4.3) como consecuencia de (V)+(B2) [PDF §4, citado de [8, Prop. 4.7]]: nadie en el repo lo ha leído; el modelo de Lean **no** lo impone y R4 §5.2 comprobó en 25 casos que no cambia el retículo. Si no fuera consecuencia, el `BC` del paper podría ser un cociente propio del modelo. (R4 E6)
* Definición de `B_n(H)` (el (B) impreso en §3 dice "para todo β", lo que daría `β = 2β` con dos ceros): confirmar la definición operativa de la prueba del Lema 5.1 (R4 E1–E2; pregunta 2 de `docs/paper_notes/06_questions_for_authors_EN.md`).
* Lectura de (V) por *posiciones* (E3/F3): la fuerza el §6.5 del paper (si no, `B₂([(H₂,H₂)])=(ℤ/2)²` sería 0) — argumento de R4 §6.2; pregunta 6 de las notas.
* §6.5 del paper: la clase "Ψ(diferencia)" `(C₃,C₃,(1,1)) − (C₃,C₂×C₃,(1,2))` no está en forma reducida (E16; pregunta 3).

---

## B. Para investigación (matemática abierta)

| # | problema | estado | siguiente paso | tamaño | fuente |
|---|---|---|---|---|---|
| OQ-B1 | **Fórmula de `BC₂(D_p)`** [PDF §6.2: "los experimentos sugieren"]: `ℤ^{(p−5)(p−7)/24}×(ℤ/2)^{(p−3)/2}×ℤ/((p²−1)/12)` | COMPUTED p≤113 (R3), Smith exactos p≤31 (R5). R5 la reduce a S1–S5 (rango, `⟨z⟩≅(ℤ/2)^{(p−1)/2}`, `T=⟨x₁⟩+⟨z⟩`, `ord x₁=(p²−1)/12`, `T/⟨z⟩≅ℤ/((p²−1)/24)`): PROVED-papel que S1–S5 ⇒ fórmula. Sin pruebas de S1, S3–S5 ni de `x_a=x₁` | Identificar el módulo `N = ℤ[Γ]/ℤ[Γ](1−λ−μ)` de KPT y calcular `H₀(Γ₁(p);N)` entero (heurística de R5 §6.5b) | investigación (semanas–meses) | R5 §3.5, §6.5b |
| OQ-B2 | **`B₂(ℤ/p)` y curvas modulares:** `rank = (p²+23)/24 = (p−1)/2 + g(X₁(p))` (p≤31 exacto, ≤139 cota, ≤211 R3); `rank B₂(ℤ/N)`: B2/B2q/XD (N≤130; Δ≤𝔽_p^×, p≤61); `rank B₃(ℤ/p)=g(X₁(p))` (anomalía p=43: g+1) | CONJECTURES numéricas. El paper [PDF §6.2] dice "el rango está relacionado con X₁(p) [7, §11]" | Probar `B_n(ℤ/N)⊗ℚ = H₀(Γ₁(N),F_n)⊗ℚ` (KPT, según la intro del paper vía R3 §6) ⇒ símbolos modulares ⇒ conteo; las fórmulas de género/cúspides están de memoria en R3/R5: verificarlas con Sage/PARI | 2–4 semanas si KPT se puede citar | R3 §6, §9; R5 §3.3 |
| OQ-B3 | **Torsión de `B₂(ℤ/p)`**: parte impar cíclica de orden impar de `(p²−1)/24` (p≤211, CONJECTURE); parte 2 irregular (p=17,31,41,43,73,89,97,109,113,127,137,151,157,193) | Sin idea de ataque (R3 §6) | Buscar el generador `x₁+x_{−1}` (R5) como clase de torsión de `H₀(Γ₁(p))` | abierto | R3 §6; R5 §3.4 |
| OQ-B4 | **Conjetura 4.2** [PDF §4]: la versión literal entera es falsa (V10: 7 tipos de isomorfía); candidatos `cd ≤ ⌊log₂(a+1)⌋` (R3, 0 violaciones en 256) y `⌈log₂\|H\|⌉` (R5, 0 violaciones); racional `cd_ℚ ≤ log₃\|H\|+1` justa en 3-grupos | CONJECTURE (variantes); PROVED-papel solo para 2-grupos elementales | Probado a mano solo `cd((ℤ/2)^r) ≤ r` (R5 Teo. 2, PROVED-papel). Hacer: preguntar a los autores si "maximal" = "de mayor orden" y si quieren `⌈ ⌉`; probar el argumento de sumas parciales con signos (heurística `2^n−1 ≤ \|H\|` de R3) | Pregunta: 1 correo. Prueba: abierto | R3 §5; R5 §4–§5 |
| OQ-B5 | **`B_n(ℤ/p)` para `n≥4`**: `B₄(ℤ/p)≠0` para p=29,37,41,43 (con ℤ en p=43), `=0` para 31, 47. No hay fórmula; p≥53 no calculado (Python demasiado lento, OOM) | COMPUTED | Reescribir la eliminación en C/modular (R3 §10 sugiere modular/p-ádico) para llegar a p=53–100 | 2–3 días | R5 §5.2b; R3 §10 |
| OQ-B6 | **Problema 6.1 literal [PDF §6.1]: estructura de anillo de `BC_*(𝔽_p^r)`.** Nadie lo ha calculado (07 §0 ítem 8: "ni planteado computacionalmente"). La Prop. 6.2 del paper da el producto en el modelo `BC′` para G abeliano: `(H,Y,β)′ × (H′,Y′,β′)′ = 0` si `H≠H′`, `(H,Y∩Y′,β∪β′)′` si `H=H′` | ABIERTO: sin ningún cálculo | Calcular `BC_*(𝔽_p^r)` como anillo para `(p,r)=(2,2),(2,3),(3,2)` desde (6.1) + Prop. 6.2, sobre las presentaciones de R3/R6; comparar con la estructura de módulo `GL_r` | días | R6 §0; notas 07 §0, §9; [PDF Prop. 6.2] |
| OQ-B7 | **Estructura de `GL_r(𝔽_p)`-módulo de `B_n(𝔽_p^r)`** (la dirección que el estudiante recibió de Tschinkel según las notas `07`, ver §C) | `r=2`: reducción PROVED-papel (R5 Teo. 6.3); multiplicidades de St y series principales ↔ problema cíclico; cuspidales sin fórmula; `r=3,p=5` fuera de alcance (1.5 M elementos, ≈12 M bases) | §C | §C | R5 §6; R6 |
| OQ-B8 | **Fórmulas cerradas** `rank B₂(𝔽_p²)=(p−1)(p³+6p²−p+6)/24`, torsión `(ℤ/(p(p²−1)/24))^{(p−1)/2}` (p≤37, CONJECTURE E); `mult(St⊗χ)=g(X₀(p))+[χ impar]` (p≤61, CONJECTURE F); conjetura D (`dim S(χ,−1)=b(χ)+c(χ)`) | COMPUTED → CONJECTURE | Verificables hoy para p=41,43: `fp2.py` es exacto pero lento (≈370 s a p=37; crece como `p^5`) | verificación: horas; prueba: abierto | R5 §6.4, §6.6 |
| OQ-B9 | **Teorema 5.2 formalizado** (L3–L12 de R4: ≈1500–2000 líneas, informe) — el resultado principal del paper, en Lean | PARCIAL: L0, L1, L1′, L2 hechos en Lean | Hecho: L0, L1, L1′, L2 genérico (Möbius, Weisner = Lema 2.1). Más barato siguiente: **L6 (Lema B abstracto, ≈100 líneas)**, luego L2′/L3/L4 | semanas | R4 §7 |
| OQ-B10 | **Niveles bajos pendientes** de matemática estándar que los informes dan por buena: ninguno de los hechos marcados RECALLED en R5 §1 ni los de R6 §1 T8 (ortogonalidad, Peter–Weyl, irreps de GL₂(𝔽_q), "proyectivo ⇔ U-libre") ha sido re-leído en una fuente | NO VERIFICADO | Elegir un texto (p. ej. Humphreys, *Modular representations of finite groups of Lie type*; Serre, *Linear representations*; **NO VERIFICADO** que contengan exactamente esos enunciados) y comprobar | 1–2 días | R5 §8; R6 §1 T8 |

### Cosas medidas pero no entendidas (datos sorprendentes que merecen una pregunta)
* `rank B₃(ℤ/43) = 58 = g(X₁(43)) + 1`, comprobado de tres formas (R3 §6.6) — sin explicación.
* `B₄(ℤ/p)` es no monótono en `p` (0 en 31 y 47, ℤ en 43).
* `BC₄(C_N) ≠ 0` para N∈{16,20,22,…,30} y `=0` para N∈{17,18,19,21,23} (R3 §9).
* La torsión de `BC₂(C_p)`, p≥7 (C8 F6): `p=7: ℤ³×ℤ/2`, `p=11: ℤ⁶×ℤ/5`, `p=13: ℤ⁸×ℤ/7` — a C8 le pareció "una sorpresa". Es la torsión impar `(p²−1)/24` de OQ-B3 más arriba.
* El número `(p²−1)/24` aparece en cuatro sitios (torsión de `B₂(ℤ/p)`, de `M_ord`, de `T/⟨z⟩` en `D_p`, y `p·(p²−1)/24` en `B₂(𝔽_p²)`); R5 lo atribuye heurísticamente a `−χ(Γ̄₁(p))` (característica de Euler orbifold, [estándar] de memoria).

---

## C. Teoría de representaciones modulares

### C.1 Qué hay en el repo (R6, R5 y las notas `07`)

Todo sobre `B_n(𝔽_p^r)` con la acción de `GL_r(𝔽_p)` (por la contragrediente `g^{-T}` en caracteres). Estado de cada pieza, con la fila de `results_table.md` (ids `RT-…`):

* **Modelo** `scripts/modcert/bn.py` de `B_n(𝔽_p^r)`: validado numéricamente contra ≈20 números del `REPORT.md` de Julia (p hasta 23) y (6.1). **No** está probado igual al `B_n` del paper ni conectado al modelo Lean de `BC_n` (R6 T1). (RT-G1)
* **Certificado A** (la acción desciende): general y probado en Lean (`actionEquiv`); 7 certificados Python hasta `(2,4,4)` y `(7,2,2)`; 2 instancias en Lean (`(2,2,2)`, `(3,2,2)`). (RT-G2; V8)
* **Certificado B** (serie de composición sobre 𝔽_ℓ con Norton en cada factor): 8 certificados. Solo certifica **dimensiones** de los factores, no su isomorfía ni multiplicidades (R6 T9). (RT-G3; V8)
  Datos: `p=2`: `M⊗𝔽₂` irreducible de dim 2, 8, 64 (`r=2,3,4`); `p=3,r=n=2`: factores `2,2,3` mod 3 y `3,4` mod 73; `p=5,r=n=2`: 16 factores mod 5 (dims `1,3,3,4,2,4,2,3,1,5,4,5,3,2,4,2`, **todas ≤ 5**, observación mía a partir de V8) y `6,6,6,6,6,5,6,5` mod 241.
* **Norton en Lean**: criterio probado sobre cualquier cuerpo (`SNFCert/Modular/Norton.lean:50`); **no** está enchufado a ninguna matriz concreta (R6 T5, §7: ≈150–250 líneas de pegamento, informe). (RT-G4)
* **Steinberg**: `B_n(𝔽₂^n)⊗𝔽₂ ≅ St₂` para `n=2,3,4` y `B₃(𝔽₃²)⊗𝔽₃ ≅ St⊗det`, `B₄(𝔽₃³)⊗𝔽₃ ≅ St⊗det` (certificados explícitos con vector cuya `U`-órbita genera). (RT-G5, RT-G6; V8)
* **Caracteres ordinarios** `p=3,r=n=2`: `B₂(𝔽₃²)⊗ℂ ≅ (St⊗sgn∘det) ⊕ Ind_B^G(1⊗sgn)`, grados 3+4, con aritmética racional exacta. (RT-G7; V15). Para `p=5,7,…,61` ver R5 (multiplicidades en el lado ordinario: F10).
* **Lado ordinario para `r=2` (R5)**: reducción del cálculo de multiplicidades a símbolos en `𝔽_p²∖0` (Teo. 6.3), identificación con el problema cíclico `B₂(ℤ/p)` (Prop. 6.4), fórmula de la multiplicidad de `St⊗χ` (RT-F10), y estructura entera `M_ord` (RT-F12). (RT-E5, RT-F9 a RT-F12)
* **Evidencia para proyectividad**: tabla de R6 §6 (U-libre exactamente en los casos tipo Steinberg). (RT-G8)
* **Conjetura Q1** (R6): para `p∈{2,3}`, `B_{r+p−2}(𝔽_p^r)⊗𝔽_p ≅ St⊗det^{p−2}` y `B_n=0` para `n` mayor; **falla para `p=5`** (el `n` correspondiente da 0 o dimensión no divisible por 5). (RT-G9)
* **Mathlib**: tiene `Representation.IsIrreducible`, Schur, caracteres, Maschke, `Representation.ind`; **no** tiene Brauer, matrices de descomposición, Steinberg, proyectivos, MeatAxe/Norton (R6 §5, por `grep`). R6 no pudo leer ninguna fuente sobre teoría modular de `GL_n(𝔽_q)` ni MeatAxe; las referencias que da (Steinberg 1957, Humphreys 2006, Parker 1984, Holt–Rees 1994, Benson) son **de memoria, NO VERIFICADAS**.

### C.2 Lo que no hay (huecos)
1. Identificar cada factor de composición **salvo isomorfía** (hoy: dimensión). Para `GL₂(𝔽_p)` los simples en característica `p` son, [estándar, NO VERIFICADO aquí], `Sym^a ⊗ det^b` con `0 ≤ a ≤ p−1` (dimensión `a+1`, `St = Sym^{p−1}`); eso es consistente con que todos los factores de los certificados de p=3 y p=5 tengan dimensión ≤ p, pero no lo prueba.
2. Matriz de descomposición / caracteres de Brauer (el puente entre el lado ordinario de R5 y el modular de R6). No hay código ni Lean.
3. Serie de Loewy / radical / socle de `M⊗𝔽_p` (R6 Q3): el certificado fija *una* cadena, no la canónica.
4. `p=7` (dim 162) y `r=3` con `p` impar y más de un constituyente: "dentro del alcance de este código, no corrido" (R6 §6 Q4, §7).
5. Exponente 2 de `B_n(𝔽₂^n)` (R6 T7: solo medido con un Smith propio).
6. Conexión formal con la definición de `BC_n` en Lean (R6 T1).
7. La estructura de **anillo** (Problema 6.1 literal): OQ-B6.

### C.3 Lo que un profesor querría ver (criterio mío, no viene de ningún informe)
1. **Un enunciado con forma de teorema y una tabla de evidencia limpia.** Candidato: Q1, con el caso `p=5` explicado en vez de omitido. Para eso, cerrar C.2.1 y C.2.2 en `r=2` con `p=3,5,7`: *identificar* los factores como `Sym^a⊗det^b` y comparar con la reducción mod `p` de las constituyentes ordinarias que R5 ya da (para `p=3`: `3 + 4` ordinario ↔ `2,2,3` modular; R6 §4.2 dice que el factor superior de dim 3 es `St⊗det` (COMPUTED con `cert_st.find_phi`, **no guardado como archivo de certificado**); si el `3` ordinario reduce a ese factor irreducible, el `4` solo puede reducir a los factores restantes `2+2`, pero esa identificación **no está certificada**, R6 T9). Esa tabla es la matriz de descomposición parcial.
2. **Punto de vista de retículos.** En los casos `p=3` los módulos son libres: `B₃(𝔽₃²)=ℤ³`, `B₄(𝔽₃³)=ℤ²⁷` (R6 §6), de rango `|G|_p`; para `p=2` son 2-torsión pura. Una pregunta natural es si son retículos de Steinberg (proyectivos) y qué dice la reducción a otros `ℓ`. Pregunta, no resultado.
3. **Un argumento estructural en vez de casos**: la pieza de dimensión `m` es inducida de un parabólico (notas 07 §3–§4, [D] demostrado en las notas, no en Lean; **corregido el 11 nov 2026**: al sumar sobre los pares `(H, Y)` la fibra es `B_n(𝔽_p^m)⊗ℤ[Sub(𝔽_p^{r−m})]`, no `B_n(𝔽_p^m)`; ver la nota de corrección en 07 §4), y `B_n(𝔽_p^n)` es un módulo de permutación módulo relaciones (generadores = bases no ordenadas, R5 §6.2). Conviene tener clara la relación con el edificio de Tits (Solomon–Tits): R6 usa la definición de `St` como homología del edificio, pero no relaciona `B_n` con ella.
4. **Software**: GAP (MeatAxe y tablas de Brauer) como verificación independiente de los certificados de Python. R2 pudo instalar GAP 4 y Julia vía conda-forge en su contenedor; en este contenedor no hay GAP (**no lo comprobé**).

### C.4 Preguntas concretas para el profesor/asesor
1. ¿Qué conviene ver como "el objeto": `B_n(𝔽_p^r)⊗𝔽_p` (lo que certifica R6), el retículo `B_n⊗ℤ_p`, o la parte libre `B_n/torsión` con su reducción?
2. En `r=2`, `p=3`: tenemos `3 + 4` ordinario y `2,2,3` modular (R6/R5). ¿Se espera la descomposición `3→3` y `4→2+2`? ¿Qué módulos simples de `GL₂(𝔽₃)` son (`Sym^1⊗det^b`)? ¿Hay tablas (Modular Atlas, GAP) para verificar esto sin MeatAxe propio?
3. La conjetura Q1 (`St⊗det^{p−2}` en `n=r+p−2`) funciona para `p=2,3` y falla en `p=5`. ¿Hay una forma natural de "el módulo de Steinberg torcido" que explique el exponente `p−2`, o es un artefacto de `p` pequeño? ¿Ve usted un `n` distinto para `p=5` donde debería aparecer St?
4. ¿La proyectividad (U-libre) de `B_n⊗𝔽_p` caracteriza los casos tipo Steinberg? ¿Hay una razón (p. ej. es la parte superior de una resolución por el edificio)?
5. ¿Conviene atacar el Problema 6.1 del paper (estructura de **anillo**) o la estructura de **módulo** `GL_r`? ¿Cuál de los dos pidió Tschinkel exactamente? (El PDF dice anillo; las notas `07` hablan de módulo.)
6. ¿Qué nivel de "certificado" es aceptable para el curso: dimensiones de factores (lo que hay), isomorfía de factores, o descomposición completa con matriz de descomposición?
7. ¿Vale la pena la formalización en Lean del lado modular (p. ej. conectar Norton a una matriz, +150–250 líneas) o es mejor invertir ese tiempo en cerrar el hueco `BC_n(G)` del lado ordinario?
8. Sobre los datos ordinarios de R5 (`mult(St⊗χ)=g(X₀(p))+[χ impar]`): ¿es una conocida descomposición de módulos de símbolos modulares para `Γ₀(p)`/`Γ₁(p)`? (R5 pregunta 13 a los autores.)

**Qué llevar a la reunión (propuesta):** (i) una página con la tabla `(p,r,n) → dim, factores, ¿Steinberg?, ¿U-libre?` copiada de R6 §6; (ii) `python3 -m scripts.modcert.check_all` corrido en vivo (12 s, V8) como prueba de que los certificados se verifican; (iii) esta lista de preguntas.

---

## D. Ingeniería / escala (baja prioridad para el curso)

| # | ítem | estado | tamaño |
|---|---|---|---|
| OQ-D1 | Memoria/tiempo de los módulos grandes: `Instances`/`InstancesC2S3` (antes 7–10 GB, ahora < 2 GB privados), `Stage/S4` (136 s tras R1). Mejoras evaluadas pero no implementadas: tabla de multiplicación en árbol (2.0×), dedup por hash (3.1×) — tocan `GTab` | R1 §0.7 | 1–2 días |
| OQ-D2 | Julia: desbordamiento de `Int` sin comprobar (máx. coef. 11 886 en He₇ n=3; el parche 0005 lo convierte en `OverflowError`); `CharCtx` O(\|H\|²); He₁₁ n=3 no termina; S₁₀ >10 min | R2 §0.8, §5 | variable |
| OQ-D3 | Parches de R2 a Julia (`docs/patches/julia/*.diff`, 6; equivalencia comprobada por R2 en 104 casos y 11 888 sumandos `[H,Y]`): R2 los dejó como `.diff`; si se aplicaron a tu repo público de Julia **NO VERIFICADO** | R2 §0.7 | 1 h |
| OQ-D4 | `export_snf*.py` y `scripts/modcert/export_lean.py` son no confiables por diseño (el kernel re-chequea) — no necesitan trabajo salvo mantener `scripts/audit_reparse.py` | C5 | – |
