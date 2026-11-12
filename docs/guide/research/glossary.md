# Glosario matemático y técnico del proyecto

> **Estado vigente (12 nov 2026):** la hoja canónica es [`docs/STATUS.md`](../../STATUS.md). Este archivo se escribió antes (5–6 nov) y conserva filas históricas; si dice otra cosa, vale STATUS.

Para Juan Camilo. Cada entrada: definición corta y precisa + dónde aparece en el repo. Las fórmulas y los
identificadores quedan en inglés/LaTeX; el texto va en español.

**Etiquetas de procedencia** (se usan en todo `docs/guide/research/`):

| etiqueta | significado |
|---|---|
| **[PDF]** | lo leí yo en el PDF de arXiv:2112.12801 (descargado con `curl` el 2026-11-05 y convertido con `pdftotext`; los informes C8, R3 y R5 dicen que no pudieron abrirlo —403—, R4 y R6 sí) |
| **[repo]** | lo dice el código o un informe del repo (se da la ruta) |
| **[estándar]** | matemática estándar escrita de memoria; **NO VERIFICADO** contra una fuente en este repo — compruébalo antes de citarlo en la defensa |

Rutas: `SNFCert/…` = Lean; `docs/reports/…` = informes; `scripts/…` = Python/Julia; `data/`, `certs/` = datos.
Entre paréntesis, el número de línea (`Archivo.lean:NN`) es el de la rama actual de `master` y puede moverse.

---

## 1. Álgebra lineal entera y forma normal de Smith

**rowSpan A** — Para `A ∈ ℤ^{m×n}`: el subgrupo de `ℤⁿ` formado por las combinaciones enteras de las **filas** de `A`
(`x ↦ x ᵥ* A`). [repo] `SNFCert/Core.lean:26` (`rowSpan`). Las filas de `A` son las *relaciones*.

**Coker A** — `ℤⁿ / rowSpan A`: el grupo abeliano con `n` generadores y una relación por fila de `A`. [repo]
`SNFCert/Core.lean:30` (`Coker`). Toda la parte "grupo ↔ matriz" del proyecto es esta convención (sin transponer).

**Forma normal de Smith (SNF)** — Existen `U ∈ GL_m(ℤ)`, `V ∈ GL_n(ℤ)` con `U A V = D`, `D` "diagonal" rectangular con
`d₁ | d₂ | …`. Entonces `Coker A ≅ ℤ^{n−r} × ⨁ ℤ/dᵢ` (r = rango). [estándar]; la versión formalizada es el Teorema 2 (abajo).
El proyecto **no** exige la cadena de divisibilidad en `check` (`checkSmith` la añade como prueba extra, `SNFCert/Checker.lean`).

**Unimodular** — Matriz entera con determinante `±1` (invertible sobre ℤ). En Lean no se evalúa `Matrix.det` (suma de
Leibniz, imposible ya a 7×7): se certifica con una inversa derecha entera, `U * Uinv = 1`, y
`Matrix.isUnit_det_of_right_inverse`. [repo] `NOTES.md` ("Design findings"), `SNFCert/Checker.lean`.

**Certificado SNF** — Datos `(A, U, V, D, Uinv, Vinv)` producidos por Julia/OSCAR (no confiable). Lean comprueba:
`U*A*V = D`, `U*Uinv = 1`, `V*Vinv = 1`, `D` diagonal. [repo] `Certificate.check`, `SNFCert/Checker.lean:57`;
archivos de texto en `certs/*.txt` (bloques `A (m x n)`, `U`, `V`, `D`, `Uinv`, `Vinv`).

**Certificado disperso (sparse)** — Igual pero con filas como listas `(columna, valor)` y la matriz extra `T = U·A`
(así se verifican dos productos en vez de tres). [repo] `SNFCert/Sparse/*.lean`, `SNFCert/Data/Sparse/*.lean`,
`docs/reports/C1_fast_checker.md`. Idea tomada de `hex` (ver §7).

**IsDiagRect, diagEntry, freeRank, torsionInvariants** — `IsDiagRect D`: todo lo que no está en la diagonal es 0;
`diagEntry D j = D j j` (o `0` si `j ≥ m`: generador libre); `freeRank` = #`{j : dⱼ = 0}`; `torsionInvariants` = lista de
`|dⱼ| > 1`. [repo] `SNFCert/Core.lean:35–51`. Ojo (C5): `torsionInvariants` son factores invariantes solo si `D` cumple
la cadena de divisibilidad; si no, es una lista de órdenes (`diag(2,3)` da `[2,3]`, no `[6]`).

**Teorema 1** `coker_equiv_pi_zmod` — `U A V = D`, `U,V` unimodulares ⇒ `Coker A ≃+ Π j, ZMod |dⱼ|`. [repo]
`SNFCert/Core.lean:157`. Esquema de la prueba: `NOTES.md` ("Proof sketches").

**Teorema 2** `coker_equiv_free_prod_torsion` — `Coker A ≃+ ℤ^{freeRank} × Π ZMod (torsionInvariants)`. [repo]
`SNFCert/Torsion.lean:154`.

**Certificate.sound** — `check = true ⇒ Nonempty (Coker A ≃+ …)`. [repo] `SNFCert/Checker.lean:91`.

**Notación de divisores** — `(ℤ/2)^5 × ℤ/4` está escrito en *divisores elementales* (potencias de primo), como el paper;
la lista de invariantes de Lean para el mismo grupo es `[2,2,2,2,2,4]`. [repo] `docs/paper_notes/00_LEEME.md`.

**`decide +kernel`** — Evalúa una proposición decidible directamente en el kernel de Lean (sin `native_decide`, que añade
un axioma). Es la forma de "certificar" cómputo pesado. [repo] `CLAUDE.md` (Hard rules).

**Base de confianza** — Kernel de Lean, Mathlib, los *enunciados* que se leen (`check`, `S3_group`, `BCModel`…) y los
axiomas estándar `propext, Classical.choice, Quot.sound`. [repo] `NOTES.md` ("Trust / gaps"), `SNFCert/Axioms.lean`.

---

## 2. Grupos de Burnside combinatoriales (el paper)

Todo lo de esta sección con [PDF] se refiere a Tschinkel–Yang–Zhang, *Combinatorial Burnside groups*, arXiv:2112.12801
(19 págs.). Resumen en español de la idea geométrica: `docs/paper_notes/00_LEEME.md`.

**H^∨ (grupo de caracteres)** — Para `H` abeliano finito, `H^∨ = Hom(H, ℂ^×)`, escrito **aditivamente** (`b+b'`, `−b`,
`0` = carácter trivial). [PDF §3]. En el código: funciones `H → ZMod D` con `D` = exponente de `G`. [repo]
`SNFCert/BC/Char.lean`, `docs/spec/bc_definition.md` §2.

**Conjugación b^g** — `g ∈ N_G(H)` actúa en `H^∨` por `b^g(h) = b(g⁻¹ h g)`. [repo] `docs/spec/bc_definition.md` §1;
el paper solo dice "la imagen de β por conjugación por g" [PDF §4, (C)].

**Z_G(H), N_G(H)** — centralizador / normalizador. `Y` con `H ≤ Y ≤ Z_G(H)`. [PDF §4]

**Símbolo (H,Y,β)** — `H ≤ G` abeliano (≠ 1), `Y` con `H ≤ Y ≤ Z_G(H)`, `β = (b₁,…,b_r)`, `1 ≤ r ≤ n`, cada `bᵢ ≠ 0`, los
`bᵢ` **generan** `H^∨`; `β` es un multiconjunto (relación (O)). [PDF §4]. Lean: `SNFCert/BC/Model.lean` (`Sym`, `symbols`).
`SC_n(G)` = grupo abeliano libre sobre los símbolos. Para `H = 1` no hay símbolos (E14 de R4).

**Relaciones** `BC_n(G) = SC_n(G) / ⟨(C),(V),(B2)⟩` [PDF §4, Def. de Kresch–Tschinkel [12, Def. 8.1]]:

* **(O)** reordenar `β` no cambia el símbolo.
* **(C)** `(H,Y,β) = (gHg⁻¹, gYg⁻¹, β^g)` para todo `g ∈ G`. Lean: `relC`. (Spec D2: para *todo* `g`, no solo generadores.)
* **(V)** vanishing: `(H,Y,β) = 0` si `b₁+b₂ = 0` para dos caracteres de `β`. **Lectura por posiciones** (dos posiciones
  `i<j`, valores iguales permitidos). R4 §6.2 (E3) muestra que el §6.5 del paper *obliga* esa lectura (si no, todo símbolo con
  `H = C₂²` se anularía y no saldría `B₂([H₂,H₂]) = (ℤ/2)²`). Lean: `relV`.
* **(4.1)** si `b₁ = b₂`: `(H,Y,(b₁,…,b_r)) = (H,Y,(b₂,…,b_r))` (borra una copia). [PDF §4]
* **(B2) / (4.2) blow-up** si `b₁ ≠ b₂`: con `β₁ = (b₁−b₂, b₂, …)`, `β₂ = (b₁, b₂−b₁, …)`,
  `H̄ = ker(b₁−b₂) ⊆ H`, `β̄ = β|_{H̄}`:
  `(H,Y,β) = (H,Y,β₁) + (H,Y,β₂)` si algún `bᵢ ∈ ⟨b₁−b₂⟩`, y `… + (H̄,Y,β̄)` en caso contrario. [PDF §4, (4.2)]
  Lean: `relB2`, `SNFCert/BC/Model.lean:103–134`. Verifiqué (V1 en `results_table.md`) que el signo `+` de `Θ₂`
  a la derecha, el mismo `Y` y la condición "ningún `bᵢ ∈ ⟨b₁−b₂⟩`" coinciden con los `REVIEW:` de `Model.lean` (R4 §6.3 hizo lo mismo).

**Θ₁, Θ₂** — Θ₁ = `(H,Y,β₁)+(H,Y,β₂)`; Θ₂ = `(H̄,Y,β̄)`, el término extra "de corrección". [PDF §4]. **Debilidad de las
pruebas (C8 F1):** casi todos los cokernels de la tabla de la spec no ven Θ₂ (da el mismo grupo abstracto con y sin él).
Solo C₃×C₃, C₂×C₄ (n=2) y C₂×S₃ (n=2) lo distinguen a nivel de retículo de relaciones.

**Condición lateral / Lema B** — Para caracteres `b, δ` de `H` abeliano finito: `b|_{ker δ} = 0 ⇔ b ∈ ⟨δ⟩`. El paper lo usa sin
enunciarlo (R4, E5); es dualidad de Pontryagin. En Lean ya es teorema *general para el modelo*: `side_condition_iff`
(`SNFCert/BC/SymbolFacts.lean:423`, C9-T3) y `mem_charSpan_iff` (`SideCondition.lean:436`). El enunciado abstracto sobre
`AddChar`/`Circle` (L6 de R4) **no** está hecho.

**(4.3)** — `(H,Y,β) = 0` si hay `I ≠ ∅` con `Σ_{i∈I} bᵢ = 0`. [PDF §4], atribuido a [8, Prop. 4.7] (otro paper, no leído
por nadie en este repo). El modelo de Lean **no** lo impone; R4 §5.2 comprobó en 25 casos que no cambia el retículo.

**Proposición 4.1** — `BC_n(G) = 0` para `n ≫ 0`; la prueba da `n ≥ ℓ + a − 1` (ℓ = orden máximo de un elemento, `a` = orden
máximo de un subgrupo abeliano). [PDF §4] (la cota explícita `ℓ+a−1` la deducen las notas del estudiante; R3 §7: nunca es
ajustada, razón mediana ≈ 5.7).

**cd(G), cd_ℚ(G)** — `cd(G) = min{n : BC_m(G) = 0 ∀ m > n}` [PDF (4.4)]; `cd_ℚ` con `BC_m ⊗ ℚ`.

**Conjetura 4.2** — [PDF §4, texto exacto]: *"Sea `G` finito y `H ⊆ G` un subgrupo abeliano **maximal**. Entonces
`cd(G) ≤ log₂|H|` y `cd_ℚ(G) ≤ log₃|H| + 1`."* Variantes del repo:
* **literal entera**: falla (datos): C₃ (`BC₂=ℤ`), S₃ (`BC₂=ℤ/2`), C₇ (`BC₃=ℤ/2`) y, en la tabla de R3, 8 *nombres* de grupo
  = 7 tipos de isomorfía (C₃, S₃=D₃, C₇, D₇, C₇⋊C₃, AGL(1,7), PSL₂(7)), todos con `a(G) ∈ {3,7}` — verificado en V10.
  "maximal" hay que leerlo como "de mayor orden" (R3 §5; con "maximal por inclusión" falla incluso `D₇`).
* **4.2′ (R3)**: `cd(G) ≤ ⌊log₂(a(G)+1)⌋`, sin violaciones en 256 grupos (cotas inferiores de cd). CONJETURA.
* **reparada (R5)**: `cd ≤ ⌈log₂|H|⌉` (0 violaciones, V10).
* **racional**: `cd_ℚ ≤ log₃|H|+1`; sin violaciones, justa en 3-grupos. CONJETURA.
* **Probado (R5 Teo. 2, a mano)**: `B_n((ℤ/2)^r) = 0` para `n > r` ⇒ `cd((ℤ/2)^r) ≤ r`. Ver `results_table.md`.

**BC′_n(G), (B2′)** — Mismo `SC_n(G)` pero con la relación de blow-up **sin Θ₂** (y (5.1) para `b₁=b₂`). [PDF §5]

**B_n(H), S_n(H)** — `S_n(H)`: multiconjuntos de `n` caracteres (con ceros permitidos como relleno) que generan `H^∨`;
`B_n(H) = S_n(H)/(relaciones)`, grupos de Kontsevich–Pestun–Tschinkel [7]. **Definición operativa** (R4 E1–E2): (D) `(b,b,…) = (0,b,…)`
para `b≠0`; (V) `(b,−b,…) = 0` para `b≠0`; (B) `(b₁,b₂,…) = (b₁−b₂,b₂,…) + (b₁,b₂−b₁,…)` solo si `b₁ ≠ b₂` **y ambos ≠ 0**.
Leído literalmente, el (B) impreso en [PDF §3] daría `β = 2β` con dos ceros: el paper necesita esa corrección (pregunta 2 a los
autores, `docs/paper_notes/06_questions_for_authors_EN.md`).

**C_{(H,Y)}, B_n([H,Y]), Lema 5.1** — `C_{(H,Y)}`: `β = β^g` para `g ∈ N_G(H) ∩ N_G(Y)`. Lema 5.1 [PDF §5]:
`B_n([H,Y]) ≅ B_n(H)/(C_{(H,Y)})`, donde `[H,Y]` es la clase de `G`-conjugación del par.

**Función de Möbius μ** — En el poset 𝓗 de subgrupos abelianos: `μ(H,H)=1`, `μ(H″,H) = −Σ_{H″⊆H′⊊H} μ(H″,H′)`. [PDF §2, (2.1)]
Formalizada en Lean sobre posets finitos: `SNFCert/Roadmap/Mobius.lean` (`phi_psi`, `psi_phi`, `mu_map`).

**Weisner / Lema 2.1** — Para `H″ ⊆ H′ ⊊ G` abelianos: `Σ_{H∩H′=H″} μ(H,G) = 0`. [PDF §2] Es el "dual de Weisner" en retículos.
Lean: `weisner_inf`, `lemma_2_1`, `lemma_2_1'` (`Mobius.lean:164,189,199`). **Corolario 2.2** [PDF §2]: solo se usa en Prop. 6.2; no formalizado (L1b).

**Ψ, Φ** — `Ψ(H,Y,β) = Σ_{H′⊆H} (H′,Y,β|_{H′})′` (suma de restricciones, con la convención "0 si `β|_{H′}` tiene un cero") y
`Φ(H,Y,β)′ = Σ μ(H′,H)(H′,Y,β|_{H′})`: inversas mutuas. [PDF §5]

**Teorema 5.2 vs definición directa** — *Teorema 5.2* [PDF §5]: `Ψ` induce `BC_n(G) ≅ BC′_n(G) = ⊕_{[H,Y]} B_n(H)/(C_{(H,Y)})`
(Lema 5.1). El código Julia lo implementa como `bc`; la definición con (C),(V),(B2)+Θ₂ sobre símbolos es `bc_direct` en Julia, `audit_bc_py.py`
en Python y `SNFCert/BC/Model.lean` en Lean. **Las matrices de `certs/` (S₃,S₄,C₂×S₃,A₅,D₅,D₇,S₅,S₆) son de la ruta Teorema 5.2** (bloques pequeños,
p. ej. 591×259 para S₆); **`BCModel` en Lean es la definición directa** (matrices grandes, 542×107 para S₄). Que ambas dan el mismo grupo:
V3/V7 y R3 §3(c) (63/63 casos computacionales), y en Lean `thm52_{S3,S4,C2S3}_iso_BCModel` (`SNFCert/Roadmap/Thm52Cross.lean`),
que solo dicen "isomorfos como grupos abstractos", no que `Ψ` lleve una presentación en la otra (R4 §1).

**Dihedral D_p, fórmula del paper** — [PDF §6.2], "experimentos sugieren": para `p ≥ 5` primo,
`BC₂(D_p) = ℤ^{(p−5)(p−7)/24} × (ℤ/2)^{(p−3)/2} × ℤ/((p²−1)/12)`. Sin demostración en el paper; R5 la reduce a cinco enunciados S1–S5.

**Heisenberg He_p, C₂×S₃ = D₆, S_m, A₅, …** — ejemplos de [PDF §6.2–§6.5]; ver `results_table.md`.

**B_n(𝔽_p^r), fórmula (6.1)** — Para `G` abeliano: `BC_n(G) = ⊕_{H″⊆H′⊆G} B_n(H″)`. Para `G = 𝔽_p^r`, `B_n(G)=0` si `n<r`. [PDF §6.1]

**Problema 6.1** — [PDF §6.1, texto exacto]: *"Determinar la **estructura de anillo** de `BC_*(G)`, `G = 𝔽_p^r`."*
**Ojo:** los informes R5/R6 llaman "Problema 6.1" a la estructura de módulo `GL_r(𝔽_p)` sobre `B_n(𝔽_p^r)`. Eso viene de las notas
del estudiante (`docs/paper_notes/07_modulo_GL.md`, que dicen que Tschinkel pidió explorarlo; **no verificado por mí**); el
Problema 6.1 literal es la estructura de anillo, que las notas dicen que "ni siquiera se planteó computacionalmente" (07 §0, ítem 8).
La Proposición 6.2 del paper da el producto para `G` abeliano en el modelo BC′.

**KPT / Γ(n,G)** — [repo] R3 §6 cita la introducción del paper: `B_n(G)⊗ℚ = H₀(Γ(n,G), F_n)⊗ℚ` (Kontsevich–Pestun–Tschinkel). No lo leí en el PDF.

---

## 3. El modelo de `BC_n(G)` dentro de Lean (tareas C2, C7, C9)

**REVIEW:** — Prefijo de docstring de toda definición/enunciado que el estudiante debe leer contra el paper o la spec (regla 2 de `CLAUDE.md`).
Lista completa en `docs/reports/C2_bc_model.md` ("What the student must review") y C9.

**GroupEnum / GTab** — Un grupo finito de Mathlib + una lista completa sin repeticiones de sus elementos (`GroupEnum`) y la tabla de multiplicación
sobre índices (`GTab`, `tab_spec` probado). [repo] `SNFCert/BC/Group.lean`.

**BCModel n E** — `PresentedGroup (relationRows).length (symbols).length relationRows` = `Coker` de la matriz de relaciones construida por
las funciones `symbols`, `relC`, `relV`, `relB2`. [repo] `SNFCert/BC/Model.lean:148`.

**Oráculo (oracle)** — Lista de símbolos de la definición directa producida por Julia (`bc_direct`) en `certs/oracle/*.txt`; el test
diferencial compara por igualdad de multiconjuntos de líneas con la salida de Lean (`scripts/run_symbol_tests.sh`). Iguales para
S₃ (n=2,3), C₃, S₄, C₂×S₃ (n=2). [repo] C2.

**Cómputo por etapas (staged) / literales generados** — Para S₄ y C₂×S₃ el kernel no evalúa el modelo de una vez (memoria): un generador
no confiable escribe literales y Lean prueba `cómputo = literal` pieza a pieza con `decide +kernel`, y teoremas de pegado (probados)
reconstruyen el enunciado sobre las funciones originales. [repo] `docs/reports/C7_bc_step_e.md`, `SNFCert/BC/Stage*.lean`.

**rowLattice, limpieza, forma declarativa** — C9: el retículo de relaciones no cambia al normalizar/eliminar filas
(`rowLattice_dropTrivialRows`), y es el generado por un conjunto *declarativo* de relaciones cuantificadas
(`GTab.declRels`, `lattice_decl`, `BCModel.equivDecl`). [repo] `SNFCert/PresentedLattice.lean`, `SNFCert/BC/Clean.lean`, `Declarative.lean`.
**Sigue siendo código** (no probado completo/correcto): la lista de símbolos (subgrupos, `Y`, caracteres, multiconjuntos).

**Agujero `colOf`** — Si una relación mencionara un no-símbolo, el término se pierde en silencio (C2 desviación 6, C8 F2). Cerrado
por prueba de kernel para S₄ y C₂×S₃ (`chunks_inRange`) y como test para otros; no hay prueba general.

**Incidente S₆ en vez de C₂×S₃** — `NOTES.md`: un generador `(1 6)(2 5)(3 4)` partido en tres transposiciones produjo `BC₂(S₆)`
(`591×259`, `(ℤ/2)³¹×(ℤ/4)³×ℤ/8`). La aserción de Julia contra el valor del paper lo detectó; Lean no habría podido. Es el ejemplo para explicar
por qué hace falta que Lean defina `BC_n(G)`.

---

## 4. Representaciones: lo que usan R5/R6

Estas entradas son sobre todo **[estándar]** (de memoria); R5 §1 y R6 §1/§5 declaran explícitamente que los hechos estándar fueron *recordados, no re-leídos*.

**GL_r(𝔽_p) actuando en B_n(𝔽_p^r)** — `Aut(G) = GL_r(𝔽_p)` actúa en `H^∨` (por la contragrediente `g ↦ g^{-T}`, convención de R6 §3) y por tanto
en todo `BC_n(G)`. [repo] `docs/paper_notes/07_modulo_GL.md` §2–§4; `scripts/modcert/bn.py`. Trampa de convención (anti-homomorfismo
fila/columna): R6 §3, `actionMap_mul`.

**Borel B, parabólico P_m** — Subgrupo triangular superior / estabilizador de una bandera parcial. [estándar] R5 Teo. 6.3 reduce la multiplicidad
de la serie principal `Ind_B^G(χ₁⊗χ₂)` a la dimensión de un espacio `S(χ,ε)` de "símbolos en `𝔽_p²∖0`".

**Serie principal, cuspidales, Steinberg St** — Irreducibles de `GL₂(𝔽_p)`: unidimensionales `χ∘det`, `St⊗χ` (dim `p`), series principales (dim `p+1`),
cuspidales (dim `p−1`). [estándar; R5 §1 RECALLED]. `St` = módulo de Steinberg, de dimensión `p^{r(r−1)/2}` en `GL_r(𝔽_p)`.

**Módulo de Steinberg (definición usada en R6)** — `St_ℓ := 𝔽_ℓ[G]·e ⊂ 𝔽_ℓ[Flags]`, `e = Σ_{w∈S_r} sgn(w)[⟨e_{w1}⟩<⟨e_{w1},e_{w2}⟩<…]` (clase del apartamento);
es `H̃_{r−2}` del edificio de Tits (Solomon–Tits). [repo] R6 §4.3, que lo **leyó** en arXiv:2605.06499 (Def. 2.4–2.5, Teo. 2.6); la dimensión se comprueba instancia por instancia.
Cuidado (R6): "St es el único simple de dimensión `|G|_p`" es **falso** para `GL_r(𝔽_p)`, `p>2` (St⊗χ(det) tiene la misma dimensión).

**Torcido por det (St⊗det)** — Resultado de R6: `B_3(𝔽_3²)⊗𝔽₃ ≅ St⊗det` y `B_4(𝔽_3³)⊗𝔽₃ ≅ St⊗det`, no `≅ St` (certificado + traza). Para `p=2`, `det` es trivial.

**Carácter ordinario / reducción mod ℓ** — Carácter en característica 0 vs módulo `M⊗𝔽_ℓ`. R6 usa `ℓ = p` (modular, el interesante) y `ℓ ≠ p` con
`ℓ ≡ 1 (mod exponente)` coprimo con `|G|` ("ordinario", sin extensión de cuerpo): solo un enunciado sobre `M⊗𝔽_ℓ`, no sobre `M⊗ℚ`.

**Carácter de Brauer, matriz de descomposición** — Carácter de Brauer de un `𝔽_ℓ G`-módulo: función en los elementos `ℓ`-regulares que levanta valores propios a
raíces de la unidad en ℂ. La matriz de descomposición expresa la reducción mod ℓ de cada irreducible ordinario en irreducibles modulares. [estándar]
**No hay nada de esto en el repo ni en Mathlib** (R6 §5, grep: ausentes). Es la herramienta natural para el siguiente paso (ver `open_questions.md` §C).

**Serie de composición, Loewy** — Cadena `0 ⊂ M₁ ⊂ … ⊂ M` con factores simples; R6 certifica *una* cadena (dimensiones de factores), no la serie de Loewy/radical.

**MeatAxe y criterio de Norton** — Algoritmo de Parker para decidir irreducibilidad de módulos sobre cuerpos finitos. **Norton**: si `a` en el álgebra generada tiene
`ker a = ⟨v⟩` y `ker aᵀ = ⟨w⟩`, y `v` genera `V` y `w` genera `V*` bajo el grupo, entonces `V` es irreducible. [repo] R6 §4.2 da *su propia* prueba;
está probado en Lean sobre cualquier cuerpo: `SNFCert/Modular/Norton.lean:50` (`norton`). Las referencias a Parker/Holt–Rees las da R6 **de memoria** (no leídas).

**Certificados A, B, St (R6)** — A: la acción desciende (`R·P_g = X_g·R`); B: cadena de composición + Norton por factor; St: isomorfismo explícito con
`St_ℓ` y un vector cuya `U`-órbita genera. Verificador: `python3 -m scripts.modcert.check_all` (V8). Lean: `SNFCert/Modular/*.lean`.

**Proyectivo / U-libre** — Un `𝔽_pG`-módulo proyectivo tiene dimensión divisible por `|G|_p`; y es proyectivo ⇔ su restricción a un `p`-Sylow `U` es libre. [estándar]
R6 §6 (Q2) lo usa como criterio: B_n es U-libre exactamente en los casos tipo Steinberg de la tabla. CONJETURA.

**Peter–Weyl, reciprocidad de Frobenius** — Descomposición `Fun(G) = ⊕ π^*⊗π` y `Hom_G(Ind_B ψ, V) = Hom_B(ψ, V)`; base de R5 §6.3. [estándar]

**Curvas modulares X₁(N), X₀(N), Γ₁(N)** — `Γ₁(N) ⊂ SL₂(ℤ)` (matrices ≡ `(1 *; 0 1)` mod N), `X₁(N)` su curva modular compacta, de género `g(X₁(N))`;
para `p` primo `g(X₁(p)) = (p−5)(p−7)/24` y `g(X₀(p)) = ⌊(p+1)/12⌋ − [p≡1 mod 12]`. [estándar; R5 §1 RECALLED, no verificado contra tablas]. En el repo: conjeturas
numéricas `rank B₂(ℤ/p) = (p−1)/2 + g(X₁(p))`, `rank B₃(ℤ/p) = g(X₁(p))`, `mult(St⊗χ) = g(X₀(p)) + [χ impar]` (R3, R5). La conexión viene de que la relación (B) sobre `𝔽_p`
es una ecuación de tres términos tipo Manin/Lewis (R5 §3.3, observación, no prueba).

**Símbolos modulares / coinvariantes** — `B_2(ℤ/N)⊗ℚ` se identifica (heurística de R3 §6 y R5 §6.5b) con un espacio de símbolos de Manin para `Γ₁(N)`; **no probado**.

---

## 5. Herramientas del pipeline

**Julia/OSCAR/GAP** — Búsqueda no confiable. El repo público `JuanCaGC/combinatorial-burnside-groups` (commit `055d1b5`, `bc/BurnsideC.jl`) implementa `bc` (Teo. 5.2) y `bc_direct`.
No están instalados en la nube (R2: OSCAR no instalable por la política de red). [repo] `CLAUDE.md` regla 4.

**`scripts/bc52.py`** — Teorema 5.2 en Python puro (R3); validado con 185 checks (V2). **`scripts/audit_bc_py.py`** — definición directa en Python, escrita solo desde la spec (C8).
**`scripts/modcert/`** — álgebra lineal exacta sobre 𝔽_ℓ, MeatAxe-like, certificados Norton/Steinberg (R6).

**hex** — `leanprover/hex` / `kim-em/hex-dev`: biblioteca (no publicada) de SNF verificada con el mismo diseño de certificado; en C3 compila con nuestra toolchain y acepta
nuestros certificados; se usa solo como verificación cruzada. [repo] `docs/related_work.md`, `docs/reports/C3_hex_probe.md`.

**Etiquetas de los informes** — PROVED (prueba escrita en el informe, o `lake build` verde), COMPUTED (un programa lo dice), CONJECTURE, READ (de una fuente nombrada), RECALLED
(recordado, sin verificar), MEASURED (comando ejecutado, citado). Reglas comunes: `tasks/R0_common.md`.
