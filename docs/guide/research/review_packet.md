# Paquete de revisión de los enunciados `REVIEW:` (D1)

Para Juan Camilo (progress check **25 nov 2026**, entrega **9 dic 2026**). Escrito por una sesión de IA (Claude) el 5 nov 2026 sobre `master` = `103a96d`; **solo documentación**: no se editó Lean y no se corrió `lake build`.

**Estado de la revisión (2 dic 2026): terminada.** Las 160 entradas numeradas y las 14 filas del Apéndice A llevan el veredicto de aprobación del estudiante en su línea `Veredicto` o en su fila, con el alcance (descripción matemática, no las pruebas de Lean), la fecha y su respuesta literal. El resumen está en `docs/STATUS.md` §4 y el registro de la conversación en `docs/reports/guided_statement_review_2026_11_11.md`.

**Qué es y qué no es.** Es una guía para que *tú* puedas revisar los enunciados (regla 2 de `CLAUDE.md`). **No afirma que ningún enunciado sea correcto.** Cada entrada dice qué dice el enunciado en matemáticas, a qué parte del paper/spec corresponde y dónde se escondería un error; el veredicto es tuyo. Etiquetas de procedencia: **LEÍDO** = leí el código/papel en esta sesión; **ESTIMACIÓN** = número mío sin medir. El paper se leyó en `arxiv.org/pdf/2112.12801` (v. descargada hoy, §4 pp. 5–6) y en `docs/paper_notes/`; se cita como máximo una frase corta, el resto es paráfrasis.

## 1. Recuento y cómo reproducirlo

* Líneas con `REVIEW` bajo `SNFCert/` (solo hay archivos `.lean` con esa palabra; en otras mayúsculas/minúsculas no aparece nada más): **162**. (Actualizado el 2 dic 2026; eran 153 el 11 nov y 134 antes. Las entradas R001–R160 son estas más las del Lema 5.1.)
* Docstrings/comentarios distintos que las contienen: **151** (`SNFCert/Lib/BCCert.lean` tiene dos líneas con `REVIEW` en la misma docstring: 274 y 281). `SNFCert/DpCerts/Interior.lean` también: 7 y 8, la segunda por la palabra «UNREVIEWED»). Cada uno tiene un identificador `R001`…`R151` en este paquete; R134–R151 se añadieron el 11 nov 2026 (final de la sección 5).
* Reproducir el recuento (entre comillas simples; en zsh los globs sin comillas fallan):

```bash
grep -rn --include='*.lean' 'REVIEW' SNFCert | wc -l
```

```bash
grep -rn --include='*.lean' 'REVIEW' SNFCert | cut -d: -f1 | sort | uniq -c
```

* Comprobar que este paquete cubre el 100 % (cada `archivo:línea` aparece en el documento y esa línea sigue conteniendo `REVIEW`; si el código se mueve, falla):

```bash
python3 scripts/review_packet_check.py
```

Por tipo: definición: 81, enunciado (teorema): 35, comando: 3, puente modelo↔R7: 27, solo menciona REVIEW: 5.

Por área:

| área | docstrings |
|---|---:|
| puente modelo ↔ R7 (B2–B6c) | 52 |
| definición del modelo `BC/` (Group, Char, Model, Declarative, SymbolFacts) | 34 |
| comandos y certificados (`Cert/`, `Lib/`, `Sparse/`) | 24 |
| R7 (Teorema 5.2 abstracto) y B1 | 14 |
| parte modular (R6/R8) | 9 |
| añadidas el 11 nov 2026: corolarios abstractos, `theorem52_mk`, `DpCerts/`, `Thm52CrossMore` | 18 |

**Siglas.** *Modelo* = `BCModel n E` (`SNFCert/BC/`), el grupo calculable que usan los certificados. *R7* = la formalización abstracta del paper (tarea R7, `SNFCert/Roadmap/Thm52*.lean`: símbolos con subgrupos de Mathlib y caracteres `G → Circle`; relaciones (C), (V), (4.1), (4.2) con `Θ₂`). *B1–B6c* = las tareas del puente modelo ↔ R7 (`SNFCert/Roadmap/…Bridge…`). *P1* = la parte «matriz + certificado ⇒ grupo». `tc` = `toCircle` (carácter del modelo ↦ función `G → Circle`). Dos nombres se repiten en archivos distintos (`Sym`, `Rel`, `relC`): el nombre de archivo entre paréntesis en cada entrada los distingue.

**Aviso sobre lo que cuenta como «hit».** El grep cuenta la palabra, no la intención: 3 de las entradas solo *mencionan* `REVIEW` y no son un enunciado: R048 (comentario de módulo de `BCGeneric.lean`), R078 (comentario de módulo de `CharBridge.lean`) y R089 (comentario de módulo de `Mobius.lean`, que dice lo contrario: «nada aquí es una definición `REVIEW:`»). Están en el inventario para que el recuento sea 100 % y se marcan «solo menciona REVIEW». Además, 3 entradas son parte del *enunciado de un comando* (`#snf_cert`, `#bc_auto`, `#bc_cert`): léelas como enunciados. Ver también «Límites» al final.


## 2. Orden de lectura recomendado (15 bloques «imprescindibles»)

Tiempos: **estimación mía** (minutos, ±factor 2; no medidos). Los bloques M1–M15 contienen 72 de las 133 entradas; el resto está agrupado por archivo en la sección 5.

| # | bloque | entradas | min (est.) | qué se juega |
|---|---|---|---:|---|
| M1 | Los símbolos de `BCModel`: `Sym`, `generates`, `symbolsOfH`, `symbols` | R023, R024, R025, R026 | 20 | Paper §4 «Definitions»: `H` abeliano, `Y` entre `H` y `Z_G(H)`, `β` de `r ≤ n` caracteres no triviales que generan `H^∨`. |
| M2 | Relaciones (C) y (V) del modelo: `relC`, `relV` | R027, R028 | 25 | (C) para todo `g`; (V) por **posiciones**. |
| M3 | Relación (B2) del modelo: `relB2` (con la sección 3 de este documento) | R029 | 45 | El punto central: (4.1), (4.2) con `Θ₂`. |
| M4 | `relationRows` y `BCModel` (el grupo) | R030, R031 | 10 | `ℤ^{símbolos}` módulo el espacio fila. |
| M5 | Grupos, subgrupos, centralizador, caracteres: `Chr.val`, `isHom`, `chars`, `GroupEnum`, `tab`, `exponent`, `subgroups`, `isAbelian`, `cent`, `ysOf` | R001, R002, R003, R016, R017, R018, R019, R020, R021, R022 | 40 | Spec §2: tablas, `D` = exponente, `H^∨ = Hom(H, ℤ/D)`. |
| M6 | R7: carácter y símbolo abstractos: `IsChr`, `Sym`, `Sym.restr` | R127, R128, R129 | 25 | Paper §3–4 con `Circle`; «generar `H^∨`» como núcleo común trivial. |
| M7 | R7: relaciones abstractas: `Sym.conj`, `relC`, `relBC`, `theta`, `B2Ctx`, `Rel` | R121, R122, R123, R124, R125, R126 | 35 | Paper (C), (V), (4.1), (4.2), (B2′). Aquí se decide si R7 *es* el paper. |
| M8 | El diccionario modelo ↔ R7: `Rel` (SymBridge2), `symOfModel`, `colEquiv` (y `symbolsEquiv`, sin etiqueta, apéndice A) | R119, R120, R093 | 25 | B6a/B6b-1: una columna por símbolo abstracto. |
| M9 | Los lemas que igualan (4.2) abstracta y `relB2` (B6b-1/B6c; con la sección 3) | R097, R098, R099, R100, R102, R103, R104, R105, R106, R111, R112, R113, R114 | 45 | `mem_relB2`, `B2_abs_to_model_ord`, `theta_b2_pos/neg` (estos dos sin etiqueta, apéndice A). |
| M10 | El puente general: `abstractEquivGeneral`, `bridge_general`, `bridge_general_prime`, `map_relBC_eq_rowLattice`, `map_relBC_eq_rowSpan` | R066, R067, R068, R095, R096 | 20 | `BC_n(G)` (R7) ≃ `BCModel n E`. |
| M11 | `Certificate.sound` (sin etiqueta, apéndice A) y los tipos de certificado: `SparseMat.toMat`, `SparseCertificate` | R132, R133 | 25 | P1: matriz + certificado ⇒ grupo. |
| M12 | `#snf_cert … target`: comando y los cuatro enunciados `*_target`/`*_list` | R035, R040, R041, R042, R043 | 25 | L6: el teorema habla de la matriz del usuario. |
| M13 | `#bc_cert` y el teorema genérico: `bc_table_dense`, `bc_table_sparse`, comando, `bc_of_check`, `bc_of_table_data` | R045, R046, R047, R049, R050 | 25 | F4/L4: el modelo calcula la matriz; el archivo solo da el certificado. |
| M14 | Grupo desde una tabla de Cayley: `FinGroupTable`, `IsGroupTab`, `Carrier`, `instGroup`, `enum` | R051, R052, R054, R055, R056 | 15 | L3: axiomas de grupo sobre índices. |
| M15 | Completitud de caracteres y subgrupos (B3/B4): `zeta`, `IsListOf`, `toCircle`, `toCircle_surjective`, `chars_bridge`, `subgroups_complete` | R079, R080, R081, R084, R088, R118 | 25 | El enlace listas ↔ subgrupos/caracteres de Lean. |

Total de M1–M15: ≈ 405 min ≈ 6.8 h (estimación), **más** la sección 3 (≈ 60 min si la haces con lápiz y papel). Orden: M1→M5 (el modelo), M6→M7 (R7), M8→M9 (el puente de (4.2), con la sección 3 abierta), M10, luego M11–M15 (los comandos y los enunciados de certificados).

Además hay una lista de **declaraciones sin etiqueta `REVIEW` que también forman parte de lo confiado** (`Certificate.sound`, `symbolsEquiv`, `theta_b2_pos/neg`, …): sección 4 (apéndice A).


## 3. Sección dedicada: la relación (4.2) del paper contra `relB2`

Objetivo: que puedas, con lápiz, comparar **(a)** el texto del paper, **(b)** el código de `relB2` (`SNFCert/BC/Model.lean:114–135`, R029), **(c)** la versión abstracta de R7 (`Rel.b2`, `theta`, `B2Ctx`) y **(d)** los lemas que las igualan. Nada de lo que sigue afirma que (a)=(b)=(c); señala dónde mirar.

### 3.1 (a) El paper (arXiv:2112.12801 §4, p. 6) — paráfrasis

Para un símbolo `(H, Y, β)` con `β = (b₁, …, b_r)` y **dos caracteres iguales** `b₁ = b₂`, la relación (4.1) lo identifica con el símbolo que olvida una de las dos copias. Si `b₁ ≠ b₂` (relación (4.2)) se define

* `β₁ := (b₁ − b₂, b₂, b₃, …, b_r)` (la **primera** posición pasa a `b₁ − b₂`),
* `β₂ := (b₁, b₂ − b₁, b₃, …, b_r)` (la **segunda** posición pasa a `b₂ − b₁`),
* `H̄ := ker(⟨b₁ − b₂⟩) ⊆ H` — el paper escribe el núcleo de *subgrupo generado*, que debe leerse como el subgrupo de `H` donde se anula el carácter `b₁ − b₂` (`docs/paper_notes/02_el_paper.md` §7 ítem 5),
* `β̄ := β|_{H̄}` (cada carácter restringido a `H̄`).

Entonces `(H,Y,β) = Θ₁` si algún `b_i` pertenece a `⟨b₁ − b₂⟩` (subgrupo del grupo de caracteres generado por `b₁−b₂`), y `(H,Y,β) = Θ₁ + Θ₂` en caso contrario, con `Θ₁ = (H,Y,β₁) + (H,Y,β₂)` y `Θ₂ = (H̄, Y, β̄)`. El paper no dice «para las dos primeras posiciones», lo dice «para `b₁, b₂`»; que valga para **cualquier par de posiciones** es la lectura vía (O) (reordenar), `02_el_paper.md` §4.2 comentario 1. (Frase del paper, la única citada: «`H̄ := ker(⟨b₁ − b₂⟩)`».)

Hechos matemáticos estándar usados por el modelo (spec §1): para caracteres `b, δ` de un abeliano finito `H`, `b|_{ker δ} = 0 ⇔ b ∈ ⟨δ⟩`; por eso «ningún `b_k ∈ ⟨δ⟩`» ⇔ «`β|_{H̄}` no tiene ceros» (Lema B, `docs/paper_notes/01_prerequisitos.md`); y `H̄ ≤ H ≤ Y ≤ Z_G(H) ≤ Z_G(H̄)`, así que `(H̄, Y, β̄)` es un símbolo legal.

### 3.2 (b) El código de `relB2`, línea por línea (LEÍDO; `SNFCert/BC/Model.lean`)

| línea | código | lectura matemática |
|---:|---|---|
| 114 | `def relB2 (D) (syms) (s : Sym) : List SparseRow` | filas de (B2) para el símbolo `s = (H,Y,β)`; `D` = exponente |
| 115–116 | `r := s.β.length`, `col := colOf syms s` | `r` = longitud de `β`; columna de `s` |
| 117 | `(List.range r).flatMap fun i => (List.range r).flatMap fun j =>` | todos los pares de **posiciones** `(i, j)` |
| 118, 135 | `if i < j then … else []` | solo `i < j` (cada par no ordenado una vez; **no** se genera también `(j, i)`) |
| 119–120 | `bi := s.β.getD i []`, `bj := s.β.getD j []` | `b_i`, `b_j`: entradas de la lista **ordenada** `β` |
| 121–122 | `if bi == bj then [[(col, 1), (colOf syms {s with β := eraseAt s.β j}, −1)]]` | (4.1): fila `s − (H,Y,β∖{b_j})` |
| 124 | `δ := csub D bi bj` | `δ = b_i − b_j` (primero menos segundo) |
| 125 | `s1 := {s with β := sortBy lexLt (setAt s.β i δ)}` | `s₁ = (H,Y, β[i := b_i − b_j])` (la posición **`i`** recibe `b_i − b_j`), re-ordenado |
| 126 | `s2 := {s with β := sortBy lexLt (setAt s.β j (csub D bj bi))}` | `s₂ = (H,Y, β[j := b_j − b_i])` (la posición **`j`** recibe `b_j − b_i`) |
| 127 | `base := [(col,1), (colOf syms s1,−1), (colOf syms s2,−1)]` | `s − s₁ − s₂` |
| 128 | `span := charSpan D s.H [δ]` | `⟨δ⟩` como lista de caracteres (cierre de `{0}` bajo `+δ`, `|H|` rondas de combustible) |
| 129 | `if s.β.any span.contains then [base]` | si **algún** `b_k` (cualquier posición, también `i` y `j`) está en `⟨δ⟩`: fila `s − s₁ − s₂` |
| 131 | `Hbar := s.H.filter fun x => Chr.val s.H δ x == 0` | `H̄ = {x ∈ H | δ(x) = 0} = ker δ` |
| 132–133 | `s3 := {H := Hbar, Y := s.Y, β := sortBy lexLt (s.β.map (restrictChr s.H Hbar))}` | `Θ₂ = (H̄, Y, β|_{H̄})`: **`Y` se conserva**, `β` restringido y re-ordenado |
| 134 | `[base ++ [(colOf syms s3, -1)]]` | fila `s − s₁ − s₂ − s₃` (⇒ `s = s₁ + s₂ + Θ₂`: el signo de `Θ₂` en la fila es `−`) |

Correspondencia con el paper cuando `(b₁, b₂) := (b_i, b_j)`: `s₁ ↔ β₁`, `s₂ ↔ β₂` (como multiconjuntos), `s₃ ↔ Θ₂`.

### 3.3 (c) El lado abstracto (R7; LEÍDO; `SNFCert/Roadmap/Thm52Rel.lean`)

* `B2Ctx s s₁ s₂ b₁ b₂ rest Hb` (líneas 40–50, R125): `b₁ ≠ b₂`; `s.β = b₁ ::ₘ b₂ ::ₘ rest`; `s₁.β = (b₁·b₂⁻¹) ::ₘ b₂ ::ₘ rest`; `s₂.β = b₁ ::ₘ (b₂·b₁⁻¹) ::ₘ rest`; `H`, `Y` iguales; `x ∈ Hb ⇔ x ∈ H ∧ b₁ x = b₂ x`. (Notación aditiva del paper → multiplicativa en `Circle`: `b₁ − b₂ ↔ b₁·b₂⁻¹`, `IsChr`, R127.) Aquí **no hay orden de posiciones**: se trabaja con un multiconjunto, y *cualquier* par `(b₁, b₂)` extraído sirve.
* `theta θ s δ Hb` (líneas 35–36, R124): `if θ then (if ∃ c ∈ s.β, ∃ m : ℤ, c = δ^m then 0 else rF s Hb) else 0`. Es decir `Θ₂ = 0` si algún `c ∈ β` es una potencia entera de `δ` (= «`c ∈ ⟨δ⟩`»), y si no es `rF s Hb = (Hb, Y, β|_{Hb})` (`Thm52Sym.lean:142`: cero si `Hb ≰ H` o si alguna restricción es trivial; la «convención del cero» del paper §5.4).
* `Rel.b2` (línea 62–64, R126): `Rel θ (single s 1 − single s₁ 1 − single s₂ 1 − theta θ s (b₁·b₂⁻¹) Hb)`. Es decir, para `θ = true`, `s = s₁ + s₂ + Θ₂`, y para `θ = false` (`BC′`, (B2′) del §5.1) `s = s₁ + s₂`.

### 3.4 (d) La cadena de lemas que iguala (b) y (c)

| lema | dónde | qué dice (resumen) |
|---|---|---|
| `mem_relB2` (R104) | `RelBridgeB2b.lean:54` | las filas de `relB2` son exactamente: (4.1) si `b_i = b_j`; `base` si algún `b_k ∈ ⟨δ⟩`; `base ++ [(col s3,−1)]` si ninguno (`δ = csub bi bj`, `i<j`). Convierte el código en un enunciado. |
| `B2_model_to_abs` (R105), `B2_core` | `RelBridgeB2b.lean:254`, `:177` | cada fila `base` del modelo es `colEquiv (t − t₁ − t₂)` con una instancia `B2Ctx t t₁ t₂ (tc β[i]) (tc β[j]) rest H̄` |
| `B2_abs_to_model` (R106) | `RelBridgeB2b.lean:270` | toda instancia `B2Ctx` viene de una fila `base` del modelo con `i<j`, **posiblemente con `t₁, t₂` intercambiados** (la fila `base` es simétrica) |
| `B2_abs_to_model_ord` (R111) | `RelBridgeOrd.lean:44` | añade en qué orden están `b₁, b₂` respecto de `β[i], β[j]`: `(tc β[i], tc β[j]) = (b₁, b₂)` **o** `(b₂, b₁)` |
| `theta_inv_eq` | `RelBridgeOrd.lean:133` | `theta true t d⁻¹ Hb = theta true t d Hb` (la condición «potencia entera de `d`» es simétrica en `d ↔ d⁻¹`) |
| `theta_b2_kernel` | `RelBridgeOrd.lean:147` | con `δ = csub bi bj`, `theta true t (b₁·b₂⁻¹) Hb = theta true t (tc δ) (ker δ)`, en ambos órdenes |
| `side_iff_theta` | `RelBridgeTheta.lean:224` | «algún `b_k ∈ charSpan … [δ]`» (modelo) ⇔ «algún `c ∈ t.β` es potencia entera de `tc δ`» (R7) |
| `mem_charSpan_iff` | `BC/SideCondition.lean:436` | `charSpan D H [δ]` contiene exactamente los múltiplos de `δ` (la condición del código, con combustible `|H|`, es la matemática) |
| `theta_row_eq` | `RelBridgeTheta.lean:307` | la contribución `Θ₂` de una fila del modelo (nada, o `−col s₃`) es `theta true t (tc δ) (ker δ)` |
| `theta_b2_pos` | `RelBridgeOrd.lean:179` | si algún `b_k ∈ ⟨δ⟩`: `theta true t (b₁·b₂⁻¹) Hb = 0` (fila del modelo = `base`) |
| `theta_b2_neg` | `RelBridgeOrd.lean:190` | si ninguno: `s₃` es símbolo del modelo y `colEquiv (theta …) = vector básico de col s₃` (fila del modelo = `base ++ [(col s₃, −1)]`) |
| `colEquiv_b2_pos/neg` | `RelBridgeAssembly.lean:55`, `:70` | el generador abstracto completo `t − t₁ − t₂ − Θ₂` es la fila del modelo, en cada caso |

Lo que **no** está en esta cadena (y por eso lo lees tú): que `B2Ctx`/`theta`/`Rel.b2` digan lo que dice el paper (3.1 ↔ 3.3). Los lemas solo dicen que el modelo y R7 coinciden.

### 3.5 Los tres lugares donde un desajuste podría esconderse

**(1) `δ` frente a `δ⁻¹` (signo de la diferencia).**
* Paper: `β₁` pone `b₁ − b₂` en la 1.ª posición, `β₂` pone `b₂ − b₁` en la 2.ª. Modelo: `δ = b_i − b_j`; `s₁` pone `δ` en `i`, `s₂` pone `b_j − b_i = −δ` en `j`. R7: `b₁ b₂⁻¹` en `s₁`, `b₂ b₁⁻¹` en `s₂`.
* Por qué importa: si el código usara `b_j − b_i` en `s₁` y `b_i − b_j` en `s₂` (o `δ` en ambas, o `b_i + b_j`), el símbolo `s₁` o `s₂` sería **otro** (p. ej. `{b_j−b_i, b_j, rest} ≠ {b_i−b_j, b_j, rest}`) y la relación sería distinta —probablemente falsa—. En cambio, intercambiar los papeles de `i` y `j` (el par `(j,i)`) deja el par `{s₁, s₂}` igual: `s₁(j,i) = β[j := b_j−b_i] = s₂(i,j)` y viceversa. Esa simetría es lo que absorbe `B2_abs_to_model_ord` con su «o intercambiados».
* Mala versión típica: `s₁ = β[i := b_i − b_j]` y `s₂ = β[j := b_i − b_j]` (error de copiar y pegar).
* Qué hacer a mano (ojo: **no sirve** `ℤ/2 × ℤ/2`, allí `δ = −δ` y el error pasaría inadvertido; hace falta un grupo con elementos de orden `> 2`): `H = ℤ/3 × ℤ/3`, `β = (b₁, b₂) = ((1,0), (0,1))` (como caracteres), `δ = b₁ − b₂ = (1,2)`. Correcto: `s₁ = ((1,2), (0,1))`, `s₂ = ((1,0), (2,1))`. Con la mala versión `s₂' = ((1,0), (1,2)) ≠ s₂`. Mira qué genera `relB2` para ese `s` (`#eval` o lectura de `Model.lean:124–127`). El puente no cae en esta trampa porque `⟨δ⟩`, `ker δ` y la fila `base` no dependen del signo (`theta_inv_eq`), pero lo importante sigue siendo que `s₁ ↔ β₁`, `s₂ ↔ β₂` como multiconjuntos (R102, R103, R125).

**(2) Orden de las posiciones.**
* Paper: relación para `b₁, b₂` (las dos primeras); se extiende a cualquier par vía (O). Modelo: pares `i<j` de la lista **ordenada** `β`; solo `i<j` (no `(j,i)`). R7: cualquier descomposición `β = b₁ ::ₘ b₂ ::ₘ rest`.
* Por qué importa: (i) si faltara algún par `(i,j)`, faltaría una relación (matriz con menos filas, grupo mayor); (ii) como `β` está ordenado, «posición» solo tiene sentido porque (O) está incorporada (`msets` y `sortBy lexLt` en `Sym`, R023); (iii) pares distintos de posiciones pueden producir la misma fila (p. ej. si hay entradas repetidas); los duplicados se eliminan en `dropTrivialRows` y no cambian el retículo.
* El caso `(j, i)` coincide con `(i, j)` por simetría (`δ ↦ −δ`, `s₁ ↔ s₂`, mismo `⟨δ⟩`, mismo `ker δ`): **a comprobar tú** que esa simetría es verdadera también en el paper (en el texto, `β₁` y `β₂` se obtienen la una de la otra al intercambiar `b₁ ↔ b₂`). `B2_abs_to_model` (R106) y `_ord` (R111) hacen precisamente esta comparación.
* Respecto de la hipótesis «`s₁`, `s₂` son símbolos del modelo» (si no, `colOf` devuelve `#symbols`, TRUST §4 ítem 4): `mem_symbols_of_fields` (`RelBridgeB2b.lean:125`) lo prueba en general para el puente.

**(3) La condición lateral «algún `b_k ∈ ⟨δ⟩`» y el signo de `Θ₂`.**
* Paper: `Θ₂` aparece **si y solo si ningún `b_i` está en `⟨b₁ − b₂⟩`**; entonces `(H,Y,β) = Θ₁ + Θ₂` (signo `+`). Modelo: `s.β.any span.contains` sobre **todas** las posiciones (incluidas `i`, `j`); si es verdadero la fila es `base`; si no, `base ++ [(col s3, −1)]`. R7: `∃ c ∈ s.β, ∃ m : ℤ, c = δ^m`.
* Puntos a mirar: (i) «alguno» recorre *todas* las posiciones (incluidas `i` y `j`; una lectura errónea sería mirar solo las posiciones restantes `rest`); (ii) el `−1` de `s3` en la fila ↔ `+Θ₂` en la identidad `s = s₁ + s₂ + Θ₂`; un signo equivocado **no lo detecta casi ningún oráculo**: solo C₃×C₃ y C₂×C₄ con `n = 2`, que no tienen oráculo de Julia (C8 F1; `docs/guide/research/open_questions.md` OQ-A4); (iii) `Y` se conserva en `s3` (no `Y ∩ H̄`, no `Z_G(H̄)`); (iv) `charSpan` con combustible `|H|`: probado correcto en `mem_charSpan_iff`, pero ese lema es parte de lo que hay que *creer* si no lo lees; (v) la forma «`β|_{H̄}` tiene un cero» (R032–R034 en `SymbolFacts`) es la lectura de la condición que coincide con el texto del paper (Lema B) y está probada equivalente.
* Ejemplo a mano para (3): `H = ℤ/2 × ℤ/2` (el grupo de Klein ⊂ S₄; aquí `δ = −δ`, así que el ejemplo prueba la condición lateral y `Θ₂` pero **no** el signo de `δ`), `β = (e₁, e₂)`: `δ = e₁+e₂`, `⟨δ⟩ = {0, e₁+e₂}`; ni `e₁` ni `e₂` están en `⟨δ⟩` ⇒ hay `Θ₂`: `H̄ = ker δ = {0, (1,1)} ≅ ℤ/2`, `β|_{H̄} = (χ, χ)` con `χ` el carácter no trivial de `H̄`. Relación: `(e₁,e₂) = (e₁+e₂, e₂) + (e₁, e₁+e₂) + (H̄, Y, (χ,χ))`. Con `β = (e₁, e₁+e₂)` o `(e₂, e₁+e₂)` el cálculo es análogo por simetría. Compáralo con lo que `relB2` genera para ese `s` (`#eval` sobre `Tests.lean` o lectura directa).

**Otras comprobaciones que no son parte de los «tres lugares» pero merecen un vistazo:** (a) que `s₁`, `s₂` son símbolos legales (caracteres no triviales —cierto porque `b_i ≠ b_j`—, y siguen generando `H^∨`, `exists_B2Ctx`, R100); (b) que (V) se lee por posiciones también para `s₁`, `s₂` (pueden anularse por (V); es parte de la relación, no un error); (c) la relación (4.3) del paper (anulación por sumas parciales) **no** se impone en el modelo: el paper dice que se deduce de (V)+(B2) [citando Prop. 4.7 de otro artículo]; R4 §5.2 comprobó en 25 casos que no cambia el retículo (pregunta 6 en la sección 6).


## 4. Entradas de los bloques M1–M15

Cada entrada: ubicación (`archivo:línea` de la línea con `REVIEW`), nombre Lean, enunciado en matemáticas, a qué parte del paper/spec corresponde, qué comprobar, y un hueco para tu veredicto. **Ninguna entrada afirma que el enunciado sea correcto**: «qué comprobar» dice dónde se escondería un error.


### M1 · Los símbolos de `BCModel`: `Sym`, `generates`, `symbolsOfH`, `symbols`  (≈ 20 min, estimación)

**R023 · `Sym`** (Model.lean) — [`SNFCert/BC/Model.lean:21`](../../../SNFCert/BC/Model.lean#L21) (declaración: línea 23) · tipo: definición  
- *En matemáticas:* `Sym`: un símbolo `(H, Y, β)` con `H`, `Y` listas de índices ordenadas y `β` la lista **ordenada** de caracteres de `H` (un multiconjunto).
- *Corresponde a:* Paper §4 «combinatorial symbols group» y (O).
- *Qué comprobar:* Que representar un multiconjunto por su lista ordenada realiza (O) *exactamente* (dos `β` con los mismos elementos ⇒ misma lista); depende de que `lexLt` sea un orden total (suposición no probada, TRUST §4.4). `deriving BEq` compara `H`, `Y`, `β` por igualdad de listas.
- *Veredicto:* ☑ **aprobado por el estudiante, 11 nov 2026**: la descripción matemática de los símbolos (M1). Alcance: solo la descripción matemática; no cubre la corrección de los enumeradores (`chars`, `charSpan`; bloque M5) ni las pruebas de Lean. Registro: `docs/reports/guided_statement_review_2026_11_11.md`, línea 73; marcado en este packet el 2 dic 2026 a petición del estudiante. ☐ dudas: ninguna registrada


**R024 · `generates`** (Model.lean) — [`SNFCert/BC/Model.lean:54`](../../../SNFCert/BC/Model.lean#L54) (declaración: línea 55) · tipo: definición  
- *En matemáticas:* `generates D H allChars β`: el subgrupo de `H^∨` generado por `β` (`charSpan`) contiene todos los caracteres de `H`.
- *Corresponde a:* Paper §4: «`β` genera `H^∨`»; B1 `gen_iff_closure_eq_top` (R091) conecta con la forma de R7.
- *Qué comprobar:* Que «generar» es generar como **grupo** (suma de múltiplos), no como conjunto; `charSpan` itera `|H|` rondas (cota de `|H^∨|`).
- *Veredicto:* ☑ **aprobado por el estudiante, 11 nov 2026**: la descripción matemática de los símbolos (M1). Alcance: solo la descripción matemática; no cubre la corrección de los enumeradores (`chars`, `charSpan`; bloque M5) ni las pruebas de Lean. Registro: `docs/reports/guided_statement_review_2026_11_11.md`, línea 73; marcado en este packet el 2 dic 2026 a petición del estudiante. ☐ dudas: ninguna registrada


**R025 · `symbolsOfH`** (Model.lean) — [`SNFCert/BC/Model.lean:59`](../../../SNFCert/BC/Model.lean#L59) (declaración: línea 60) · tipo: definición  
- *En matemáticas:* `symbolsOfH T D n H`: los símbolos con `H` dado: multiconjuntos `β` de `r` caracteres no triviales de `H`, `1 ≤ r ≤ n`, que generan `H^∨`, y cada `Y` de `ysOf H`.
- *Corresponde a:* Paper §4 (la lista de condiciones sobre `β`).
- *Qué comprobar:* `List.range n` y `msets nz (r+1)` dan `r+1 ∈ {1,…,n}`. Para `n = 0` no hay símbolos (fuera del ámbito de la spec: `n ≥ 1`). `msets` genera multiconjuntos con repetición (no subconjuntos).
- *Veredicto:* ☑ **aprobado por el estudiante, 11 nov 2026**: la descripción matemática de los símbolos (M1). Alcance: solo la descripción matemática; no cubre la corrección de los enumeradores (`chars`, `charSpan`; bloque M5) ni las pruebas de Lean. Registro: `docs/reports/guided_statement_review_2026_11_11.md`, línea 73; marcado en este packet el 2 dic 2026 a petición del estudiante. ☐ dudas: ninguna registrada


**R026 · `symbols`** (Model.lean) — [`SNFCert/BC/Model.lean:68`](../../../SNFCert/BC/Model.lean#L68) (declaración: línea 76) · tipo: definición  
- *En matemáticas:* `symbols T n` = los generadores de `SC_n(G)`: todos los `(H,Y,β)` con `H ≤ G` abeliano `≠ 1`, `H ≤ Y ≤ Z_G(H)`, `β` multiconjunto de `r ∈ [1,n]` caracteres no triviales que generan `H^∨`. Una columna por símbolo.
- *Corresponde a:* Paper §4 «Definitions»; spec §1 «Symbols» (la docstring lo desglosa línea a línea).
- *Qué comprobar:* Leer la docstring línea a línea contra el paper. Dos cosas que sí hay que mirar: (i) la docstring dice `H != [1]` pero el código filtra `H != [T.one]` (errata de comentario ya conocida, C8 F4; `one` es el *índice* del neutro); (ii) los símbolos con `H = 1` no existen (el paper los anula con (V)), consistente.
- *Veredicto:* ☑ **aprobado por el estudiante, 11 nov 2026**: la descripción matemática de los símbolos (M1). Alcance: solo la descripción matemática; no cubre la corrección de los enumeradores (`chars`, `charSpan`; bloque M5) ni las pruebas de Lean. Registro: `docs/reports/guided_statement_review_2026_11_11.md`, línea 73; marcado en este packet el 2 dic 2026 a petición del estudiante. ☐ dudas: ninguna registrada



### M2 · Relaciones (C) y (V) del modelo: `relC`, `relV`  (≈ 25 min, estimación)

**R027 · `relC`** (Model.lean) — [`SNFCert/BC/Model.lean:86`](../../../SNFCert/BC/Model.lean#L86) (declaración: línea 90) · tipo: definición  
- *En matemáticas:* `relC`: para cada símbolo `s` y cada `g ∈ G`, la fila `s − s^g` (dos entradas `(col s, 1)`, `(col s^g, −1)`), con `s^g = (gHg⁻¹, gYg⁻¹, sort(β^g))`.
- *Corresponde a:* Paper (C) §4 p. 6; spec §1 (C).
- *Qué comprobar:* (1) `conjSub g` = `{g h g⁻¹}`; (2) `conjChr g H b` = `b(g⁻¹ h' g)` (el transporte *correcto* para ese subgrupo); (3) `β^g` se re-ordena; (4) `g ∈ T.elems` (todos). Mala lectura: que `conjChr` transporte con la dirección contraria a `conjSub` (el `β^g` resultante no sería un carácter de `gHg⁻¹` y la columna correspondiente no existiría). El puente R110 prueba que coincide con la `cF` de R7 (R122).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026**: la descripción matemática de `relC`: la fila `s − s^g` para todo `g`, con `conjSub` y `conjChr` consistentes (M2). Alcance: solo la descripción matemática; no cubre las pruebas de Lean ni la corrección de los enumeradores (bloque M5). Verificado además ejecutando la función en S₃, n=2 (66 filas (C), columnas en rango). Registro: `docs/reports/guided_statement_review_2026_11_11.md`, línea 277. ☐ dudas: ninguna registrada


**R028 · `relV`** (Model.lean) — [`SNFCert/BC/Model.lean:96`](../../../SNFCert/BC/Model.lean#L96) (declaración: línea 98) · tipo: definición  
- *En matemáticas:* `relV`: la fila `[(col s, 1)]` (es decir `s = 0`) exactamente cuando existen posiciones `i<j` con `b_i + b_j` = carácter trivial.
- *Corresponde a:* Paper (V); spec §1 (V).
- *Qué comprobar:* **Posiciones `i<j`**, no «caracteres distintos» (ver R011). Que la suma es punto a punto mod `D` (`cadd`) y se compara con `czero s.H` (el trivial de `H`).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026**: la descripción matemática de `relV`: `s = 0` cuando hay posiciones `i<j` con `b_i + b_j` trivial, lectura por posiciones (M2). Alcance: solo la descripción matemática; no cubre las pruebas de Lean ni la corrección de los enumeradores (bloque M5). Verificado además ejecutando la función en S₃, n=2 (66 filas (C), columnas en rango). Registro: `docs/reports/guided_statement_review_2026_11_11.md`, línea 277. ☐ dudas: ninguna registrada



### M3 · Relación (B2) del modelo: `relB2` (con la sección 3 de este documento)  (≈ 45 min, estimación)

**R029 · `relB2`** (Model.lean) — [`SNFCert/BC/Model.lean:104`](../../../SNFCert/BC/Model.lean#L104) (declaración: línea 114) · tipo: definición  
- *En matemáticas:* `relB2`: para cada par de posiciones `i<j` del `β` ordenado: si `b_i = b_j`, la fila `s − (H,Y,β∖{b_j})` (4.1); si no, con `δ = b_i − b_j`: `s − s₁ − s₂` (`s₁ = β[i↦δ]`, `s₂ = β[j↦b_j−b_i]`) si algún `b_k ∈ ⟨δ⟩`, y `s − s₁ − s₂ − (H̄,Y,β|_{H̄})` en otro caso, con `H̄ = ker δ`.
- *Corresponde a:* Paper (4.1), (4.2); spec §1 (B2). **Es el punto central del paquete: ver §3.**
- *Qué comprobar:* Los tres sitios donde se esconde un desajuste: (a) `δ` vs `δ⁻¹`; (b) orden de posiciones `i<j` y qué posición recibe qué diferencia; (c) la condición «algún `b_k ∈ ⟨δ⟩`» (y el signo de `Θ₂`).
- *Veredicto:* ☑ **aprobado por el estudiante, 16 nov 2026**: la descripción matemática de (B2): (4.1), (4.2), signo y condición de `Θ₂` (M3). Alcance: solo la descripción matemática; no cubre la corrección de la enumeración ni de la matriz concreta ni las pruebas de Lean. Registro: `docs/reports/guided_statement_review_2026_11_11.md`, línea 149; marcado en este packet el 2 dic 2026 a petición del estudiante. ☐ dudas: ninguna registrada



### M4 · `relationRows` y `BCModel` (el grupo)  (≈ 10 min, estimación)

**R030 · `relationRows`** (Model.lean) — [`SNFCert/BC/Model.lean:137`](../../../SNFCert/BC/Model.lean#L137) (declaración: línea 140) · tipo: definición  
- *En matemáticas:* `relationRows T n`: las filas de relaciones de `BC_n(G)`: (C) para todo `g`, (V), (B2) para cada símbolo; filas normalizadas (columnas repetidas fusionadas, coeficientes 0 quitados) y se descartan las filas idénticamente nulas y las repetidas.
- *Corresponde a:* Spec §1 «Relations» y §2 paso 4.
- *Qué comprobar:* Que descartar filas nulas/repetidas no cambia el retículo (`dropTrivialRows`, `PresentedLattice.lean`) y que no hay *otras* familias de relaciones (p. ej. (4.3) **no** se impone; el paper dice que se deduce de (V)+(B2); pregunta 6 de la sección 6).
- *Veredicto:* ☑ **aprobado por el estudiante, 16 nov 2026**: el cociente `ℤ^N/rowSpan` de símbolos y relaciones (M4). Alcance: solo la descripción matemática; no cubre la corrección de la enumeración ni de la matriz concreta ni las pruebas de Lean. Registro: `docs/reports/guided_statement_review_2026_11_11.md`, línea 165; marcado en este packet el 2 dic 2026 a petición del estudiante. ☐ dudas: ninguna registrada


**R031 · `BCModel`** (Model.lean) — [`SNFCert/BC/Model.lean:147`](../../../SNFCert/BC/Model.lean#L147) (declaración: línea 149) · tipo: definición  
- *En matemáticas:* `BCModel n E` = `ℤ^{#símbolos} / ⟨filas de relationRows⟩`: el grupo abeliano presentado con una columna por símbolo y una fila por relación, para el grupo `G` enumerado por `E`.
- *Corresponde a:* Paper §4 («`BC_n(G)` es el cociente de `SC_n(G)` por las relaciones»).
- *Qué comprobar:* Que `PresentedGroup m n rows = Coker (relMatrix m n rows)` es `ℤⁿ` módulo el **espacio fila** (filas = relaciones; `Core.lean`, `Presentation.lean:33,39`). Mala lectura: columnas = relaciones (cokernel «por columnas») daría otro grupo.
- *Veredicto:* ☑ **aprobado por el estudiante, 16 nov 2026**: el cociente `ℤ^N/rowSpan` de símbolos y relaciones (M4). Alcance: solo la descripción matemática; no cubre la corrección de la enumeración ni de la matriz concreta ni las pruebas de Lean. Registro: `docs/reports/guided_statement_review_2026_11_11.md`, línea 165; marcado en este packet el 2 dic 2026 a petición del estudiante. ☐ dudas: ninguna registrada



### M5 · Grupos, subgrupos, centralizador, caracteres: `Chr.val`, `isHom`, `chars`, `GroupEnum`, `tab`, `exponent`, `subgroups`, `isAbelian`, `cent`, `ysOf`  (≈ 40 min, estimación)

**R001 · `Chr.val`** (Char.lean) — [`SNFCert/BC/Char.lean:22`](../../../SNFCert/BC/Char.lean#L22) (declaración: línea 23) · tipo: definición  
- *En matemáticas:* `Chr.val H χ x` = el valor (un entero mod `D`) del carácter `χ` en el elemento `x ∈ H`: la entrada de la lista `χ` en la posición de `x` dentro de la lista `H` (0 si `x ∉ H`).
- *Corresponde a:* Spec §2 (carácter = función `H → ℤ/D`, guardada como lista de valores en el orden de `H`).
- *Qué comprobar:* Que el orden de la lista de valores es el de la lista **ordenada** `H` (`posOf x H = H.idxOf x`) y no otro. Mala lectura: `x ∉ H` devuelve `0` en silencio (= «valor trivial»); solo es inocuo si todos los usos mantienen `x ∈ H` (así lo usan `isHom`, `kernel`, `restrictChr`).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R001, R002, R003 y R016 a R022»): `Chr.val`: valor del carácter en `x` por posición en la lista ordenada `H` (0 en silencio si `x ∉ H`, inocuo en sus usos) (M5). Alcance: solo que la definición es lo que dice ser, comprobado ejecutándola en S₃ (tabla 6×6, `D = 6`, 6 subgrupos, centralizadores, `|H^∨| = |H|` con el trivial primero); no cubre las pruebas de Lean, los teoremas de completitud (`subgroups_complete`, `chars_bridge`; bloque M15), que `GroupEnum.tab_spec` pruebe que la tabla es la del grupo, ni los helpers sin etiqueta (`mul`, `one`, `inv`, `conj`, `closure`; Apéndice A). ☐ dudas: ninguna registrada


**R002 · `isHom`** (Char.lean) — [`SNFCert/BC/Char.lean:74`](../../../SNFCert/BC/Char.lean#L74) (declaración: línea 76) · tipo: definición  
- *En matemáticas:* `isHom T D H χ`: la lista `χ` tiene `|H|` entradas, todas `< D`, y `χ(ab) ≡ χ(a)+χ(b) (mod D)` para todos `a,b ∈ H`: es decir `χ` es un homomorfismo `H → ℤ/D`.
- *Corresponde a:* Spec §2 y paper §3–4 (`H^∨ = Hom(H, ℂ^×)`, aquí con `ℤ/D ≅ μ_D`).
- *Qué comprobar:* Que se pide la ecuación para **todos** los pares de `H` (no solo los generadores) y que `D` es el exponente de `G` (R018). Mala lectura: usar `D` demasiado pequeño perdería caracteres; demasiado grande los duplicaría (se evita por la cota `< D` y el orden `ord(g)·v ≡ 0`, ver R003).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R001, R002, R003 y R016 a R022»): `isHom`: `|H|` entradas `< D` y `χ(ab) = χ(a) + χ(b) mod D` para todos los pares de `H` (M5). Alcance: solo que la definición es lo que dice ser, comprobado ejecutándola en S₃ (tabla 6×6, `D = 6`, 6 subgrupos, centralizadores, `|H^∨| = |H|` con el trivial primero); no cubre las pruebas de Lean, los teoremas de completitud (`subgroups_complete`, `chars_bridge`; bloque M15), que `GroupEnum.tab_spec` pruebe que la tabla es la del grupo, ni los helpers sin etiqueta (`mul`, `one`, `inv`, `conj`, `closure`; Apéndice A). ☐ dudas: ninguna registrada


**R003 · `chars`** (Char.lean) — [`SNFCert/BC/Char.lean:81`](../../../SNFCert/BC/Char.lean#L81) (declaración: línea 85) · tipo: definición  
- *En matemáticas:* `chars T D H` = `H^∨`: la lista ordenada lexicográficamente de **todos** los homomorfismos `H → ℤ/D`, enumerados por sus valores en un conjunto generador (valores `v` con `ord(g)·v ≡ 0 mod D`), extendidos y luego filtrados por `isHom`; se espera `|H^∨| = |H|`.
- *Corresponde a:* Spec §2, paso 3; paper §3 (caracteres de un abeliano finito). Completitud: B3 `toCircle_surjective` (R084), `card_chars_eq_length` (R087).
- *Qué comprobar:* Que *todos* los caracteres aparecen (hoy probado en general por B3, pero el enunciado «es `H^∨`» es la lectura tuya) y que el orden lexicográfico pone el trivial primero (`czero`). Mala lectura: que falte algún carácter por una extensión «el primero gana» inconsistente — el filtro `isHom` solo descarta, nunca añade.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R001, R002, R003 y R016 a R022»): `chars`: todos los homomorfismos `H → ℤ/D` por valores en generadores, verificados con `isHom`, ordenados (trivial primero) (M5). Alcance: solo que la definición es lo que dice ser, comprobado ejecutándola en S₃ (tabla 6×6, `D = 6`, 6 subgrupos, centralizadores, `|H^∨| = |H|` con el trivial primero); no cubre las pruebas de Lean, los teoremas de completitud (`subgroups_complete`, `chars_bridge`; bloque M15), que `GroupEnum.tab_spec` pruebe que la tabla es la del grupo, ni los helpers sin etiqueta (`mul`, `one`, `inv`, `conj`, `closure`; Apéndice A). ☐ dudas: ninguna registrada


**R016 · `GroupEnum`** (Group.lean) — [`SNFCert/BC/Group.lean:59`](../../../SNFCert/BC/Group.lean#L59) (declaración: línea 63) · tipo: definición  
- *En matemáticas:* `GroupEnum G`: una lista `els` de elementos de `G` sin repeticiones y que contiene a todos. El modelo solo usa el *índice* de un elemento en `els`.
- *Corresponde a:* Spec §2 paso 1 y decisión D1. No es del paper: es el puente Mathlib ↔ cálculo.
- *Qué comprobar:* Que `nodup` + `complete` bastan para decir «`els` enumera `G`». Lo que **no** se afirma: que el grupo presentado sea independiente del orden como *matrices* (como grupo sí: `BCModel_enum_independent`, ver R067 y `BridgeGeneral.lean:83`).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R001, R002, R003 y R016 a R022»): `GroupEnum`: lista `els` sin repetidos y completa; el modelo usa solo el índice (M5). Alcance: solo que la definición es lo que dice ser, comprobado ejecutándola en S₃ (tabla 6×6, `D = 6`, 6 subgrupos, centralizadores, `|H^∨| = |H|` con el trivial primero); no cubre las pruebas de Lean, los teoremas de completitud (`subgroups_complete`, `chars_bridge`; bloque M15), que `GroupEnum.tab_spec` pruebe que la tabla es la del grupo, ni los helpers sin etiqueta (`mul`, `one`, `inv`, `conj`, `closure`; Apéndice A). ☐ dudas: ninguna registrada


**R017 · `GroupEnum.tab`** (Group.lean) — [`SNFCert/BC/Group.lean:75`](../../../SNFCert/BC/Group.lean#L75) (declaración: línea 76) · tipo: definición  
- *En matemáticas:* `E.tab`: tabla de multiplicación en índices: `tab[i][j]` = índice de `els[i]·els[j]`.
- *Corresponde a:* Spec §2. Prueba de fidelidad: `GroupEnum.tab_spec` (`Group.lean:185`).
- *Qué comprobar:* Fila = factor izquierdo, columna = factor derecho (`els[i] * els[j]`). Mala lectura: transponer cambiaría el grupo por su opuesto (isomorfo vía inversión, pero `conj` y `conjChr` lo notarían).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R001, R002, R003 y R016 a R022»): `GroupEnum.tab`: `tab[i][j]` = índice de `els[i] * els[j]` (fila = factor izquierdo) (M5). Alcance: solo que la definición es lo que dice ser, comprobado ejecutándola en S₃ (tabla 6×6, `D = 6`, 6 subgrupos, centralizadores, `|H^∨| = |H|` con el trivial primero); no cubre las pruebas de Lean, los teoremas de completitud (`subgroups_complete`, `chars_bridge`; bloque M15), que `GroupEnum.tab_spec` pruebe que la tabla es la del grupo, ni los helpers sin etiqueta (`mul`, `one`, `inv`, `conj`, `closure`; Apéndice A). ☐ dudas: ninguna registrada


**R018 · `exponent`** (Group.lean) — [`SNFCert/BC/Group.lean:105`](../../../SNFCert/BC/Group.lean#L105) (declaración: línea 107) · tipo: definición  
- *En matemáticas:* `exponent T` = `D` = mínimo común múltiplo de los órdenes de los elementos de `G`; los caracteres toman valores en `ℤ/D` (valor `k` ↔ `ζ_D^k`).
- *Corresponde a:* Spec §2 y decisión D3.
- *Qué comprobar:* Que `D` = exponente de `G` (no `|G|`, no el máximo orden: para grupos como `C₂×S₃` el máximo orden no es el exponente). Hoy sabemos que basta (B3). `orderAux` usa combustible `size`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R001, R002, R003 y R016 a R022»): `exponent`: `D` = mínimo común múltiplo de los órdenes de los elementos (M5). Alcance: solo que la definición es lo que dice ser, comprobado ejecutándola en S₃ (tabla 6×6, `D = 6`, 6 subgrupos, centralizadores, `|H^∨| = |H|` con el trivial primero); no cubre las pruebas de Lean, los teoremas de completitud (`subgroups_complete`, `chars_bridge`; bloque M15), que `GroupEnum.tab_spec` pruebe que la tabla es la del grupo, ni los helpers sin etiqueta (`mul`, `one`, `inv`, `conj`, `closure`; Apéndice A). ☐ dudas: ninguna registrada


**R019 · `subgroups`** (Group.lean) — [`SNFCert/BC/Group.lean:150`](../../../SNFCert/BC/Group.lean#L150) (declaración: línea 154) · tipo: definición  
- *En matemáticas:* `subgroups T`: **todos** los subgroups de `G`, cada uno como lista ordenada de índices, ordenados lexicográficamente; se obtienen uniendo subgrupos cíclicos hasta un punto fijo.
- *Corresponde a:* Spec §2 paso 2. Completitud: B4 `subgroups_complete` (R118); solidez: `exists_subgroup_of_mem_subgroups`.
- *Qué comprobar:* Que *toda* lista de `T.subgroups` es un subgrupo y que *todo* subgrupo aparece (B4 lo prueba en general; tú verificas que el enunciado B4 R118 dice eso). Mala lectura: el subgrupo trivial se representa `[one]`, no `[]` (el `init` usa `([], [T.one])`).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R001, R002, R003 y R016 a R022»): `subgroups`: todos los subgrupos como listas ordenadas de índices (el trivial es `[one]`) (M5). Alcance: solo que la definición es lo que dice ser, comprobado ejecutándola en S₃ (tabla 6×6, `D = 6`, 6 subgrupos, centralizadores, `|H^∨| = |H|` con el trivial primero); no cubre las pruebas de Lean, los teoremas de completitud (`subgroups_complete`, `chars_bridge`; bloque M15), que `GroupEnum.tab_spec` pruebe que la tabla es la del grupo, ni los helpers sin etiqueta (`mul`, `one`, `inv`, `conj`, `closure`; Apéndice A). ☐ dudas: ninguna registrada


**R020 · `isAbelian`** (Group.lean) — [`SNFCert/BC/Group.lean:165`](../../../SNFCert/BC/Group.lean#L165) (declaración: línea 166) · tipo: definición  
- *En matemáticas:* `isAbelian T H`: todos los pares de `H` conmutan.
- *Corresponde a:* Paper §4: `H ⊆ G abeliano`; spec §1.
- *Qué comprobar:* Trivial, pero comprueba que se usa `mul a b == mul b a` para **todos** los pares de `H`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R001, R002, R003 y R016 a R022»): `isAbelian`: todos los pares de `H` conmutan (M5). Alcance: solo que la definición es lo que dice ser, comprobado ejecutándola en S₃ (tabla 6×6, `D = 6`, 6 subgrupos, centralizadores, `|H^∨| = |H|` con el trivial primero); no cubre las pruebas de Lean, los teoremas de completitud (`subgroups_complete`, `chars_bridge`; bloque M15), que `GroupEnum.tab_spec` pruebe que la tabla es la del grupo, ni los helpers sin etiqueta (`mul`, `one`, `inv`, `conj`, `closure`; Apéndice A). ☐ dudas: ninguna registrada


**R021 · `cent`** (Group.lean) — [`SNFCert/BC/Group.lean:169`](../../../SNFCert/BC/Group.lean#L169) (declaración: línea 170) · tipo: definición  
- *En matemáticas:* `cent T H` = `Z_G(H) = {g | gh = hg ∀ h ∈ H}` (lista ordenada).
- *Corresponde a:* Paper §4: `H ⊆ Y ⊆ Z_G(H)`.
- *Qué comprobar:* Que es el centralizador del **subgrupo `H`** (elemento a elemento), no el normalizador ni el centro de `G`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R001, R002, R003 y R016 a R022»): `cent`: `Z_G(H)` elemento a elemento (M5). Alcance: solo que la definición es lo que dice ser, comprobado ejecutándola en S₃ (tabla 6×6, `D = 6`, 6 subgrupos, centralizadores, `|H^∨| = |H|` con el trivial primero); no cubre las pruebas de Lean, los teoremas de completitud (`subgroups_complete`, `chars_bridge`; bloque M15), que `GroupEnum.tab_spec` pruebe que la tabla es la del grupo, ni los helpers sin etiqueta (`mul`, `one`, `inv`, `conj`, `closure`; Apéndice A). ☐ dudas: ninguna registrada


**R022 · `ysOf`** (Group.lean) — [`SNFCert/BC/Group.lean:173`](../../../SNFCert/BC/Group.lean#L173) (declaración: línea 174) · tipo: definición  
- *En matemáticas:* `ysOf T H` = los subgrupos `Y` con `H ≤ Y ≤ Z_G(H)`.
- *Corresponde a:* Paper §4 («`Y ⊆ G` subgrupo con `H ⊆ Y ⊆ Z_G(H)`»).
- *Qué comprobar:* Que ambas inclusiones son no estrictas (`subsetB H K && subsetB K Z`): `Y = H` y `Y = Z_G(H)` están permitidos. Para `S₃` fuerza `Y = H`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R001, R002, R003 y R016 a R022»): `ysOf`: los `Y` con `H ≤ Y ≤ Z_G(H)`, ambas inclusiones no estrictas (M5). Alcance: solo que la definición es lo que dice ser, comprobado ejecutándola en S₃ (tabla 6×6, `D = 6`, 6 subgrupos, centralizadores, `|H^∨| = |H|` con el trivial primero); no cubre las pruebas de Lean, los teoremas de completitud (`subgroups_complete`, `chars_bridge`; bloque M15), que `GroupEnum.tab_spec` pruebe que la tabla es la del grupo, ni los helpers sin etiqueta (`mul`, `one`, `inv`, `conj`, `closure`; Apéndice A). ☐ dudas: ninguna registrada



### M6 · R7: carácter y símbolo abstractos: `IsChr`, `Sym`, `Sym.restr`  (≈ 25 min, estimación)

**R127 · `IsChr`** (Thm52Sym.lean) — [`SNFCert/Roadmap/Thm52Sym.lean:30`](../../../SNFCert/Roadmap/Thm52Sym.lean#L30) (declaración: línea 34) · tipo: definición  
- *En matemáticas:* `IsChr H b`: `b : G → Circle` es la extensión por `1` de un carácter de `H` (1 fuera de `H`, multiplicativa en `H`). La suma de caracteres del paper es el producto puntual, el `0` es la función constante `1`, y `b₁ − b₂` es `b₁·b₂⁻¹`.
- *Corresponde a:* Paper §3–4 (`H^∨ = Hom(H, ℂ^×)`, notación aditiva).
- *Qué comprobar:* Que `Circle` (el círculo unidad) es el codominio correcto (basta para grupos finitos) y el diccionario aditivo ↔ multiplicativo.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R127, R128 y R129»): el carácter abstracto `IsChr` (extensión por 1 de un carácter de `H`; suma = producto puntual, cero = constante 1, `b₁ − b₂` = `b₁·b₂⁻¹`; codominio `Circle`) (M6). Alcance: solo la descripción matemática; no cubre las pruebas de Lean, ni la equivalencia «núcleo común trivial» ⇔ «genera `H^∨`» (R091), ni el puente con el modelo (M8–M10). ☐ dudas: ninguna registrada


**R128 · `Sym`** (Thm52Sym.lean) — [`SNFCert/Roadmap/Thm52Sym.lean:85`](../../../SNFCert/Roadmap/Thm52Sym.lean#L85) (declaración: línea 94) · tipo: definición  
- *En matemáticas:* `Thm52.Sym`: `H ≤ G` subgrupo, `Y` con `H ≤ Y ≤ Z_G(H)` (⇒ `H` abeliano), `β` multiconjunto de `r` caracteres no triviales de `H`, `1 ≤ r ≤ n`, que generan `H^∨`. «Generar» se expresa como **núcleo común trivial en `H`** (`gen`).
- *Corresponde a:* Paper §4 «Definitions»; B1 prueba la equivalencia con «`β` genera `H^∨`» (R091).
- *Qué comprobar:* (1) `gen` ⇔ generar `H^∨` (probado en B1 por dualidad de Pontryagin: léelo como R091); (2) `H ≠ 1` está implícito por `card_pos` + `ne_one`; (3) `Y ≤ centralizer H` + `H ≤ Y` fuerzan `H` abeliano.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R127, R128 y R129»): el símbolo abstracto `Sym` (`H ≤ Y ≤ Z_G(H)`, multiconjunto de `r` caracteres no triviales con `1 ≤ r ≤ n`, «genera `H^∨`» como núcleo común trivial) (M6). Alcance: solo la descripción matemática; no cubre las pruebas de Lean, ni la equivalencia «núcleo común trivial» ⇔ «genera `H^∨`» (R091), ni el puente con el modelo (M8–M10). ☐ dudas: ninguna registrada


**R129 · `Sym.restr`** (Thm52Sym.lean) — [`SNFCert/Roadmap/Thm52Sym.lean:118`](../../../SNFCert/Roadmap/Thm52Sym.lean#L118) (declaración: línea 121) · tipo: definición  
- *En matemáticas:* `Sym.restr s K hK hz`: el símbolo restringido `(K, Y, β|_K)` para `K ≤ H` con `β|_K` sin ceros (`ZF`), y `Y` igual.
- *Corresponde a:* Paper §5.4 (símbolo `(H′, Y, β|_{H′})`); también el `Θ₂` de (4.2).
- *Qué comprobar:* Que `Y` se mantiene y que se exige `ZF` (ningún `b|_K` trivial).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R127, R128 y R129»): el símbolo restringido `Sym.restr` (`(K, Y, β|_K)` con `Y` igual y `β|_K` sin ceros) (M6). Alcance: solo la descripción matemática; no cubre las pruebas de Lean, ni la equivalencia «núcleo común trivial» ⇔ «genera `H^∨`» (R091), ni el puente con el modelo (M8–M10). ☐ dudas: ninguna registrada



### M7 · R7: relaciones abstractas: `Sym.conj`, `relC`, `relBC`, `theta`, `B2Ctx`, `Rel`  (≈ 35 min, estimación)

**R121 · `Sym.conj`** (Thm52Conj.lean) — [`SNFCert/Roadmap/Thm52Conj.lean:66`](../../../SNFCert/Roadmap/Thm52Conj.lean#L66) (declaración: línea 67) · tipo: definición  
- *En matemáticas:* `Sym.conj g s = (gHg⁻¹, gYg⁻¹, β^g)` con `β^g = β.map (cF g)` y `cF g b x = b(g⁻¹ x g)`.
- *Corresponde a:* Paper (C).
- *Qué comprobar:* Misma dirección de conjugación que el modelo (R004/R027); la prueba de que es un símbolo (`hHY`, `hY`, …) no se revisa.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R121 a R126»): la conjugación de un símbolo `Sym.conj` (`(gHg⁻¹, gYg⁻¹, β^g)`, `β^g(x) = b(g⁻¹ x g)`; misma dirección que el modelo) (M7). Alcance: solo la descripción matemática; no cubre las pruebas de Lean (p. ej. que `Sym.conj` sea un símbolo), `lemmaB`, ni que este `Rel` y el `relB2`/`relV` del modelo generen el mismo retículo (puente, M8–M10). Contrastado a mano y con el modelo en S₃, n=2, con el símbolo `[χ,χ²]` de `C₃`. ☐ dudas: ninguna registrada


**R122 · `relC`** (Thm52Conj.lean) — [`SNFCert/Roadmap/Thm52Conj.lean:133`](../../../SNFCert/Roadmap/Thm52Conj.lean#L133) (declaración: línea 134) · tipo: definición  
- *En matemáticas:* `relC` (R7): el submódulo generado por `single s 1 − single (s.conj g) 1` para todo símbolo `s` y todo `g ∈ G`.
- *Corresponde a:* Paper (C).
- *Qué comprobar:* Que `g` recorre todo `G`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R121 a R126»): la relación (C) abstracta `relC` (`s − s^g` para todo símbolo y todo `g ∈ G`) (M7). Alcance: solo la descripción matemática; no cubre las pruebas de Lean (p. ej. que `Sym.conj` sea un símbolo), `lemmaB`, ni que este `Rel` y el `relB2`/`relV` del modelo generen el mismo retículo (puente, M8–M10). Contrastado a mano y con el modelo en S₃, n=2, con el símbolo `[χ,χ²]` de `C₃`. ☐ dudas: ninguna registrada


**R123 · `relBC`** (Thm52Conj.lean) — [`SNFCert/Roadmap/Thm52Conj.lean:137`](../../../SNFCert/Roadmap/Thm52Conj.lean#L137) (declaración: línea 139) · tipo: definición  
- *En matemáticas:* `relBC θ = relCore θ ⊔ relC`: `BC_n(G) = FreeSym ⧸ relBC true` (relaciones (C), (V), (4.1), (4.2) con `Θ₂`) y `BC′_n(G) = FreeSym ⧸ relBC false` ((B2′) sin `Θ₂`).
- *Corresponde a:* Paper §4 (`BC`) y §5.1 (`BC′`).
- *Qué comprobar:* Que `true` ↔ con `Θ₂` y que (O) está incorporado (multiconjuntos).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R121 a R126»): `relBC θ = relCore θ ⊔ relC` (`true` = `BC_n(G)` con `Θ₂`, `false` = `BC′_n(G)`; (O) incorporada por los multiconjuntos) (M7). Alcance: solo la descripción matemática; no cubre las pruebas de Lean (p. ej. que `Sym.conj` sea un símbolo), `lemmaB`, ni que este `Rel` y el `relB2`/`relV` del modelo generen el mismo retículo (puente, M8–M10). Contrastado a mano y con el modelo en S₃, n=2, con el símbolo `[χ,χ²]` de `C₃`. ☐ dudas: ninguna registrada


**R124 · `theta`** (Thm52Rel.lean) — [`SNFCert/Roadmap/Thm52Rel.lean:31`](../../../SNFCert/Roadmap/Thm52Rel.lean#L31) (declaración: línea 35) · tipo: definición  
- *En matemáticas:* `theta θ s δ Hb`: el término de corrección de (4.2). Para `θ = true`: `0` si algún `c ∈ β` es `δ^m` (`m ∈ ℤ`); en otro caso el símbolo `(H̄, Y, β|_{H̄})` (`rF s Hb`). Para `θ = false`: `0` (relación (B2′)).
- *Corresponde a:* Paper (4.2) segundo caso; (B2′) del §5.1.
- *Qué comprobar:* (i) «`c ∈ ⟨δ⟩`» = `∃ m : ℤ, c = δ^m` (potencias enteras de `δ`); (ii) `Θ₂ = rF s Hb` (restricción a `ker δ`, cero si la restricción tiene un cero). Ver §3.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R121 a R126»): el término de corrección `theta` de (4.2) (0 si algún `c ∈ β` es `δ^m`; si no, `(H̄, Y, β|_{H̄})`; 0 para `θ = false`) (M7). Alcance: solo la descripción matemática; no cubre las pruebas de Lean (p. ej. que `Sym.conj` sea un símbolo), `lemmaB`, ni que este `Rel` y el `relB2`/`relV` del modelo generen el mismo retículo (puente, M8–M10). Contrastado a mano y con el modelo en S₃, n=2, con el símbolo `[χ,χ²]` de `C₃`. ☐ dudas: ninguna registrada


**R125 · `B2Ctx`** (Thm52Rel.lean) — [`SNFCert/Roadmap/Thm52Rel.lean:38`](../../../SNFCert/Roadmap/Thm52Rel.lean#L38) (declaración: línea 40) · tipo: definición  
- *En matemáticas:* `B2Ctx s s₁ s₂ b₁ b₂ rest Hb`: los datos de una instancia de (4.2): `β = (b₁,b₂,rest)`, `b₁≠b₂`, `β₁ = (b₁b₂⁻¹, b₂, rest)`, `β₂ = (b₁, b₂b₁⁻¹, rest)` (mismos `H`, `Y`), `Hb = {x ∈ H | b₁(x) = b₂(x)} = ker(b₁b₂⁻¹)`.
- *Corresponde a:* Paper (4.2): `β₁ := (b₁−b₂, b₂, …)`, `β₂ := (b₁, b₂−b₁, …)`, `H̄ := ker(⟨b₁−b₂⟩)`.
- *Qué comprobar:* Es la transcripción más directa del paper: `b₁−b₂ ↔ b₁ b₂⁻¹` (notación aditiva → multiplicativa) y la posición de cada diferencia. Aquí **no** hay orden de posiciones: se usa el multiconjunto `b₁ ::ₘ b₂ ::ₘ rest` (cualquier par). Ver §3.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R121 a R126»): los datos de una instancia de (4.2), `B2Ctx` (`β₁`, `β₂`, `H̄ = ker(b₁b₂⁻¹)`; sin orden de posiciones) (M7). Alcance: solo la descripción matemática; no cubre las pruebas de Lean (p. ej. que `Sym.conj` sea un símbolo), `lemmaB`, ni que este `Rel` y el `relB2`/`relV` del modelo generen el mismo retículo (puente, M8–M10). Contrastado a mano y con el modelo en S₃, n=2, con el símbolo `[χ,χ²]` de `C₃`. ☐ dudas: ninguna registrada


**R126 · `Rel`** (Thm52Rel.lean) — [`SNFCert/Roadmap/Thm52Rel.lean:52`](../../../SNFCert/Roadmap/Thm52Rel.lean#L52) (declaración: línea 56) · tipo: definición  
- *En matemáticas:* `Thm52.Rel θ` (inductivo): generadores de la relación (sin (C)): (V) `s = 0` si dos entradas multiplican a `1`; (4.1) `s − s'` si hay dos entradas iguales y `s'` quita una; (4.2) `s − s₁ − s₂ − theta θ s (b₁b₂⁻¹) Hb`.
- *Corresponde a:* Paper (V), (4.1), (4.2).
- *Qué comprobar:* Que `Rel.b2` lleva el signo `−theta` (⇒ `s = s₁ + s₂ + Θ₂` para `θ = true`) y que no hay más constructores. Ver §3.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R121 a R126»): las relaciones generadoras `Rel θ` ((V), (4.1), (4.2) con signo `−theta`, sin más constructores) (M7). Alcance: solo la descripción matemática; no cubre las pruebas de Lean (p. ej. que `Sym.conj` sea un símbolo), `lemmaB`, ni que este `Rel` y el `relB2`/`relV` del modelo generen el mismo retículo (puente, M8–M10). Contrastado a mano y con el modelo en S₃, n=2, con el símbolo `[χ,χ²]` de `C₃`. ☐ dudas: ninguna registrada



### M8 · El diccionario modelo ↔ R7: `Rel` (SymBridge2), `symOfModel`, `colEquiv` (y `symbolsEquiv`, sin etiqueta, apéndice A)  (≈ 25 min, estimación)

**R119 · `Rel`** (SymBridge2.lean) — [`SNFCert/Roadmap/SymBridge2.lean:24`](../../../SNFCert/Roadmap/SymBridge2.lean#L24) (declaración: línea 33) · tipo: puente modelo↔R7  
- *En matemáticas:* `SymBridge2.Rel E n s t`: el símbolo del modelo `s = (H,Y,β)` *corresponde* al abstracto `t` sii `IsListOf E s.H t.H`, `IsListOf E s.Y t.Y` y `t.β = {toCircle χ | χ ∈ s.β}` (como multiconjunto).
- *Corresponde a:* B6a. **El diccionario modelo ↔ R7.**
- *Qué comprobar:* Que son exactamente las tres condiciones: mismos subgrupos `H`, `Y` y mismo multiconjunto de caracteres vía `toCircle`. (Nombre a no confundir con `Thm52.Rel`, R126.)
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R119, R120, R093 y symbolsEquiv»): `SymBridge2.Rel`: el símbolo del modelo `(H,Y,β)` corresponde al abstracto `t` sii `IsListOf` para `H` y `Y` y `t.β = {toCircle χ | χ ∈ β}` (M8). Alcance: solo qué dice el diccionario (mismo `H`, mismo `Y`, mismo multiconjunto de caracteres vía `toCircle`; `symbolsEquiv` es la biyección símbolos del modelo ↔ símbolos abstractos), con el ejemplo de S₃ (símbolo 4 ↔ `(C₃, C₃, {χ})`, símbolo 7 ↔ `{χ, χ²}`) y axiomas comprobados el 2 dic 2026 (solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean (`exists_rel`, `exists_model`, `rel_inj`), ni la completitud de subgrupos y caracteres (M15), ni B3/B4. ☐ dudas: ninguna registrada


**R120 · `symOfModel`** (SymBridge2.lean) — [`SNFCert/Roadmap/SymBridge2.lean:206`](../../../SNFCert/Roadmap/SymBridge2.lean#L206) (declaración: línea 208) · tipo: puente modelo↔R7  
- *En matemáticas:* `symOfModel hs`: el símbolo abstracto (R7) correspondiente al `j`-ésimo símbolo del modelo (elección de `exists_rel`, única por `rel_fun`).
- *Corresponde a:* B6a. `symbolsEquiv` (`SymBridge2.lean:216`, **sin** etiqueta `REVIEW`) es la biyección `{s // s ∈ symbols} ≃ Thm52.Sym G n` que induce.
- *Qué comprobar:* Que `symbolsEquiv` es biyección (inyectividad `rel_inj`, sobreyectividad `exists_model`).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R119, R120, R093 y symbolsEquiv»): `symOfModel`: el símbolo abstracto correspondiente al `j`-ésimo del modelo (único por `rel_fun`) (M8). Alcance: solo qué dice el diccionario (mismo `H`, mismo `Y`, mismo multiconjunto de caracteres vía `toCircle`; `symbolsEquiv` es la biyección símbolos del modelo ↔ símbolos abstractos), con el ejemplo de S₃ (símbolo 4 ↔ `(C₃, C₃, {χ})`, símbolo 7 ↔ `{χ, χ²}`) y axiomas comprobados el 2 dic 2026 (solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean (`exists_rel`, `exists_model`, `rel_inj`), ni la completitud de subgrupos y caracteres (M15), ni B3/B4. ☐ dudas: ninguna registrada


**R093 · `colEquiv`** (RelBridge.lean) — [`SNFCert/Roadmap/RelBridge.lean:66`](../../../SNFCert/Roadmap/RelBridge.lean#L66) (declaración: línea 69) · tipo: puente modelo↔R7  
- *En matemáticas:* `colEquiv E n`: `FreeSym G n = (Sym G n →₀ ℤ) ≃ₗ ℤ^{#símbolos}`: se transporta por `symbolsEquiv.symm`, luego por `symIdx`, y se olvida el soporte finito.
- *Corresponde a:* B6b-1/B6c; depende de `symbolsEquiv` (R119/§2 M9).
- *Qué comprobar:* Que es *la* identificación columna ↔ símbolo abstracto y que `symbolsEquiv` es biyección (B6a).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R119, R120, R093 y symbolsEquiv»): `colEquiv`: `FreeSym G n ≃ ℤ^{#símbolos}` por `symbolsEquiv.symm`, luego `symIdx`, olvidando el soporte finito (M8). Alcance: solo qué dice el diccionario (mismo `H`, mismo `Y`, mismo multiconjunto de caracteres vía `toCircle`; `symbolsEquiv` es la biyección símbolos del modelo ↔ símbolos abstractos), con el ejemplo de S₃ (símbolo 4 ↔ `(C₃, C₃, {χ})`, símbolo 7 ↔ `{χ, χ²}`) y axiomas comprobados el 2 dic 2026 (solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean (`exists_rel`, `exists_model`, `rel_inj`), ni la completitud de subgrupos y caracteres (M15), ni B3/B4. ☐ dudas: ninguna registrada



### M9 · Los lemas que igualan (4.2) abstracta y `relB2` (B6b-1/B6c; con la sección 3)  (≈ 45 min, estimación)

**R097 · `toCircle_cneg`** (RelBridgeB2.lean) — [`SNFCert/Roadmap/RelBridgeB2.lean:48`](../../../SNFCert/Roadmap/RelBridgeB2.lean#L48) (declaración: línea 49) · tipo: puente modelo↔R7  
- *En matemáticas:* `toCircle_cneg`: `toCircle` convierte la negación `cneg` en inversión en `Circle`.
- *Corresponde a:* B6b-1.
- *Qué comprobar:* Que `−b` (modelo) ↔ `b⁻¹` (R7). Base de la lectura de `δ = b_i − b_j` como `b₁ b₂⁻¹`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 13 entradas de M9 y las 4 filas»): `toCircle_cneg`: `−b` del modelo ↔ `b⁻¹` en `Circle` (M9). Alcance: solo qué afirma cada lema (diccionario de signos `a − b` ↔ `b₁·b₂⁻¹`; `H̄ = ker(b₁b₂⁻¹)` y restricciones; `s₁`, `s₂`, `s₃` de `relB2`; las dos direcciones modelo ↔ abstracto y el orden `δ ↔ δ⁻¹`), con el ejemplo ejecutado de `C₃×C₃`, `β = ((1,0),(0,1))` (`δ = (1,2)`, `s₁ = {(1,2),(0,1)}`, `s₂ = {(1,0),(2,1)}`, `Θ₂` con `H̄ = {(0,0),(1,1),(2,2)}` y `β|_{H̄} = (ψ,ψ)`, signo positivo de `Θ₂`); no cubre las pruebas de Lean, ni la relación (4.3) del paper (que el modelo no impone), ni que el paper y la formalización lean igual (4.2) (eso es M3 y M7). ☐ dudas: ninguna registrada


**R098 · `toCircle_csub`** (RelBridgeB2.lean) — [`SNFCert/Roadmap/RelBridgeB2.lean:56`](../../../SNFCert/Roadmap/RelBridgeB2.lean#L56) (declaración: línea 57) · tipo: puente modelo↔R7  
- *En matemáticas:* `toCircle_csub`: `toCircle (csub a b) = toCircle a · (toCircle b)⁻¹` (caracteres de la misma longitud).
- *Corresponde a:* B6b-1.
- *Qué comprobar:* Que `csub a b` es `a − b` (no `b − a`): primer punto donde un `δ ↔ δ⁻¹` se manifestaría. Ver §3.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 13 entradas de M9 y las 4 filas»): `toCircle_csub`: `toCircle (csub a b) = toCircle a · (toCircle b)⁻¹` (`a − b`, no `b − a`) (M9). Alcance: solo qué afirma cada lema (diccionario de signos `a − b` ↔ `b₁·b₂⁻¹`; `H̄ = ker(b₁b₂⁻¹)` y restricciones; `s₁`, `s₂`, `s₃` de `relB2`; las dos direcciones modelo ↔ abstracto y el orden `δ ↔ δ⁻¹`), con el ejemplo ejecutado de `C₃×C₃`, `β = ((1,0),(0,1))` (`δ = (1,2)`, `s₁ = {(1,2),(0,1)}`, `s₂ = {(1,0),(2,1)}`, `Θ₂` con `H̄ = {(0,0),(1,1),(2,2)}` y `β|_{H̄} = (ψ,ψ)`, signo positivo de `Θ₂`); no cubre las pruebas de Lean, ni la relación (4.3) del paper (que el modelo no impone), ni que el paper y la formalización lean igual (4.2) (eso es M3 y M7). ☐ dudas: ninguna registrada


**R099 · `eqSub`** (RelBridgeB2.lean) — [`SNFCert/Roadmap/RelBridgeB2.lean:128`](../../../SNFCert/Roadmap/RelBridgeB2.lean#L128) (declaración: línea 129) · tipo: definición  
- *En matemáticas:* `eqSub H b₁ b₂`: `H̄ = {x ∈ H | b₁ x = b₂ x} = ker(b₁ b₂⁻¹)` como subgrupo de `G`.
- *Corresponde a:* Paper (4.2): `H̄ := ker(⟨b₁−b₂⟩)`.
- *Qué comprobar:* Que `H̄ ⊆ H` y que «`b₁(x) = b₂(x)`» equivale a «`(b₁−b₂)(x) = 0`».
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 13 entradas de M9 y las 4 filas»): `eqSub`: `H̄ = {x ∈ H | b₁ x = b₂ x} = ker(b₁b₂⁻¹)` (M9). Alcance: solo qué afirma cada lema (diccionario de signos `a − b` ↔ `b₁·b₂⁻¹`; `H̄ = ker(b₁b₂⁻¹)` y restricciones; `s₁`, `s₂`, `s₃` de `relB2`; las dos direcciones modelo ↔ abstracto y el orden `δ ↔ δ⁻¹`), con el ejemplo ejecutado de `C₃×C₃`, `β = ((1,0),(0,1))` (`δ = (1,2)`, `s₁ = {(1,2),(0,1)}`, `s₂ = {(1,0),(2,1)}`, `Θ₂` con `H̄ = {(0,0),(1,1),(2,2)}` y `β|_{H̄} = (ψ,ψ)`, signo positivo de `Θ₂`); no cubre las pruebas de Lean, ni la relación (4.3) del paper (que el modelo no impone), ni que el paper y la formalización lean igual (4.2) (eso es M3 y M7). ☐ dudas: ninguna registrada


**R100 · `exists_B2Ctx`** (RelBridgeB2.lean) — [`SNFCert/Roadmap/RelBridgeB2.lean:145`](../../../SNFCert/Roadmap/RelBridgeB2.lean#L145) (declaración: línea 147) · tipo: enunciado (teorema)  
- *En matemáticas:* `exists_B2Ctx`: si `t.β = b₁ ::ₘ b₂ ::ₘ rest` con `b₁ ≠ b₂`, entonces `t₁ = (b₁b₂⁻¹, b₂, rest)` y `t₂ = (b₁, b₂b₁⁻¹, rest)` son símbolos, y `H̄ = {b₁ = b₂}` es subgrupo, es decir `B2Ctx t t₁ t₂ b₁ b₂ rest H̄`.
- *Corresponde a:* Paper (4.2); R7 `B2Ctx` (R125).
- *Qué comprobar:* Que `t₁`, `t₂` conservan `H`, `Y` y que son símbolos legales (no triviales, generadores).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 13 entradas de M9 y las 4 filas»): `exists_B2Ctx`: dado `b₁ ≠ b₂`, `t₁`, `t₂` son símbolos legales con los mismos `H`, `Y` y `H̄` es subgrupo (M9). Alcance: solo qué afirma cada lema (diccionario de signos `a − b` ↔ `b₁·b₂⁻¹`; `H̄ = ker(b₁b₂⁻¹)` y restricciones; `s₁`, `s₂`, `s₃` de `relB2`; las dos direcciones modelo ↔ abstracto y el orden `δ ↔ δ⁻¹`), con el ejemplo ejecutado de `C₃×C₃`, `β = ((1,0),(0,1))` (`δ = (1,2)`, `s₁ = {(1,2),(0,1)}`, `s₂ = {(1,0),(2,1)}`, `Θ₂` con `H̄ = {(0,0),(1,1),(2,2)}` y `β|_{H̄} = (ψ,ψ)`, signo positivo de `Θ₂`); no cubre las pruebas de Lean, ni la relación (4.3) del paper (que el modelo no impone), ni que el paper y la formalización lean igual (4.2) (eso es M3 y M7). ☐ dudas: ninguna registrada


**R102 · `b2s1`** (RelBridgeB2b.lean) — [`SNFCert/Roadmap/RelBridgeB2b.lean:29`](../../../SNFCert/Roadmap/RelBridgeB2b.lean#L29) (declaración: línea 30) · tipo: definición  
- *En matemáticas:* `b2s1 D s i j = (H, Y, sort(β[i ↦ b_i − b_j]))`: el `s₁` de (B2) (copia del `s1` de `relB2`, con `getD`).
- *Corresponde a:* Paper (4.2) `β₁`.
- *Qué comprobar:* Que es literalmente el `s1` de R029 (`relB2`): `setAt s.β i (csub bi bj)`. Ver §3.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 13 entradas de M9 y las 4 filas»): `b2s1`: `(H, Y, sort(β[i ↦ b_i − b_j]))`, el `s1` de `relB2` (M9). Alcance: solo qué afirma cada lema (diccionario de signos `a − b` ↔ `b₁·b₂⁻¹`; `H̄ = ker(b₁b₂⁻¹)` y restricciones; `s₁`, `s₂`, `s₃` de `relB2`; las dos direcciones modelo ↔ abstracto y el orden `δ ↔ δ⁻¹`), con el ejemplo ejecutado de `C₃×C₃`, `β = ((1,0),(0,1))` (`δ = (1,2)`, `s₁ = {(1,2),(0,1)}`, `s₂ = {(1,0),(2,1)}`, `Θ₂` con `H̄ = {(0,0),(1,1),(2,2)}` y `β|_{H̄} = (ψ,ψ)`, signo positivo de `Θ₂`); no cubre las pruebas de Lean, ni la relación (4.3) del paper (que el modelo no impone), ni que el paper y la formalización lean igual (4.2) (eso es M3 y M7). ☐ dudas: ninguna registrada


**R103 · `b2s2`** (RelBridgeB2b.lean) — [`SNFCert/Roadmap/RelBridgeB2b.lean:33`](../../../SNFCert/Roadmap/RelBridgeB2b.lean#L33) (declaración: línea 34) · tipo: definición  
- *En matemáticas:* `b2s2 D s i j = (H, Y, sort(β[j ↦ b_j − b_i]))`: el `s₂` de (B2) (copia del `s2` de `relB2`).
- *Corresponde a:* Paper (4.2) `β₂ := (b₁, b₂−b₁, …)`.
- *Qué comprobar:* Que `s₂` pone `b_j − b_i` en la posición **`j`** y deja `b_i` en `i` (con `(b₁,b₂) = (b_i,b_j)`). Ver §3.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 13 entradas de M9 y las 4 filas»): `b2s2`: `(H, Y, sort(β[j ↦ b_j − b_i]))`, el `s2` de `relB2` (M9). Alcance: solo qué afirma cada lema (diccionario de signos `a − b` ↔ `b₁·b₂⁻¹`; `H̄ = ker(b₁b₂⁻¹)` y restricciones; `s₁`, `s₂`, `s₃` de `relB2`; las dos direcciones modelo ↔ abstracto y el orden `δ ↔ δ⁻¹`), con el ejemplo ejecutado de `C₃×C₃`, `β = ((1,0),(0,1))` (`δ = (1,2)`, `s₁ = {(1,2),(0,1)}`, `s₂ = {(1,0),(2,1)}`, `Θ₂` con `H̄ = {(0,0),(1,1),(2,2)}` y `β|_{H̄} = (ψ,ψ)`, signo positivo de `Θ₂`); no cubre las pruebas de Lean, ni la relación (4.3) del paper (que el modelo no impone), ni que el paper y la formalización lean igual (4.2) (eso es M3 y M7). ☐ dudas: ninguna registrada


**R104 · `mem_relB2`** (RelBridgeB2b.lean) — [`SNFCert/Roadmap/RelBridgeB2b.lean:51`](../../../SNFCert/Roadmap/RelBridgeB2b.lean#L51) (declaración: línea 54) · tipo: puente modelo↔R7  
- *En matemáticas:* `mem_relB2`: una fila está en `relB2 D syms s` ⇔ para unas posiciones `i<j`: (iguales y fila (4.1)) o (distintas y, si algún `b_k ∈ ⟨δ⟩`, la fila base `s − s₁ − s₂`; si ninguno, la fila base seguida del término `Θ₂`: `−s₃`).
- *Corresponde a:* B6b-1; descripción exacta de `relB2` (R029).
- *Qué comprobar:* Que la división en casos del enunciado es la de `relB2` línea por línea: es el lema que te permite leer el código de `relB2` como un enunciado matemático. Ver §3.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 13 entradas de M9 y las 4 filas»): `mem_relB2`: descripción exacta de las filas de `relB2` (iguales → (4.1); distintas → base, más `−s₃` si ningún `b_k ∈ ⟨δ⟩`) (M9). Alcance: solo qué afirma cada lema (diccionario de signos `a − b` ↔ `b₁·b₂⁻¹`; `H̄ = ker(b₁b₂⁻¹)` y restricciones; `s₁`, `s₂`, `s₃` de `relB2`; las dos direcciones modelo ↔ abstracto y el orden `δ ↔ δ⁻¹`), con el ejemplo ejecutado de `C₃×C₃`, `β = ((1,0),(0,1))` (`δ = (1,2)`, `s₁ = {(1,2),(0,1)}`, `s₂ = {(1,0),(2,1)}`, `Θ₂` con `H̄ = {(0,0),(1,1),(2,2)}` y `β|_{H̄} = (ψ,ψ)`, signo positivo de `Θ₂`); no cubre las pruebas de Lean, ni la relación (4.3) del paper (que el modelo no impone), ni que el paper y la formalización lean igual (4.2) (eso es M3 y M7). ☐ dudas: ninguna registrada


**R105 · `B2_model_to_abs`** (RelBridgeB2b.lean) — [`SNFCert/Roadmap/RelBridgeB2b.lean:254`](../../../SNFCert/Roadmap/RelBridgeB2b.lean#L254) (declaración: línea 257) · tipo: puente modelo↔R7  
- *En matemáticas:* `B2_model_to_abs`: toda fila base `s − s₁ − s₂` del modelo (posiciones `i<j`, entradas distintas) es `colEquiv (t − t₁ − t₂)` con `B2Ctx t t₁ t₂ b₁ b₂ rest H̄` una instancia de (4.2) de R7; luego `t − t₁ − t₂ − Θ₂` es un generador abstracto (`Rel.b2`) tanto para `θ = true` como `false`.
- *Corresponde a:* B6b-1.
- *Qué comprobar:* Que los `b₁, b₂` son `tc β[i]`, `tc β[j]` (en este orden) y que `s₁`, `s₂` corresponden a `t₁`, `t₂`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 13 entradas de M9 y las 4 filas»): `B2_model_to_abs`: toda fila base del modelo es `colEquiv` de un generador abstracto `Rel.b2` (M9). Alcance: solo qué afirma cada lema (diccionario de signos `a − b` ↔ `b₁·b₂⁻¹`; `H̄ = ker(b₁b₂⁻¹)` y restricciones; `s₁`, `s₂`, `s₃` de `relB2`; las dos direcciones modelo ↔ abstracto y el orden `δ ↔ δ⁻¹`), con el ejemplo ejecutado de `C₃×C₃`, `β = ((1,0),(0,1))` (`δ = (1,2)`, `s₁ = {(1,2),(0,1)}`, `s₂ = {(1,0),(2,1)}`, `Θ₂` con `H̄ = {(0,0),(1,1),(2,2)}` y `β|_{H̄} = (ψ,ψ)`, signo positivo de `Θ₂`); no cubre las pruebas de Lean, ni la relación (4.3) del paper (que el modelo no impone), ni que el paper y la formalización lean igual (4.2) (eso es M3 y M7). ☐ dudas: ninguna registrada


**R106 · `B2_abs_to_model`** (RelBridgeB2b.lean) — [`SNFCert/Roadmap/RelBridgeB2b.lean:270`](../../../SNFCert/Roadmap/RelBridgeB2b.lean#L270) (declaración: línea 274) · tipo: puente modelo↔R7  
- *En matemáticas:* `B2_abs_to_model`: toda instancia `B2Ctx t' t₁' t₂' b₁ b₂ rest H̄` de (4.2) surge de una fila base del modelo: hay `i<j` (entradas distintas) con `s₁`, `s₂` correspondiendo a `t₁'`, `t₂'` (o a `t₂'`, `t₁'`: la fila base es simétrica).
- *Corresponde a:* B6b-1.
- *Qué comprobar:* Atención al «o intercambiados»: es el origen del `δ ↔ δ⁻¹` de §3; lo cierra R111 (`_ord`).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 13 entradas de M9 y las 4 filas»): `B2_abs_to_model`: toda instancia abstracta de (4.2) sale de una fila del modelo, quizá con `b₁`, `b₂` intercambiados (M9). Alcance: solo qué afirma cada lema (diccionario de signos `a − b` ↔ `b₁·b₂⁻¹`; `H̄ = ker(b₁b₂⁻¹)` y restricciones; `s₁`, `s₂`, `s₃` de `relB2`; las dos direcciones modelo ↔ abstracto y el orden `δ ↔ δ⁻¹`), con el ejemplo ejecutado de `C₃×C₃`, `β = ((1,0),(0,1))` (`δ = (1,2)`, `s₁ = {(1,2),(0,1)}`, `s₂ = {(1,0),(2,1)}`, `Θ₂` con `H̄ = {(0,0),(1,1),(2,2)}` y `β|_{H̄} = (ψ,ψ)`, signo positivo de `Θ₂`); no cubre las pruebas de Lean, ni la relación (4.3) del paper (que el modelo no impone), ni que el paper y la formalización lean igual (4.2) (eso es M3 y M7). ☐ dudas: ninguna registrada


**R111 · `B2_abs_to_model_ord`** (RelBridgeOrd.lean) — [`SNFCert/Roadmap/RelBridgeOrd.lean:42`](../../../SNFCert/Roadmap/RelBridgeOrd.lean#L42) (declaración: línea 44) · tipo: puente modelo↔R7  
- *En matemáticas:* `B2_abs_to_model_ord`: como `B2_abs_to_model`, y además los caracteres `b₁, b₂` de la instancia abstracta son `tc` de las entradas en las posiciones `i<j` encontradas, **en este orden o intercambiados**.
- *Corresponde a:* B6c (parte 1). Necesario para el término `Θ₂` (que depende de `δ = b_i − b_j` frente a `b₁ b₂⁻¹`).
- *Qué comprobar:* Es el lema que dice exactamente en qué orden están `b₁, b₂` respecto de `β[i], β[j]`. La disyunción es la que absorbe `δ ↔ δ⁻¹` (ver `theta_inv_eq`). Ver §3.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 13 entradas de M9 y las 4 filas»): `B2_abs_to_model_ord`: el orden de `b₁`, `b₂` respecto de `β[i]`, `β[j]` (la disyunción absorbe `δ ↔ δ⁻¹`) (M9). Alcance: solo qué afirma cada lema (diccionario de signos `a − b` ↔ `b₁·b₂⁻¹`; `H̄ = ker(b₁b₂⁻¹)` y restricciones; `s₁`, `s₂`, `s₃` de `relB2`; las dos direcciones modelo ↔ abstracto y el orden `δ ↔ δ⁻¹`), con el ejemplo ejecutado de `C₃×C₃`, `β = ((1,0),(0,1))` (`δ = (1,2)`, `s₁ = {(1,2),(0,1)}`, `s₂ = {(1,0),(2,1)}`, `Θ₂` con `H̄ = {(0,0),(1,1),(2,2)}` y `β|_{H̄} = (ψ,ψ)`, signo positivo de `Θ₂`); no cubre las pruebas de Lean, ni la relación (4.3) del paper (que el modelo no impone), ni que el paper y la formalización lean igual (4.2) (eso es M3 y M7). ☐ dudas: ninguna registrada


**R112 · `kerChr`** (RelBridgeTheta.lean) — [`SNFCert/Roadmap/RelBridgeTheta.lean:52`](../../../SNFCert/Roadmap/RelBridgeTheta.lean#L52) (declaración: línea 54) · tipo: definición  
- *En matemáticas:* `kerChr hL hδ`: `ker δ = {x ∈ t.H | d x = 1}` (`d = toCircle δ`) como subgrupo de `G`; para `δ = b₁ − b₂` es `{x ∈ H | b₁ x = b₂ x}` (`B2Ctx.hHb`).
- *Corresponde a:* Paper (4.2) `H̄`.
- *Qué comprobar:* Que es un subgrupo de `t.H` y coincide con `eqSub` (R099) para `δ = b₁b₂⁻¹`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 13 entradas de M9 y las 4 filas»): `kerChr`: `ker δ = {x ∈ t.H | d x = 1}` como subgrupo; coincide con `eqSub` para `δ = b₁b₂⁻¹` (M9). Alcance: solo qué afirma cada lema (diccionario de signos `a − b` ↔ `b₁·b₂⁻¹`; `H̄ = ker(b₁b₂⁻¹)` y restricciones; `s₁`, `s₂`, `s₃` de `relB2`; las dos direcciones modelo ↔ abstracto y el orden `δ ↔ δ⁻¹`), con el ejemplo ejecutado de `C₃×C₃`, `β = ((1,0),(0,1))` (`δ = (1,2)`, `s₁ = {(1,2),(0,1)}`, `s₂ = {(1,0),(2,1)}`, `Θ₂` con `H̄ = {(0,0),(1,1),(2,2)}` y `β|_{H̄} = (ψ,ψ)`, signo positivo de `Θ₂`); no cubre las pruebas de Lean, ni la relación (4.3) del paper (que el modelo no impone), ni que el paper y la formalización lean igual (4.2) (eso es M3 y M7). ☐ dudas: ninguna registrada


**R113 · `tc_restrictChr`** (RelBridgeTheta.lean) — [`SNFCert/Roadmap/RelBridgeTheta.lean:101`](../../../SNFCert/Roadmap/RelBridgeTheta.lean#L101) (declaración: línea 104) · tipo: puente modelo↔R7  
- *En matemáticas:* `tc_restrictChr`: para `K ⊆ H`, `toCircle K (restrictChr H K b) = res Ks (toCircle H b)`: el modelo restringe la lista de valores a las entradas en `K`; R7 restringe la función por `Set.mulIndicator Ks`.
- *Corresponde a:* B6b-2; paper (3.2) `β|_H`.
- *Qué comprobar:* Que «restringir» = «mirar los valores en `K`» en ambos mundos (1 fuera de `K` en R7).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 13 entradas de M9 y las 4 filas»): `tc_restrictChr`: restringir es mirar los valores en `K` en ambos mundos (1 fuera de `K` en R7) (M9). Alcance: solo qué afirma cada lema (diccionario de signos `a − b` ↔ `b₁·b₂⁻¹`; `H̄ = ker(b₁b₂⁻¹)` y restricciones; `s₁`, `s₂`, `s₃` de `relB2`; las dos direcciones modelo ↔ abstracto y el orden `δ ↔ δ⁻¹`), con el ejemplo ejecutado de `C₃×C₃`, `β = ((1,0),(0,1))` (`δ = (1,2)`, `s₁ = {(1,2),(0,1)}`, `s₂ = {(1,0),(2,1)}`, `Θ₂` con `H̄ = {(0,0),(1,1),(2,2)}` y `β|_{H̄} = (ψ,ψ)`, signo positivo de `Θ₂`); no cubre las pruebas de Lean, ni la relación (4.3) del paper (que el modelo no impone), ni que el paper y la formalización lean igual (4.2) (eso es M3 y M7). ☐ dudas: ninguna registrada


**R114 · `restrictSym`** (RelBridgeTheta.lean) — [`SNFCert/Roadmap/RelBridgeTheta.lean:255`](../../../SNFCert/Roadmap/RelBridgeTheta.lean#L255) (declaración: línea 257) · tipo: definición  
- *En matemáticas:* `restrictSym s δ`: el símbolo `(H̄, Y, β|_{H̄})` con `H̄ = H.filter (val δ == 0)` y `β|_{H̄}` los caracteres restringidos y re-ordenados; es literalmente el `s3` de `GTab.relB2`.
- *Corresponde a:* Paper (4.2) `Θ₂`.
- *Qué comprobar:* Que `Y` se conserva y que `H̄` es el núcleo de `δ` (valor `0` = carácter trivial en ese punto).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 13 entradas de M9 y las 4 filas»): `restrictSym`: `(H̄, Y, β|_{H̄})`, el `s3` de `relB2`, con `Y` conservado (M9). Alcance: solo qué afirma cada lema (diccionario de signos `a − b` ↔ `b₁·b₂⁻¹`; `H̄ = ker(b₁b₂⁻¹)` y restricciones; `s₁`, `s₂`, `s₃` de `relB2`; las dos direcciones modelo ↔ abstracto y el orden `δ ↔ δ⁻¹`), con el ejemplo ejecutado de `C₃×C₃`, `β = ((1,0),(0,1))` (`δ = (1,2)`, `s₁ = {(1,2),(0,1)}`, `s₂ = {(1,0),(2,1)}`, `Θ₂` con `H̄ = {(0,0),(1,1),(2,2)}` y `β|_{H̄} = (ψ,ψ)`, signo positivo de `Θ₂`); no cubre las pruebas de Lean, ni la relación (4.3) del paper (que el modelo no impone), ni que el paper y la formalización lean igual (4.2) (eso es M3 y M7). ☐ dudas: ninguna registrada



### M10 · El puente general: `abstractEquivGeneral`, `bridge_general`, `bridge_general_prime`, `map_relBC_eq_rowLattice`, `map_relBC_eq_rowSpan`  (≈ 20 min, estimación)

**R066 · `abstractEquivGeneral`** (BridgeGeneral.lean) — [`SNFCert/Roadmap/BridgeGeneral.lean:34`](../../../SNFCert/Roadmap/BridgeGeneral.lean#L34) (declaración: línea 40) · tipo: puente modelo↔R7  
- *En matemáticas:* `abstractEquivGeneral E n`: el isomorfismo de `ℤ`-módulos `(FreeSym G n ⧸ relBC true) ≃ BCModel n E`, inducido por `colEquiv`: el símbolo abstracto `t` va al vector básico de la posición de su pareja del modelo.
- *Corresponde a:* Pista B (B6c). Une el `BC_n(G)` abstracto de R7 (paper) con el modelo ejecutable.
- *Qué comprobar:* Que el lado izquierdo es **el** `BC_n(G)` del paper (eso es lo que revisas en R122–R128) y que el isomorfismo es la identificación columna ↔ símbolo, no otra.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R066, R067, R068, R095 y R096»): `abstractEquivGeneral`: isomorfismo de `ℤ`-módulos `(FreeSym G n ⧸ relBC true) ≃ BCModel n E` inducido por `colEquiv` (M10). Alcance: solo qué afirma el puente (lado izquierdo = `BC_n(G)` abstracto de M6–M7, lado derecho = `BCModel` de M1–M4, isomorfismo = identificación columna ↔ símbolo); no cubre las pruebas de Lean de la cadena intermedia (`colEquiv`, lemas de (4.2), `symbolsEquiv`; M8, M9), ni que `GroupEnum` y `tab` representen bien el grupo (M5), ni `n = 0`. Axiomas comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`. ☐ dudas: ninguna registrada


**R067 · `bridge_general`** (BridgeGeneral.lean) — [`SNFCert/Roadmap/BridgeGeneral.lean:44`](../../../SNFCert/Roadmap/BridgeGeneral.lean#L44) (declaración: línea 46) · tipo: puente modelo↔R7  
- *En matemáticas:* `bridge_general E n`: `Nonempty ((FreeSym G n ⧸ relBC true) ≃+ BCModel n E)` para todo `E` y todo `n` (con `n = 0` incluido: ambos lados triviales).
- *Corresponde a:* Teorema principal de la pista B.
- *Qué comprobar:* El **lado izquierdo** es lo que defines tú: símbolos, `Rel`, `theta`, `relC`. El teorema no dice que R7 sea el paper. Aviso del propio docstring: `n = 0` es cierto pero no es sobre el paper.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R066, R067, R068, R095 y R096»): `bridge_general`: `Nonempty ((FreeSym G n ⧸ relBC true) ≃+ BCModel n E)` para todo `E` y todo `n` (M10). Alcance: solo qué afirma el puente (lado izquierdo = `BC_n(G)` abstracto de M6–M7, lado derecho = `BCModel` de M1–M4, isomorfismo = identificación columna ↔ símbolo); no cubre las pruebas de Lean de la cadena intermedia (`colEquiv`, lemas de (4.2), `symbolsEquiv`; M8, M9), ni que `GroupEnum` y `tab` representen bien el grupo (M5), ni `n = 0`. Axiomas comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`. ☐ dudas: ninguna registrada


**R068 · `bridge_general_prime`** (BridgeGeneral.lean) — [`SNFCert/Roadmap/BridgeGeneral.lean:57`](../../../SNFCert/Roadmap/BridgeGeneral.lean#L57) (declaración: línea 59) · tipo: puente modelo↔R7  
- *En matemáticas:* `bridge_general_prime E n`: `Nonempty (BCModel n E ≃+ (FreeSym G n ⧸ relBC false))`: el modelo ≅ `BC′_n(G)` (relación (4.2) sin `Θ₂`), vía `theorem52 : BC ≃ BC′` de R7.
- *Corresponde a:* Paper Teorema 5.2 (formalizado por R7).
- *Qué comprobar:* Que `relBC false` es `BC′_n(G)` (paper §5.1: (C), (V), (B2′) sin `Θ₂`). `theorem52` es un enunciado de R7, no del puente.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R066, R067, R068, R095 y R096»): `bridge_general_prime`: `BCModel n E ≃+ BC′_n(G)` vía `theorem52` (M10). Alcance: solo qué afirma el puente (lado izquierdo = `BC_n(G)` abstracto de M6–M7, lado derecho = `BCModel` de M1–M4, isomorfismo = identificación columna ↔ símbolo); no cubre las pruebas de Lean de la cadena intermedia (`colEquiv`, lemas de (4.2), `symbolsEquiv`; M8, M9), ni que `GroupEnum` y `tab` representen bien el grupo (M5), ni `n = 0`. Axiomas comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`. ☐ dudas: ninguna registrada


**R095 · `map_relBC_eq_rowLattice`** (RelBridgeAssembly.lean) — [`SNFCert/Roadmap/RelBridgeAssembly.lean:195`](../../../SNFCert/Roadmap/RelBridgeAssembly.lean#L195) (declaración: línea 198) · tipo: puente modelo↔R7  
- *En matemáticas:* `map_relBC_eq_rowLattice`: bajo `colEquiv`, el retículo `relBC true` de R7 ((C), (V), (4.1), (4.2) con `Θ₂`) es exactamente el retículo generado por las filas del modelo (antes de limpiar).
- *Corresponde a:* B6c; enunciado central del puente.
- *Qué comprobar:* Que el lado izquierdo es `relBC true` (con `Θ₂`) y el derecho `rawRows`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R066, R067, R068, R095 y R096»): `map_relBC_eq_rowLattice`: bajo `colEquiv`, `relBC true` es el retículo de las filas del modelo antes de limpiar (M10). Alcance: solo qué afirma el puente (lado izquierdo = `BC_n(G)` abstracto de M6–M7, lado derecho = `BCModel` de M1–M4, isomorfismo = identificación columna ↔ símbolo); no cubre las pruebas de Lean de la cadena intermedia (`colEquiv`, lemas de (4.2), `symbolsEquiv`; M8, M9), ni que `GroupEnum` y `tab` representen bien el grupo (M5), ni `n = 0`. Axiomas comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`. ☐ dudas: ninguna registrada


**R096 · `map_relBC_eq_rowSpan`** (RelBridgeAssembly.lean) — [`SNFCert/Roadmap/RelBridgeAssembly.lean:203`](../../../SNFCert/Roadmap/RelBridgeAssembly.lean#L203) (declaración: línea 205) · tipo: puente modelo↔R7  
- *En matemáticas:* `map_relBC_eq_rowSpan`: el mismo retículo es el espacio fila de `relMatrix #filas #símbolos relationRows`: la matriz cuya forma de Smith certifican los archivos de datos.
- *Corresponde a:* B6c.
- *Qué comprobar:* Que la matriz es la que usan `BC2_S3`, `bc_of_check`, etc. (`relationRows` limpia).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R066, R067, R068, R095 y R096»): `map_relBC_eq_rowSpan`: ese retículo es el espacio fila de `relMatrix … relationRows`, la matriz certificada por los datos (M10). Alcance: solo qué afirma el puente (lado izquierdo = `BC_n(G)` abstracto de M6–M7, lado derecho = `BCModel` de M1–M4, isomorfismo = identificación columna ↔ símbolo); no cubre las pruebas de Lean de la cadena intermedia (`colEquiv`, lemas de (4.2), `symbolsEquiv`; M8, M9), ni que `GroupEnum` y `tab` representen bien el grupo (M5), ni `n = 0`. Axiomas comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`. ☐ dudas: ninguna registrada



### M11 · `Certificate.sound` (sin etiqueta, apéndice A) y los tipos de certificado: `SparseMat.toMat`, `SparseCertificate`  (≈ 25 min, estimación)

**R132 · `SparseMat.toMat`** (Defs.lean) — [`SNFCert/Sparse/Defs.lean:38`](../../../SNFCert/Sparse/Defs.lean#L38) (declaración: línea 42) · tipo: definición  
- *En matemáticas:* `SparseMat.toMat m n X`: la entrada `(i,j)` es la suma de los valores almacenados en la columna `j` de la fila `i` (`X.getD i []`; fila vacía fuera de rango).
- *Corresponde a:* Infraestructura del verificador disperso (no es del paper). TRUST §2.
- *Qué comprobar:* Que *suma* (no «último gana») y que filas faltantes son 0; para datos bien formados (`WF`) hay a lo sumo un par por columna.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R132, R133 y las cuatro filas»): `SparseMat.toMat`: la entrada `(i,j)` es la suma de los valores guardados en la columna `j` de la fila `i`; fila ausente = 0 (M11). Alcance: solo la descripción matemática; no cubre las pruebas (Teoremas 1 y 2), los comandos (M12–M14), los archivos de datos ni el exportador, ni que la matriz de un certificado sea la de `BC_n(G)`. ☐ dudas: ninguna registrada


**R133 · `SparseCertificate`** (Soundness.lean) — [`SNFCert/Sparse/Soundness.lean:303`](../../../SNFCert/Sparse/Soundness.lean#L303) (declaración: línea 308) · tipo: definición  
- *En matemáticas:* `SparseCertificate m n`: datos de un certificado disperso para una matriz `A` de `m×n`: `U (m×m)`, `V (n×n)` unimodulares con `U A V = D` (`D` diagonal con diagonal `d`), `Uinv`, `Vinv` inversas por la derecha, `T = U A` intermedio.
- *Corresponde a:* Infraestructura (no es del paper).
- *Qué comprobar:* Que unimodularidad se certifica por inversa entera derecha (no por determinante) y que todo se lee con `SparseMat.toMat`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R132, R133 y las cuatro filas»): `SparseCertificate`: `A, U, V, Uinv, Vinv, T = U·A, d`; `check` = forma + `U·A = T` + `T·V = D` + `U·Uinv = 1` + `V·Vinv = 1` (M11). Alcance: solo la descripción matemática; no cubre las pruebas (Teoremas 1 y 2), los comandos (M12–M14), los archivos de datos ni el exportador, ni que la matriz de un certificado sea la de `BC_n(G)`. ☐ dudas: ninguna registrada



### M12 · `#snf_cert … target`: comando y los cuatro enunciados `*_target`/`*_list`  (≈ 25 min, estimación)

**R035 · `snfCertCmd`** (Cmd.lean) — [`SNFCert/Cert/Cmd.lean:356`](../../../SNFCert/Cert/Cmd.lean#L346) (declaración: línea 361) · tipo: comando  
- *En matemáticas:* `#snf_cert "F" [block …] [dense] [strict] [target t] as nombre` añade `theorem nombre : Nonempty (Coker (SparseMat.toMat m n A') ≃+ (Fin f → ℤ) × Π i, ZMod (T i))`, donde `A'` es la matriz **del archivo** (o `t` si hay `target`), `f` = nº de ceros de la diagonal `d` de `D`, `T` = lista de `|d_j| > 1`.
- *Corresponde a:* Proyecto P1 (no es del paper): Teoremas 1–2 de `Core.lean`/`Torsion.lean`; TRUST §3c–3d.
- *Qué comprobar:* Sin `target`, el teorema habla de la matriz **del archivo** (un certificado coherente de otra matriz da un teorema verdadero sobre esa otra). Con `target`, el kernel comprueba `toMat A = t`. `f` y `T` los calcula el elaborador pero el kernel los compara con `d`. Mala lectura: creer que la matriz es la de `BC_n(G)`; eso solo lo dan `#bc_cert`/`#bc_auto`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de M12 a M14»): `snfCertCmd`: `#snf_cert … [target t]` añade `Nonempty (Coker M ≃+ ℤ^f × Π ℤ/Tᵢ)` con `M` la matriz del archivo (o `t` con `target`); no dice que sea la de `BC_n(G)` (M12). Alcance: solo qué afirma el comando o teorema, con la ejecución de `demo/Demo2_target.lean` (aceptado: `S3_t : 10×7`, rango libre 0, torsión `[2]`; rechazado: «first differing entry (0,0): the certificate's A has 1, the target has 2»; `strict`: acepta `[2,4]` y rechaza `[2,3]`); no cubre las pruebas de Lean, el código del elaborador (parseo, caché, procesos externos), `#bc_auto`, ni que la matriz sea la de `BC_n(G)`. ☐ dudas: ninguna registrada


**R040 · `sparse_group_target`** (Target.lean) — [`SNFCert/Cert/Target.lean:71`](../../../SNFCert/Cert/Target.lean#L71) (declaración: línea 75) · tipo: enunciado (teorema)  
- *En matemáticas:* `sparse_group_target`: dado `M : Matrix (Fin m) (Fin n) ℤ` del usuario, si `SparseMat.toMat m n A = M` (decidido por el kernel) y el certificado pasa los cinco chequeos, entonces `Coker M ≃+ ℤ^f × Π ℤ/T_i`. `A` solo aparece en hipótesis.
- *Corresponde a:* Tarea L6 (cierra el hueco «el archivo decide la matriz»); TRUST §3c.
- *Qué comprobar:* Que la conclusión menciona `M` y no `A`; que `hM` es igualdad de matrices entera (entrada a entrada). Mala lectura: que `target` verifique que `M` sea la matriz de `BC_n(G)` (no lo hace).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de M12 a M14»): `sparse_group_target`: la conclusión habla de `M` del usuario; `A` solo aparece en hipótesis (`hM : toMat A = M`) (M12). Alcance: solo qué afirma el comando o teorema, con la ejecución de `demo/Demo2_target.lean` (aceptado: `S3_t : 10×7`, rango libre 0, torsión `[2]`; rechazado: «first differing entry (0,0): the certificate's A has 1, the target has 2»; `strict`: acepta `[2,4]` y rechaza `[2,3]`); no cubre las pruebas de Lean, el código del elaborador (parseo, caché, procesos externos), `#bc_auto`, ni que la matriz sea la de `BC_n(G)`. ☐ dudas: ninguna registrada


**R041 · `dense_group_target`** (Target.lean) — [`SNFCert/Cert/Target.lean:89`](../../../SNFCert/Cert/Target.lean#L89) (declaración: línea 92) · tipo: enunciado (teorema)  
- *En matemáticas:* `dense_group_target`: como R040 para el verificador denso; además `A` debe tener exactamente `m` filas de longitud `n` (`WF m n A`), para que el relleno/truncado de `toMat` no permita un certificado de otra forma.
- *Corresponde a:* Tarea L6.
- *Qué comprobar:* Que `WF` es la condición de forma exacta (si falta, `toMat` podría igualar entradas con padding).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de M12 a M14»): `dense_group_target`: como R040 para el verificador denso, más `WF m n A` (forma exacta) (M12). Alcance: solo qué afirma el comando o teorema, con la ejecución de `demo/Demo2_target.lean` (aceptado: `S3_t : 10×7`, rango libre 0, torsión `[2]`; rechazado: «first differing entry (0,0): the certificate's A has 1, the target has 2»; `strict`: acepta `[2,4]` y rechaza `[2,3]`); no cubre las pruebas de Lean, el código del elaborador (parseo, caché, procesos externos), `#bc_auto`, ni que la matriz sea la de `BC_n(G)`. ☐ dudas: ninguna registrada


**R042 · `sparse_group_list`** (Target.lean) — [`SNFCert/Cert/Target.lean:105`](../../../SNFCert/Cert/Target.lean#L105) (declaración: línea 108) · tipo: enunciado (teorema)  
- *En matemáticas:* `sparse_group_list`: objetivo dado como lista densa `Td` (con `WF m n Td`); el teorema habla de `toMat m n Td` y el kernel prueba que es la matriz `A` del archivo.
- *Corresponde a:* Tarea L6.
- *Qué comprobar:* Que la forma de `Td` (`m` filas de `n`) se lee de la lista: no puede expresar `0×n` (TRUST §3d).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de M12 a M14»): `sparse_group_list`: objetivo como lista densa `Td` con `WF`; no puede expresar `0×n` (M12). Alcance: solo qué afirma el comando o teorema, con la ejecución de `demo/Demo2_target.lean` (aceptado: `S3_t : 10×7`, rango libre 0, torsión `[2]`; rechazado: «first differing entry (0,0): the certificate's A has 1, the target has 2»; `strict`: acepta `[2,4]` y rechaza `[2,3]`); no cubre las pruebas de Lean, el código del elaborador (parseo, caché, procesos externos), `#bc_auto`, ni que la matriz sea la de `BC_n(G)`. ☐ dudas: ninguna registrada


**R043 · `dense_group_list`** (Target.lean) — [`SNFCert/Cert/Target.lean:121`](../../../SNFCert/Cert/Target.lean#L121) (declaración: línea 123) · tipo: enunciado (teorema)  
- *En matemáticas:* `dense_group_list`: verificador denso con objetivo lista densa; `Td` y `A` tienen ambos `m` filas de `n`.
- *Corresponde a:* Tarea L6.
- *Qué comprobar:* Igual que R042.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de M12 a M14»): `dense_group_list`: verificador denso con objetivo lista densa; `Td` y `A` con `m` filas de `n` (M12). Alcance: solo qué afirma el comando o teorema, con la ejecución de `demo/Demo2_target.lean` (aceptado: `S3_t : 10×7`, rango libre 0, torsión `[2]`; rechazado: «first differing entry (0,0): the certificate's A has 1, the target has 2»; `strict`: acepta `[2,4]` y rechaza `[2,3]`); no cubre las pruebas de Lean, el código del elaborador (parseo, caché, procesos externos), `#bc_auto`, ni que la matriz sea la de `BC_n(G)`. ☐ dudas: ninguna registrada



### M13 · `#bc_cert` y el teorema genérico: `bc_table_dense`, `bc_table_sparse`, comando, `bc_of_check`, `bc_of_table_data`  (≈ 25 min, estimación)

**R045 · `bc_table_dense`** (BCCert.lean) — [`SNFCert/Lib/BCCert.lean:45`](../../../SNFCert/Lib/BCCert.lean#L45) (declaración: línea 49) · tipo: enunciado (teorema)  
- *En matemáticas:* `bc_table_dense`: para el grupo `Carrier T hT` de una tabla de Cayley y `n`: si la lista densa `A` **es** la matriz de relaciones que calcula el modelo (`hA`) y `U A V = D`, `U Uinv = 1`, `V Vinv = 1`, `D` diagonal, entonces `BCModel n (enum T hT) ≃+ ℤ^f × Π ℤ/L_i`.
- *Corresponde a:* Tarea F4; modelo de `BC/Model.lean`.
- *Qué comprobar:* `hA : denseRows k (relationRows n) = A`: la matriz sale del modelo, no del archivo. `hm`, `hk` son los tamaños que el modelo calcula. Para `n = 0` el enunciado es trivial (fuera de la spec).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de M12 a M14»): `bc_table_dense`: si `A` es la matriz que calcula el modelo (`hA`) y el certificado denso pasa, `BCModel n (enum T hT) ≃+ ℤ^f × Π ℤ/Lᵢ` (M13). Alcance: solo qué afirma el comando o teorema, con la ejecución de `demo/Demo3_bc_cert.lean` (aceptado: `BC_2(S3) ≃+ ℤ^0 × Π ℤ/dᵢ` con `d = [2]`, `A` de 26×11; rechazado un `A` manipulado: «entry (0,0) is 1 in the model's matrix and 2 in the certificate's A», sin declaración residual); no cubre las pruebas de Lean, el código del elaborador, `#bc_auto`, `n = 0`, ni que el archivo de la tabla sea el grupo que se nombra. ☐ dudas: ninguna registrada


**R046 · `bc_table_sparse`** (BCCert.lean) — [`SNFCert/Lib/BCCert.lean:61`](../../../SNFCert/Lib/BCCert.lean#L61) (declaración: línea 64) · tipo: enunciado (teorema)  
- *En matemáticas:* `bc_table_sparse`: lo mismo con certificado disperso (`SparseCertificate`).
- *Corresponde a:* Tarea F4.
- *Qué comprobar:* Que `hA` compara la vista densa del `A` disperso con `denseRows k (relationRows n)`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de M12 a M14»): `bc_table_sparse`: lo mismo con certificado disperso (M13). Alcance: solo qué afirma el comando o teorema, con la ejecución de `demo/Demo3_bc_cert.lean` (aceptado: `BC_2(S3) ≃+ ℤ^0 × Π ℤ/dᵢ` con `d = [2]`, `A` de 26×11; rechazado un `A` manipulado: «entry (0,0) is 1 in the model's matrix and 2 in the certificate's A», sin declaración residual); no cubre las pruebas de Lean, el código del elaborador, `#bc_auto`, `n = 0`, ni que el archivo de la tabla sea el grupo que se nombra. ☐ dudas: ninguna registrada


**R047 · `bcCertCmd`** (BCCert.lean) — [`SNFCert/Lib/BCCert.lean:275`](../../../SNFCert/Lib/BCCert.lean#L274) y [`SNFCert/Lib/BCCert.lean:282`](../../../SNFCert/Lib/BCCert.lean#L281) (declaración: línea 284) · tipo: comando  
- *En matemáticas:* `#bc_cert group "g.txt" n k cert "c.txt" [dense] as T` declara `T.table` (tabla del archivo), `T.isGroup : IsGroupTab` y `T : Nonempty (BCModel n (enum T.table T.isGroup) ≃+ (Fin f → ℤ) × Π i, ZMod (L i))`. El kernel comprueba que el `A` del certificado es `denseRows (relationRows n)` calculada por el modelo.
- *Corresponde a:* Tarea F4. Las dos líneas con `REVIEW` (274, 281) están en la misma docstring.
- *Qué comprobar:* Que `f`, `L` salen de la diagonal `D` del certificado pero el kernel las valida; que `n` es el número escrito en el comando; que el orden de los elementos es el de la tabla. No cubierto: `n = 0`, independencia del orden de la tabla (hueco 2, parcialmente cerrado abstractamente).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de M12 a M14»): `bcCertCmd`: `#bc_cert group "g" n k cert "c" as T` declara `T.table`, `T.isGroup` y el teorema; el kernel recalcula la matriz del modelo (M13). Alcance: solo qué afirma el comando o teorema, con la ejecución de `demo/Demo3_bc_cert.lean` (aceptado: `BC_2(S3) ≃+ ℤ^0 × Π ℤ/dᵢ` con `d = [2]`, `A` de 26×11; rechazado un `A` manipulado: «entry (0,0) is 1 in the model's matrix and 2 in the certificate's A», sin declaración residual); no cubre las pruebas de Lean, el código del elaborador, `#bc_auto`, `n = 0`, ni que el archivo de la tabla sea el grupo que se nombra. ☐ dudas: ninguna registrada


**R049 · `bc_of_check`** (BCGeneric.lean) — [`SNFCert/Lib/BCGeneric.lean:31`](../../../SNFCert/Lib/BCGeneric.lean#L31) (declaración: línea 44) · tipo: enunciado (teorema)  
- *En matemáticas:* `bc_of_check`: para **cualquier** `E : GroupEnum G` y `n`, si `c` es un certificado denso `m × k` cuya `A` es la matriz del modelo (`hA`, con `hm`, `hk` los tamaños) y `c.check = true`, entonces `BCModel n E ≃+ ℤ^f × Π ℤ/dᵢ` con `f`, `d` leídos de la diagonal de `D`.
- *Corresponde a:* Tarea L4; usa `PresentedGroup.equiv_of_check` + `Certificate.sound`.
- *Qué comprobar:* Que el alcance es `n : ℕ` cualquiera pero la spec solo cubre `n ≥ 1` (para `n = 0` el modelo es trivial y **no** es `BC₀(G) = ℤ` del paper); que no hay hipótesis `n ≥ 1`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de M12 a M14»): `bc_of_check`: para cualquier `GroupEnum E` y `n` con `A` = matriz del modelo; sin hipótesis `n ≥ 1` (M13). Alcance: solo qué afirma el comando o teorema, con la ejecución de `demo/Demo3_bc_cert.lean` (aceptado: `BC_2(S3) ≃+ ℤ^0 × Π ℤ/dᵢ` con `d = [2]`, `A` de 26×11; rechazado un `A` manipulado: «entry (0,0) is 1 in the model's matrix and 2 in the certificate's A», sin declaración residual); no cubre las pruebas de Lean, el código del elaborador, `#bc_auto`, `n = 0`, ni que el archivo de la tabla sea el grupo que se nombra. ☐ dudas: ninguna registrada


**R050 · `bc_of_table_data`** (BCGeneric.lean) — [`SNFCert/Lib/BCGeneric.lean:178`](../../../SNFCert/Lib/BCGeneric.lean#L178) (declaración: línea 181) · tipo: enunciado (teorema)  
- *En matemáticas:* `bc_of_table_data`: para el grupo `Carrier T hT` de una tabla de Cayley, las hipótesis se enuncian para `T.toGTab` (la tabla *como la escribió el usuario*), porque `enum_tab` prueba que el modelo calcula exactamente esa tabla.
- *Corresponde a:* Tarea L4.
- *Qué comprobar:* Que `enum_tab` es lo que identifica la tabla del usuario con la que ve el modelo.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de M12 a M14»): `bc_of_table_data`: hipótesis enunciadas para la tabla del usuario (`T.toGTab`), por `enum_tab` (M13). Alcance: solo qué afirma el comando o teorema, con la ejecución de `demo/Demo3_bc_cert.lean` (aceptado: `BC_2(S3) ≃+ ℤ^0 × Π ℤ/dᵢ` con `d = [2]`, `A` de 26×11; rechazado un `A` manipulado: «entry (0,0) is 1 in the model's matrix and 2 in the certificate's A», sin declaración residual); no cubre las pruebas de Lean, el código del elaborador, `#bc_auto`, `n = 0`, ni que el archivo de la tabla sea el grupo que se nombra. ☐ dudas: ninguna registrada



### M14 · Grupo desde una tabla de Cayley: `FinGroupTable`, `IsGroupTab`, `Carrier`, `instGroup`, `enum`  (≈ 15 min, estimación)

**R051 · `FinGroupTable`** (GroupTab.lean) — [`SNFCert/Lib/GroupTab.lean:29`](../../../SNFCert/Lib/GroupTab.lean#L29) (declaración: línea 34) · tipo: definición  
- *En matemáticas:* `FinGroupTable`: los datos de una tabla de Cayley: `size = k`, `rows[i][j]` = índice de `i·j` (fila = factor izquierdo), `one` = el índice que se afirma es el neutro. Aún no es un grupo.
- *Corresponde a:* Tarea L3; spec formats.
- *Qué comprobar:* Fila = izquierdo, columna = derecho (igual que R017). Nada se afirma aún.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de M12 a M14»): `FinGroupTable`: `size`, `rows[i][j]` = índice de `i·j` (fila = factor izquierdo), `one`; aún no es un grupo (M14). Alcance: solo qué afirma cada definición, con la ejecución del comando sobre `tests/golden/bad_nonassoc.group` (rechazada: «element 2 has no left inverse») y `bad_truncated.group` (rechazada: «the table has 3 rows, `order 6` requires 6»); `IsGroupTab` solo verifica que la tabla es un grupo, no que sea el grupo que se quiere; no cubre las pruebas de Lean. ☐ dudas: ninguna registrada


**R052 · `IsGroupTab`** (GroupTab.lean) — [`SNFCert/Lib/GroupTab.lean:107`](../../../SNFCert/Lib/GroupTab.lean#L107) (declaración: línea 114) · tipo: definición  
- *En matemáticas:* `IsGroupTab T`: la tabla es `size×size` con índices `< size` (cerrado), `one` es neutro bilátero, todo `x` tiene inverso por la izquierda, y `(a·b)·c = a·(b·c)` para todos los índices.
- *Corresponde a:* Axiomas de grupo.
- *Qué comprobar:* Que los axiomas son los de grupo (inverso izquierdo + neutro izquierdo + asociatividad bastan). Un grupo *distinto del que piensas* también pasa: lo que se verifica es solo que la tabla es un grupo.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de M12 a M14»): `IsGroupTab`: forma `size×size`, clausura, neutro bilátero, inverso por la izquierda y asociatividad (M14). Alcance: solo qué afirma cada definición, con la ejecución del comando sobre `tests/golden/bad_nonassoc.group` (rechazada: «element 2 has no left inverse») y `bad_truncated.group` (rechazada: «the table has 3 rows, `order 6` requires 6»); `IsGroupTab` solo verifica que la tabla es un grupo, no que sea el grupo que se quiere; no cubre las pruebas de Lean. ☐ dudas: ninguna registrada


**R054 · `Carrier`** (GroupTab.lean) — [`SNFCert/Lib/GroupTab.lean:246`](../../../SNFCert/Lib/GroupTab.lean#L246) (declaración: línea 249) · tipo: definición  
- *En matemáticas:* `Carrier T hT`: los elementos del grupo de una tabla; una envoltura de `Fin T.size`.
- *Corresponde a:* Tarea L3.
- *Qué comprobar:* Solo ingeniería (evitar las instancias de `Mul`/`Group` de Mathlib sobre `Fin`).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de M12 a M14»): `Carrier`: los elementos del grupo de una tabla, envoltura de `Fin T.size` (M14). Alcance: solo qué afirma cada definición, con la ejecución del comando sobre `tests/golden/bad_nonassoc.group` (rechazada: «element 2 has no left inverse») y `bad_truncated.group` (rechazada: «the table has 3 rows, `order 6` requires 6»); `IsGroupTab` solo verifica que la tabla es un grupo, no que sea el grupo que se quiere; no cubre las pruebas de Lean. ☐ dudas: ninguna registrada


**R055 · `instance instGroup`** (GroupTab.lean) — [`SNFCert/Lib/GroupTab.lean:274`](../../../SNFCert/Lib/GroupTab.lean#L274) (declaración: línea 277) · tipo: definición  
- *En matemáticas:* `instGroup : Group (Carrier T hT)` construida con `Group.ofLeftAxioms`; la multiplicación es, por `rfl`, `T.mul` en índices.
- *Corresponde a:* Axiomas de grupo.
- *Qué comprobar:* Que cada axioma es el campo correspondiente de `IsGroupTab` y que `mul_val` es `rfl` (la multiplicación del grupo *es* la tabla).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de M12 a M14»): `instGroup`: `Group (Carrier T hT)` con `Group.ofLeftAxioms`; la multiplicación es `T.mul` por `rfl` (M14). Alcance: solo qué afirma cada definición, con la ejecución del comando sobre `tests/golden/bad_nonassoc.group` (rechazada: «element 2 has no left inverse») y `bad_truncated.group` (rechazada: «the table has 3 rows, `order 6` requires 6»); `IsGroupTab` solo verifica que la tabla es un grupo, no que sea el grupo que se quiere; no cubre las pruebas de Lean. ☐ dudas: ninguna registrada


**R056 · `enum`** (GroupTab.lean) — [`SNFCert/Lib/GroupTab.lean:284`](../../../SNFCert/Lib/GroupTab.lean#L284) (declaración: línea 286) · tipo: definición  
- *En matemáticas:* `enum T hT : GroupEnum (Carrier T hT)`: enumeración por `0, 1, …, size−1`; `nodup` y `complete` se prueban una vez (`List.finRange`).
- *Corresponde a:* Tarea L3.
- *Qué comprobar:* Que el orden de enumeración es el de la tabla del usuario.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de M12 a M14»): `enum`: `GroupEnum (Carrier T hT)` por `0, …, size−1`, en el orden de la tabla del usuario (M14). Alcance: solo qué afirma cada definición, con la ejecución del comando sobre `tests/golden/bad_nonassoc.group` (rechazada: «element 2 has no left inverse») y `bad_truncated.group` (rechazada: «the table has 3 rows, `order 6` requires 6»); `IsGroupTab` solo verifica que la tabla es un grupo, no que sea el grupo que se quiere; no cubre las pruebas de Lean. ☐ dudas: ninguna registrada



### M15 · Completitud de caracteres y subgrupos (B3/B4): `zeta`, `IsListOf`, `toCircle`, `toCircle_surjective`, `chars_bridge`, `subgroups_complete`  (≈ 25 min, estimación)

**R079 · `zeta`** (CharBridge.lean) — [`SNFCert/Roadmap/CharBridge.lean:34`](../../../SNFCert/Roadmap/CharBridge.lean#L34) (declaración: línea 36) · tipo: definición  
- *En matemáticas:* `zeta D = exp(2πi/D) ∈ Circle`. El valor `k ∈ ℤ/D` del modelo representa `ζ_D^k`.
- *Corresponde a:* Spec §2: `H^∨ ≅ {χ : H → ZMod D}`, valor `k` ↔ `ζ_D^k`.
- *Qué comprobar:* Que se fija **un** generador `ζ_D` de `μ_D`; otro generador daría otro isomorfismo `ℤ/D ≅ μ_D` pero el mismo conjunto de caracteres.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R079, R080, R081, R084, R088 y R118»): `zeta`: `ζ_D = exp(2πi/D)`; el valor `k ∈ ℤ/D` representa `ζ_D^k` (M15). Alcance: solo qué afirma cada definición o teorema (el modelo no se deja ningún carácter ni subgrupo, y lo que lista es lo que dice; `IsListOf` fuerza igualdad de conjuntos; `toCircle` es una biyección de `T.chars D H` en los caracteres de `Hs`; `T.subgroups` recorre exactamente los subgrupos de `G`), con la comprobación de S₃ de M5 (6 subgrupos, `|H^∨| = |H|`) y axiomas comprobados el 2 dic 2026 (solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, que `T.subgroups` no tenga duplicados, ni que la tabla sea la del grupo (`GroupEnum.tab_spec`). ☐ dudas: ninguna registrada


**R080 · `IsListOf`** (CharBridge.lean) — [`SNFCert/Roadmap/CharBridge.lean:652`](../../../SNFCert/Roadmap/CharBridge.lean#L652) (declaración: línea 655) · tipo: definición  
- *En matemáticas:* `IsListOf H Hs`: la lista de índices `H` *es* el subgrupo `Hs` de `G`: sin duplicados, índices válidos, y `g ∈ Hs ⇔ índice de g ∈ H`.
- *Corresponde a:* B3: único enlace entre subgrupos de Lean (`IsChr`, `Sym`) y las listas de `T.subgroups`.
- *Qué comprobar:* Que los tres campos fuerzan igualdad de conjuntos. Un error aquí invalidaría el puente de caracteres y de símbolos.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R079, R080, R081, R084, R088 y R118»): `IsListOf H Hs`: la lista de índices `H` es el subgrupo `Hs` (`nodup`, índices válidos, `g ∈ Hs ⇔ idx g ∈ H`) (M15). Alcance: solo qué afirma cada definición o teorema (el modelo no se deja ningún carácter ni subgrupo, y lo que lista es lo que dice; `IsListOf` fuerza igualdad de conjuntos; `toCircle` es una biyección de `T.chars D H` en los caracteres de `Hs`; `T.subgroups` recorre exactamente los subgrupos de `G`), con la comprobación de S₃ de M5 (6 subgrupos, `|H^∨| = |H|`) y axiomas comprobados el 2 dic 2026 (solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, que `T.subgroups` no tenga duplicados, ni que la tabla sea la del grupo (`GroupEnum.tab_spec`). ☐ dudas: ninguna registrada


**R081 · `toCircle`** (CharBridge.lean) — [`SNFCert/Roadmap/CharBridge.lean:709`](../../../SNFCert/Roadmap/CharBridge.lean#L709) (declaración: línea 720) · tipo: definición  
- *En matemáticas:* `toCircle E D H χ : G → Circle`: `exp(2πi·χ(g)/D)` si `g ∈ H` y `1` fuera de `H` (la codificación `IsChr` de R7).
- *Corresponde a:* B3; paper §3–4 (caracteres como homomorfismos a `ℂ^×`).
- *Qué comprobar:* Que `ζ_D^k` con `ζ_D = Circle.exp(2π/D)` y que fuera de `H` es `1`. Que la suma `+` de caracteres del modelo es el producto en `Circle`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R079, R080, R081, R084, R088 y R118»): `toCircle`: `exp(2πi·χ(g)/D)` si `g ∈ H` y `1` fuera de `H` (M15). Alcance: solo qué afirma cada definición o teorema (el modelo no se deja ningún carácter ni subgrupo, y lo que lista es lo que dice; `IsListOf` fuerza igualdad de conjuntos; `toCircle` es una biyección de `T.chars D H` en los caracteres de `Hs`; `T.subgroups` recorre exactamente los subgrupos de `G`), con la comprobación de S₃ de M5 (6 subgrupos, `|H^∨| = |H|`) y axiomas comprobados el 2 dic 2026 (solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, que `T.subgroups` no tenga duplicados, ni que la tabla sea la del grupo (`GroupEnum.tab_spec`). ☐ dudas: ninguna registrada


**R084 · `toCircle_surjective`** (CharBridge.lean) — [`SNFCert/Roadmap/CharBridge.lean:783`](../../../SNFCert/Roadmap/CharBridge.lean#L783) (declaración: línea 785) · tipo: puente modelo↔R7  
- *En matemáticas:* (c) `toCircle_surjective`: todo `b` con `IsChr Hs b` es `toCircle χ` para algún `χ ∈ T.chars T.exponent H` (completitud de `chars`).
- *Corresponde a:* B3.
- *Qué comprobar:* Que dice «todo carácter está en la lista», que es la afirmación de completitud de R003.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R079, R080, R081, R084, R088 y R118»): `toCircle_surjective`: todo carácter `b` de `Hs` (`IsChr Hs b`) es `toCircle χ` para algún `χ ∈ T.chars T.exponent H` (M15). Alcance: solo qué afirma cada definición o teorema (el modelo no se deja ningún carácter ni subgrupo, y lo que lista es lo que dice; `IsListOf` fuerza igualdad de conjuntos; `toCircle` es una biyección de `T.chars D H` en los caracteres de `Hs`; `T.subgroups` recorre exactamente los subgrupos de `G`), con la comprobación de S₃ de M5 (6 subgrupos, `|H^∨| = |H|`) y axiomas comprobados el 2 dic 2026 (solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, que `T.subgroups` no tenga duplicados, ni que la tabla sea la del grupo (`GroupEnum.tab_spec`). ☐ dudas: ninguna registrada


**R088 · `chars_bridge`** (CharBridge.lean) — [`SNFCert/Roadmap/CharBridge.lean:976`](../../../SNFCert/Roadmap/CharBridge.lean#L976) (declaración: línea 983) · tipo: puente modelo↔R7  
- *En matemáticas:* `chars_bridge`: para cada `H ∈ T.subgroups` existe `Hs : Subgroup G` con `IsListOf E H Hs` y (solidez, inyectividad, completitud) de `toCircle` sobre `T.chars`: es una biyección de `H^∨` del modelo en los caracteres de `Hs`.
- *Corresponde a:* B3 (resumen).
- *Qué comprobar:* Que la biyección es entre `T.chars D H` y `{b | IsChr Hs b}`; *no* cubre que todo subgrupo esté en `T.subgroups` (eso es B4, R118).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R079, R080, R081, R084, R088 y R118»): `chars_bridge`: solidez, inyectividad y completitud de `toCircle` sobre `T.chars` (biyección con los caracteres de `Hs`) (M15). Alcance: solo qué afirma cada definición o teorema (el modelo no se deja ningún carácter ni subgrupo, y lo que lista es lo que dice; `IsListOf` fuerza igualdad de conjuntos; `toCircle` es una biyección de `T.chars D H` en los caracteres de `Hs`; `T.subgroups` recorre exactamente los subgrupos de `G`), con la comprobación de S₃ de M5 (6 subgrupos, `|H^∨| = |H|`) y axiomas comprobados el 2 dic 2026 (solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, que `T.subgroups` no tenga duplicados, ni que la tabla sea la del grupo (`GroupEnum.tab_spec`). ☐ dudas: ninguna registrada


**R118 · `subgroups_complete`** (SubgroupBridge.lean) — [`SNFCert/Roadmap/SubgroupBridge.lean:666`](../../../SNFCert/Roadmap/SubgroupBridge.lean#L666) (declaración: línea 673) · tipo: enunciado (teorema)  
- *En matemáticas:* `subgroups_complete` (B4): para todo `Hs : Subgroup G` existe `H ∈ E.tab.subgroups` con `IsListOf E H Hs`. Junto con la solidez, la suma sobre `T.subgroups` recorre exactamente los subgrupos de `G`.
- *Corresponde a:* Tarea B4; spec §2 paso 2.
- *Qué comprobar:* Que `IsListOf` (R080) es la noción correcta de «la lista es el subgrupo». Cierra la completitud de `T.subgroups` en general.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R079, R080, R081, R084, R088 y R118»): `subgroups_complete`: para todo `Hs : Subgroup G` existe `H ∈ E.tab.subgroups` con `IsListOf E H Hs` (M15). Alcance: solo qué afirma cada definición o teorema (el modelo no se deja ningún carácter ni subgrupo, y lo que lista es lo que dice; `IsListOf` fuerza igualdad de conjuntos; `toCircle` es una biyección de `T.chars D H` en los caracteres de `Hs`; `T.subgroups` recorre exactamente los subgrupos de `G`), con la comprobación de S₃ de M5 (6 subgrupos, `|H^∨| = |H|`) y axiomas comprobados el 2 dic 2026 (solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, que `T.subgroups` no tenga duplicados, ni que la tabla sea la del grupo (`GroupEnum.tab_spec`). ☐ dudas: ninguna registrada



### Apéndice A (de la sección 4): declaraciones **sin** etiqueta `REVIEW` que también forman parte de lo confiado

El grep de `REVIEW` no las ve, pero un error ahí tendría el mismo efecto que un error en un enunciado `REVIEW`. Ubicaciones LEÍDAS en este árbol; estimación de lectura ≈ 60–90 min en total.

| declaración | ubicación | por qué hay que leerla | veredicto |
|---|---|---|---|
| `Coker`, `rowSpan` | `SNFCert/Core.lean:26,30` | `Coker A = ℤⁿ ⧸ rowSpan A`: filas = relaciones (opuesto a Julia, que usa `coker(Aᵀ)`) | ☑ aprobado por el estudiante, 2 dic 2026 («Sí, apruebo R132, R133 y las cuatro filas»); Alcance: solo la descripción matemática; no cubre las pruebas (Teoremas 1 y 2), los comandos (M12–M14), los archivos de datos ni el exportador, ni que la matriz de un certificado sea la de `BC_n(G)`. |
| `IsDiagRect`, `diagEntry`, `freeRank`, `torsionInvariants` | `SNFCert/Core.lean:35,44,48,51` | qué es «diagonal», rango libre y lista de torsión (`|d_j| > 1`) | ☑ aprobado por el estudiante, 2 dic 2026 («Sí, apruebo R132, R133 y las cuatro filas»); Alcance: solo la descripción matemática; no cubre las pruebas (Teoremas 1 y 2), los comandos (M12–M14), los archivos de datos ni el exportador, ni que la matriz de un certificado sea la de `BC_n(G)`. |
| `Certificate.check`, `Certificate.sound` | `SNFCert/Checker.lean:57,91` | **el** teorema de verificación; la regla 2 prohíbe cambiarlo | ☑ aprobado por el estudiante, 2 dic 2026 («Sí, apruebo R132, R133 y las cuatro filas»); Alcance: solo la descripción matemática; no cubre las pruebas (Teoremas 1 y 2), los comandos (M12–M14), los archivos de datos ni el exportador, ni que la matriz de un certificado sea la de `BC_n(G)`. |
| `toMat`, `WF` | `SNFCert/Checker.lean:22,26` | de `List (List ℤ)` a matriz (rellena/trunca; `WF` fija la forma) | ☑ aprobado por el estudiante, 2 dic 2026 («Sí, apruebo R132, R133 y las cuatro filas»); Alcance: solo la descripción matemática; no cubre las pruebas (Teoremas 1 y 2), los comandos (M12–M14), los archivos de datos ni el exportador, ni que la matriz de un certificado sea la de `BC_n(G)`. |
| `PresentedGroup`, `relMatrix`, `dropTrivialRows` | `SNFCert/Presentation.lean:33,39,53` | `BCModel` es `PresentedGroup …`; `dropTrivialRows` no cambia el retículo | ☑ aprobado por el estudiante, 2 dic 2026 («Sí, apruebo R130, R131, R147, R148 y las cinco filas»); Alcance: solo qué afirma cada definición, teorema o herramienta (`Ψ` y `Φ` de §5.4, `theorem52` como el isomorfismo inducido por `Ψ` con inverso inducido por `Φ`, transferencia de isomorfismos del modelo al grupo abstracto, y las herramientas de orden, caracteres y tabla del grupo; axiomas de `theorem52`, `theorem52_mk`, `theorem52_symm_mk`, `abstract_of_model` y `BCModel_enum_independent` comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, que la `μ` de `Subgroup G` usada en `Phi` coincida con la del paper (la coincidencia sobre `[K,H]` no está formalizada en el proyecto), ni que `lexLt` sea un orden total (se supone). |
| `symbolsEquiv` | `SNFCert/Roadmap/SymBridge2.lean:216` | **la** biyección entre símbolos del modelo y símbolos abstractos (M8); los 3 campos de R119 | ☑ aprobado por el estudiante, 2 dic 2026 («Sí, apruebo R119, R120, R093 y symbolsEquiv»); Alcance: solo qué dice el diccionario (mismo `H`, mismo `Y`, mismo multiconjunto de caracteres vía `toCircle`; `symbolsEquiv` es la biyección símbolos del modelo ↔ símbolos abstractos), con el ejemplo de S₃ (símbolo 4 ↔ `(C₃, C₃, {χ})`, símbolo 7 ↔ `{χ, χ²}`) y axiomas comprobados el 2 dic 2026 (solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean (`exists_rel`, `exists_model`, `rel_inj`), ni la completitud de subgrupos y caracteres (M15), ni B3/B4. |
| `theta_inv_eq`, `theta_b2_kernel`, `theta_b2_pos`, `theta_b2_neg` | `SNFCert/Roadmap/RelBridgeOrd.lean:133,147,179,190` | el cierre de (4.2) con `Θ₂` (sección 3.4) | ☑ aprobado por el estudiante, 2 dic 2026 («Sí, apruebo las 13 entradas de M9 y las 4 filas»); Alcance: solo qué afirma cada lema (diccionario de signos `a − b` ↔ `b₁·b₂⁻¹`; `H̄ = ker(b₁b₂⁻¹)` y restricciones; `s₁`, `s₂`, `s₃` de `relB2`; las dos direcciones modelo ↔ abstracto y el orden `δ ↔ δ⁻¹`), con el ejemplo ejecutado de `C₃×C₃`, `β = ((1,0),(0,1))` (`δ = (1,2)`, `s₁ = {(1,2),(0,1)}`, `s₂ = {(1,0),(2,1)}`, `Θ₂` con `H̄ = {(0,0),(1,1),(2,2)}` y `β|_{H̄} = (ψ,ψ)`, signo positivo de `Θ₂`); no cubre las pruebas de Lean, ni la relación (4.3) del paper (que el modelo no impone), ni que el paper y la formalización lean igual (4.2) (eso es M3 y M7). |
| `side_iff_theta`, `theta_row_eq` | `SNFCert/Roadmap/RelBridgeTheta.lean:224,307` | condición lateral modelo ⇔ R7 y contribución de `Θ₂` | ☑ aprobado por el estudiante, 2 dic 2026 («Sí, apruebo las 13 entradas de M9 y las 4 filas»); Alcance: solo qué afirma cada lema (diccionario de signos `a − b` ↔ `b₁·b₂⁻¹`; `H̄ = ker(b₁b₂⁻¹)` y restricciones; `s₁`, `s₂`, `s₃` de `relB2`; las dos direcciones modelo ↔ abstracto y el orden `δ ↔ δ⁻¹`), con el ejemplo ejecutado de `C₃×C₃`, `β = ((1,0),(0,1))` (`δ = (1,2)`, `s₁ = {(1,2),(0,1)}`, `s₂ = {(1,0),(2,1)}`, `Θ₂` con `H̄ = {(0,0),(1,1),(2,2)}` y `β|_{H̄} = (ψ,ψ)`, signo positivo de `Θ₂`); no cubre las pruebas de Lean, ni la relación (4.3) del paper (que el modelo no impone), ni que el paper y la formalización lean igual (4.2) (eso es M3 y M7). |
| `mem_charSpan_iff` | `SNFCert/BC/SideCondition.lean:436` | `charSpan` = múltiplos de `δ` | ☑ aprobado por el estudiante, 2 dic 2026 («Sí, apruebo las 13 entradas de M9 y las 4 filas»); Alcance: solo qué afirma cada lema (diccionario de signos `a − b` ↔ `b₁·b₂⁻¹`; `H̄ = ker(b₁b₂⁻¹)` y restricciones; `s₁`, `s₂`, `s₃` de `relB2`; las dos direcciones modelo ↔ abstracto y el orden `δ ↔ δ⁻¹`), con el ejemplo ejecutado de `C₃×C₃`, `β = ((1,0),(0,1))` (`δ = (1,2)`, `s₁ = {(1,2),(0,1)}`, `s₂ = {(1,0),(2,1)}`, `Θ₂` con `H̄ = {(0,0),(1,1),(2,2)}` y `β|_{H̄} = (ψ,ψ)`, signo positivo de `Θ₂`); no cubre las pruebas de Lean, ni la relación (4.3) del paper (que el modelo no impone), ni que el paper y la formalización lean igual (4.2) (eso es M3 y M7). |
| `colEquiv_b2_pos`, `colEquiv_b2_neg` | `SNFCert/Roadmap/RelBridgeAssembly.lean:55,70` | el generador abstracto completo es la fila del modelo | ☑ aprobado por el estudiante, 2 dic 2026 («Sí, apruebo las 13 entradas de M9 y las 4 filas»); Alcance: solo qué afirma cada lema (diccionario de signos `a − b` ↔ `b₁·b₂⁻¹`; `H̄ = ker(b₁b₂⁻¹)` y restricciones; `s₁`, `s₂`, `s₃` de `relB2`; las dos direcciones modelo ↔ abstracto y el orden `δ ↔ δ⁻¹`), con el ejemplo ejecutado de `C₃×C₃`, `β = ((1,0),(0,1))` (`δ = (1,2)`, `s₁ = {(1,2),(0,1)}`, `s₂ = {(1,0),(2,1)}`, `Θ₂` con `H̄ = {(0,0),(1,1),(2,2)}` y `β|_{H̄} = (ψ,ψ)`, signo positivo de `Θ₂`); no cubre las pruebas de Lean, ni la relación (4.3) del paper (que el modelo no impone), ni que el paper y la formalización lean igual (4.2) (eso es M3 y M7). |
| `theorem52` | `SNFCert/Roadmap/Thm52Conj.lean:227` | el enunciado de R7 del Teorema 5.2 (`BC ≃ BC′`); lo usa `bridge_general_prime` | ☑ aprobado por el estudiante, 2 dic 2026 («Sí, apruebo R130, R131, R147, R148 y las cinco filas»); Alcance: solo qué afirma cada definición, teorema o herramienta (`Ψ` y `Φ` de §5.4, `theorem52` como el isomorfismo inducido por `Ψ` con inverso inducido por `Φ`, transferencia de isomorfismos del modelo al grupo abstracto, y las herramientas de orden, caracteres y tabla del grupo; axiomas de `theorem52`, `theorem52_mk`, `theorem52_symm_mk`, `abstract_of_model` y `BCModel_enum_independent` comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, que la `μ` de `Subgroup G` usada en `Phi` coincida con la del paper (la coincidencia sobre `[K,H]` no está formalizada en el proyecto), ni que `lexLt` sea un orden total (se supone). |
| `abstract_of_model`, `BCModel_enum_independent` | `SNFCert/Roadmap/BridgeGeneral.lean:66,83` | cómo se transfiere un isomorfismo del modelo al abstracto | ☑ aprobado por el estudiante, 2 dic 2026 («Sí, apruebo R130, R131, R147, R148 y las cinco filas»); Alcance: solo qué afirma cada definición, teorema o herramienta (`Ψ` y `Φ` de §5.4, `theorem52` como el isomorfismo inducido por `Ψ` con inverso inducido por `Φ`, transferencia de isomorfismos del modelo al grupo abstracto, y las herramientas de orden, caracteres y tabla del grupo; axiomas de `theorem52`, `theorem52_mk`, `theorem52_symm_mk`, `abstract_of_model` y `BCModel_enum_independent` comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, que la `μ` de `Subgroup G` usada en `Phi` coincida con la del paper (la coincidencia sobre `[K,H]` no está formalizada en el proyecto), ni que `lexLt` sea un orden total (se supone). |
| `lexLt`, `sortBy`, `uniq`, `charSpan`, `cadd`, `cneg`, `csub`, `czero` | `SNFCert/BC/Group.lean:30,33,48`; `SNFCert/BC/Char.lean:26,29,32,35,39` | herramientas de las definiciones `REVIEW`; que `lexLt` sea orden total se *supone* (TRUST §4 ítem 4) | ☑ aprobado por el estudiante, 2 dic 2026 («Sí, apruebo R130, R131, R147, R148 y las cinco filas»); Alcance: solo qué afirma cada definición, teorema o herramienta (`Ψ` y `Φ` de §5.4, `theorem52` como el isomorfismo inducido por `Ψ` con inverso inducido por `Φ`, transferencia de isomorfismos del modelo al grupo abstracto, y las herramientas de orden, caracteres y tabla del grupo; axiomas de `theorem52`, `theorem52_mk`, `theorem52_symm_mk`, `abstract_of_model` y `BCModel_enum_independent` comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, que la `μ` de `Subgroup G` usada en `Phi` coincida con la del paper (la coincidencia sobre `[K,H]` no está formalizada en el proyecto), ni que `lexLt` sea un orden total (se supone). |
| `GTab.mul`, `one`, `inv`, `conj`, `conjSub`, `closure` | `SNFCert/BC/Group.lean:81,87,90,93,177,112` | `conj g x = g x g⁻¹` y `inv`; `one` busca el neutro (por defecto 0) | ☑ aprobado por el estudiante, 2 dic 2026 («Sí, apruebo R130, R131, R147, R148 y las cinco filas»); Alcance: solo qué afirma cada definición, teorema o herramienta (`Ψ` y `Φ` de §5.4, `theorem52` como el isomorfismo inducido por `Ψ` con inverso inducido por `Φ`, transferencia de isomorfismos del modelo al grupo abstracto, y las herramientas de orden, caracteres y tabla del grupo; axiomas de `theorem52`, `theorem52_mk`, `theorem52_symm_mk`, `abstract_of_model` y `BCModel_enum_independent` comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, que la `μ` de `Subgroup G` usada en `Phi` coincida con la del paper (la coincidencia sobre `[K,H]` no está formalizada en el proyecto), ni que `lexLt` sea un orden total (se supone). |

Ninguna de ellas lleva docstring `REVIEW`; este paquete **no** las numera `Rnnn` (no cuentan en los 134).


## 5. El resto de las entradas, agrupadas por archivo

Tiempos: **estimación mía** (≈ 3–4 min por definición/enunciado, 1 min si solo menciona `REVIEW`). Son lecturas de menor riesgo (infraestructura, S₃ concreto, parte modular), salvo que se indique.

| archivo | entradas | min (est.) |
|---|---|---:|
| `SNFCert/BC/Declarative.lean` | R004, R005, R006, R007, R008, R009, R010, R011, R012, R013, R014, R015 | 35 |
| `SNFCert/BC/SymbolFacts.lean` | R032, R033, R034 | 10 |
| `SNFCert/Cert/Lemmas.lean` | R036, R037 | 10 |
| `SNFCert/Cert/Target.lean` | R038, R039 | 5 |
| `SNFCert/Lib/BCAuto.lean` | R044 | 5 |
| `SNFCert/Lib/BCGeneric.lean` | R048 | 5 |
| `SNFCert/Lib/GroupTab.lean` | R053 | 5 |
| `SNFCert/Modular/Action.lean` | R057 | 5 |
| `SNFCert/Modular/Chain.lean` | R058 | 5 |
| `SNFCert/Modular/Data/IrrP3R2N2L3.lean` | R059 | 5 |
| `SNFCert/Modular/Norton.lean` | R060 | 5 |
| `SNFCert/Modular/NortonChain.lean` | R061 | 5 |
| `SNFCert/Modular/NortonMat.lean` | R062, R063, R064 | 10 |
| `SNFCert/Modular/Reduction.lean` | R065 | 5 |
| `SNFCert/Roadmap/BridgeS3.lean` | R069, R070, R071, R072, R073, R074, R075, R076, R077 | 30 |
| `SNFCert/Roadmap/CharBridge.lean` | R078, R082, R083, R085, R086, R087 | 20 |
| `SNFCert/Roadmap/Mobius.lean` | R089 | 5 |
| `SNFCert/Roadmap/Pontryagin.lean` | R090, R091 | 5 |
| `SNFCert/Roadmap/RelBridge.lean` | R092 | 5 |
| `SNFCert/Roadmap/RelBridgeAssembly.lean` | R094 | 5 |
| `SNFCert/Roadmap/RelBridgeB2.lean` | R101 | 5 |
| `SNFCert/Roadmap/RelBridgeB2b.lean` | R107, R108 | 10 |
| `SNFCert/Roadmap/RelBridgeC.lean` | R109, R110 | 10 |
| `SNFCert/Roadmap/RelBridgeV.lean` | R115, R116, R117 | 10 |
| `SNFCert/Roadmap/Thm52Sym.lean` | R130, R131 | 5 |

Total de la sección 5: ≈ 225 min ≈ 3.8 h (estimación).


### `SNFCert/BC/Declarative.lean`  (≈ 35 min, estimación)

**R004 · `conj`** (Declarative.lean) — [`SNFCert/BC/Declarative.lean:46`](../../../SNFCert/BC/Declarative.lean#L46) (declaración: línea 48) · tipo: definición  
- *En matemáticas:* `conj T g s` = `s^g = (gHg⁻¹, gYg⁻¹, β^g)`, con `b^g(h') = b(g⁻¹h'g)` para `h' ∈ gHg⁻¹`; el multiconjunto `β^g` se re-ordena.
- *Corresponde a:* Paper §4 relación (C); spec §1 (C).
- *Qué comprobar:* La **dirección** de la conjugación: `gHg⁻¹` (subgrupo) y `b(g⁻¹ h' g)` (carácter) deben ser coherentes (si `H ↦ gHg⁻¹`, el carácter transportado es `b∘c_{g⁻¹}`). Mala lectura: usar `b(g h' g⁻¹)` con `gHg⁻¹` daría un símbolo sobre otro subgrupo. Pero como (C) corre sobre *todo* `g`, un error global `g ↔ g⁻¹` cambiaría solo la parametrización.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de este lote»): `conj`: `s^g = (gHg⁻¹, gYg⁻¹, β^g)` con `b^g(h') = b(g⁻¹ h' g)`, reordenado (Declarative.lean / SymbolFacts.lean). Alcance: solo qué afirma cada definición (lectura declarativa de las relaciones del modelo, anclada en `relC`, `relV` y `relB2`, ya aprobadas; `lattice_decl` comprobado con axiomas estándar el 2 dic 2026); no cubre las pruebas de Lean (`decl_le_raw`, `raw_le_decl`), ni que la lectura de (4.2) coincida con el paper (M3 y M7). ☐ dudas: ninguna registrada


**R005 · `dropAt`** (Declarative.lean) — [`SNFCert/BC/Declarative.lean:51`](../../../SNFCert/BC/Declarative.lean#L51) (declaración: línea 52) · tipo: definición  
- *En matemáticas:* `dropAt s j` = `(H, Y, β ∖ {b_j})`: borrar la entrada de la posición `j`.
- *Corresponde a:* Paper (4.1): `(H,Y,(b₁,…,b_r)) = (H,Y,(b₂,…,b_r))` si `b₁=b₂`.
- *Qué comprobar:* Que se borra **una** copia (la posición `j`) y no todas las copias. Mala lectura: borrar todas las apariciones de `b_j` cambiaría `r` en más de 1.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de este lote»): `dropAt`: borra una entrada (la posición `j`) (Declarative.lean / SymbolFacts.lean). Alcance: solo qué afirma cada definición (lectura declarativa de las relaciones del modelo, anclada en `relC`, `relV` y `relB2`, ya aprobadas; `lattice_decl` comprobado con axiomas estándar el 2 dic 2026); no cubre las pruebas de Lean (`decl_le_raw`, `raw_le_decl`), ni que la lectura de (4.2) coincida con el paper (M3 y M7). ☐ dudas: ninguna registrada


**R006 · `diff`** (Declarative.lean) — [`SNFCert/BC/Declarative.lean:54`](../../../SNFCert/BC/Declarative.lean#L54) (declaración: línea 55) · tipo: definición  
- *En matemáticas:* `diff D s i j` = `b_i − b_j`: diferencia punto a punto de las listas de valores, mod `D`.
- *Corresponde a:* Paper (4.2): `β₁ = (b₁−b₂, …)`.
- *Qué comprobar:* El **signo/orden**: `csub D (β[i]) (β[j])` es `b_i − b_j` (primero menos segundo). Mala lectura: `b_j − b_i` (= `δ⁻¹`); no cambia ni `⟨δ⟩` ni `ker δ`, pero sí qué símbolo es `β₁`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de este lote»): `diff`: `b_i − b_j` = `csub β[i] β[j]` (Declarative.lean / SymbolFacts.lean). Alcance: solo qué afirma cada definición (lectura declarativa de las relaciones del modelo, anclada en `relC`, `relV` y `relB2`, ya aprobadas; `lattice_decl` comprobado con axiomas estándar el 2 dic 2026); no cubre las pruebas de Lean (`decl_le_raw`, `raw_le_decl`), ni que la lectura de (4.2) coincida con el paper (M3 y M7). ☐ dudas: ninguna registrada


**R007 · `setAt`** (Declarative.lean) — [`SNFCert/BC/Declarative.lean:57`](../../../SNFCert/BC/Declarative.lean#L57) (declaración: línea 59) · tipo: definición  
- *En matemáticas:* `setAt s i c` = `(H, Y, β[i := c])`: sustituir la entrada de la posición `i` por `c` y re-ordenar.
- *Corresponde a:* Paper (4.2), construcción de `β₁`, `β₂`.
- *Qué comprobar:* Que la sustitución se hace en la posición `i` (no `i` y `j` a la vez) y que se re-ordena (un multiconjunto). Ojo: es el `setAt` de `Declarative.lean`, distinto del `setAt` de `Model.lean` (que opera sobre `List α` y no ordena).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de este lote»): `setAt`: sustituye la posición `i` por `c` y reordena (Declarative.lean / SymbolFacts.lean). Alcance: solo qué afirma cada definición (lectura declarativa de las relaciones del modelo, anclada en `relC`, `relV` y `relB2`, ya aprobadas; `lattice_decl` comprobado con axiomas estándar el 2 dic 2026); no cubre las pruebas de Lean (`decl_le_raw`, `raw_le_decl`), ni que la lectura de (4.2) coincida con el paper (M3 y M7). ☐ dudas: ninguna registrada


**R008 · `restrict`** (Declarative.lean) — [`SNFCert/BC/Declarative.lean:61`](../../../SNFCert/BC/Declarative.lean#L61) (declaración: línea 63) · tipo: definición  
- *En matemáticas:* `restrict s K` = `(K, Y, β|_K)` para `K ≤ H`: cada carácter se restringe a los elementos de `K`; `Y` no cambia.
- *Corresponde a:* Paper (4.2), `β̄ := β|_{H̄}`; paper (3.2) `β|_H`.
- *Qué comprobar:* Que `Y` se conserva (no se sustituye por `Y ∩ K` ni por `K`). En el paper, `Θ₂ = (H̄, Y, β̄)` conserva `Y`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de este lote»): `restrict`: `(K, Y, β|_K)` con `Y` sin cambiar (Declarative.lean / SymbolFacts.lean). Alcance: solo qué afirma cada definición (lectura declarativa de las relaciones del modelo, anclada en `relC`, `relV` y `relB2`, ya aprobadas; `lattice_decl` comprobado con axiomas estándar el 2 dic 2026); no cubre las pruebas de Lean (`decl_le_raw`, `raw_le_decl`), ni que la lectura de (4.2) coincida con el paper (M3 y M7). ☐ dudas: ninguna registrada


**R009 · `kernelOf`** (Declarative.lean) — [`SNFCert/BC/Declarative.lean:68`](../../../SNFCert/BC/Declarative.lean#L68) (declaración: línea 69) · tipo: definición  
- *En matemáticas:* `kernelOf H δ = {x ∈ H | δ(x) = 0}`: el núcleo del carácter `δ` como sublista de `H`.
- *Corresponde a:* Paper (4.2), `H̄ := ker(⟨b₁−b₂⟩)`.
- *Qué comprobar:* Que el «núcleo del subgrupo `⟨b₁−b₂⟩`» del paper se lee como el núcleo del **carácter** `δ = b₁−b₂` (equivalente: lo que anulan todos los múltiplos de `δ`). Es la errata señalada en `docs/paper_notes/02_el_paper.md` §7 ítem 5.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de este lote»): `kernelOf`: `{x ∈ H | δ(x) = 0}`, el núcleo del carácter `δ` (Declarative.lean / SymbolFacts.lean). Alcance: solo qué afirma cada definición (lectura declarativa de las relaciones del modelo, anclada en `relC`, `relV` y `relB2`, ya aprobadas; `lattice_decl` comprobado con axiomas estándar el 2 dic 2026); no cubre las pruebas de Lean (`decl_le_raw`, `raw_le_decl`), ni que la lectura de (4.2) coincida con el paper (M3 y M7). ☐ dudas: ninguna registrada


**R010 · `declC`** (Declarative.lean) — [`SNFCert/BC/Declarative.lean:91`](../../../SNFCert/BC/Declarative.lean#L91) (declaración: línea 93) · tipo: definición  
- *En matemáticas:* `declC T n`: el conjunto de vectores `s − s^g` de `ℤ^{símbolos}` para cada símbolo `s` y **cada** `g ∈ G`.
- *Corresponde a:* Spec §1 (C); paper (C). Versión «declarativa» (conjuntos, sin bucles) de lo que calcula `relC` (R027).
- *Qué comprobar:* Que `g` recorre **todo** `G`, no solo generadores (decisión D2 del spec). Esta versión existe para comparar con el código ejecutable (`relationRows`); si lees R027 no hace falta releerla.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de este lote»): `declC`: `s − s^g` para cada símbolo y cada `g ∈ G` (Declarative.lean / SymbolFacts.lean). Alcance: solo qué afirma cada definición (lectura declarativa de las relaciones del modelo, anclada en `relC`, `relV` y `relB2`, ya aprobadas; `lattice_decl` comprobado con axiomas estándar el 2 dic 2026); no cubre las pruebas de Lean (`decl_le_raw`, `raw_le_decl`), ni que la lectura de (4.2) coincida con el paper (M3 y M7). ☐ dudas: ninguna registrada


**R011 · `declV`** (Declarative.lean) — [`SNFCert/BC/Declarative.lean:96`](../../../SNFCert/BC/Declarative.lean#L96) (declaración: línea 98) · tipo: definición  
- *En matemáticas:* `declV T n`: el vector `s` (el símbolo mismo) para cada símbolo cuyo `β` tiene dos **posiciones** `i<j` con `b_i + b_j = 0`.
- *Corresponde a:* Paper (V): «`b₁+b₂=0` para algunos caracteres `b₁,b₂` de `β`»; spec §1 (V).
- *Qué comprobar:* **Posiciones, no valores**: si `b` tiene orden 2 y aparece dos veces, `b_i+b_j = 0` con `i≠j` → el símbolo se anula; con una sola copia (`b+b=0` pero una posición) no. Es el punto E3/F3 de las auditorías y la pregunta 6 de `06_questions_for_authors_EN.md`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de este lote»): `declV`: `s` si hay posiciones `i<j` con `b_i + b_j = 0` (por posiciones) (Declarative.lean / SymbolFacts.lean). Alcance: solo qué afirma cada definición (lectura declarativa de las relaciones del modelo, anclada en `relC`, `relV` y `relB2`, ya aprobadas; `lattice_decl` comprobado con axiomas estándar el 2 dic 2026); no cubre las pruebas de Lean (`decl_le_raw`, `raw_le_decl`), ni que la lectura de (4.2) coincida con el paper (M3 y M7). ☐ dudas: ninguna registrada


**R012 · `declB2eq`** (Declarative.lean) — [`SNFCert/BC/Declarative.lean:102`](../../../SNFCert/BC/Declarative.lean#L102) (declaración: línea 104) · tipo: definición  
- *En matemáticas:* `declB2eq T n`: `s − (H,Y,β∖{b_j})` para cada par de posiciones `i<j` con `b_i = b_j`.
- *Corresponde a:* Paper (4.1); spec §1 (B2) primer caso.
- *Qué comprobar:* Que se aplica a *cualquier* par de posiciones iguales (el paper la escribe con las dos primeras; (O) permite reordenar).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de este lote»): `declB2eq`: `s − (H,Y,β∖{b_j})` para `i<j` con `b_i = b_j` (Declarative.lean / SymbolFacts.lean). Alcance: solo qué afirma cada definición (lectura declarativa de las relaciones del modelo, anclada en `relC`, `relV` y `relB2`, ya aprobadas; `lattice_decl` comprobado con axiomas estándar el 2 dic 2026); no cubre las pruebas de Lean (`decl_le_raw`, `raw_le_decl`), ni que la lectura de (4.2) coincida con el paper (M3 y M7). ☐ dudas: ninguna registrada


**R013 · `declB2a`** (Declarative.lean) — [`SNFCert/BC/Declarative.lean:108`](../../../SNFCert/BC/Declarative.lean#L108) (declaración: línea 111) · tipo: definición  
- *En matemáticas:* `declB2a T n`: `s − s₁ − s₂` para `i<j`, `b_i ≠ b_j`, si **algún** `b_k ∈ ⟨δ⟩`, con `δ = b_i − b_j`, `s₁ = (H,Y,β[i := b_i−b_j])`, `s₂ = (H,Y,β[j := b_j−b_i])`, `⟨δ⟩ = charSpan D H [δ]`.
- *Corresponde a:* Paper (4.2), primer caso («`b_i ∈ ⟨b₁−b₂⟩` para algún `i`»).
- *Qué comprobar:* (a) `δ` vs `δ⁻¹`; (b) qué posición recibe qué diferencia; (c) que «algún `b_k`» recorre **todas** las posiciones (incluidas `i` y `j`). Ver §3 de este paquete.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de este lote»): `declB2a`: `s − s₁ − s₂` si algún `b_k ∈ ⟨δ⟩` (todas las posiciones) (Declarative.lean / SymbolFacts.lean). Alcance: solo qué afirma cada definición (lectura declarativa de las relaciones del modelo, anclada en `relC`, `relV` y `relB2`, ya aprobadas; `lattice_decl` comprobado con axiomas estándar el 2 dic 2026); no cubre las pruebas de Lean (`decl_le_raw`, `raw_le_decl`), ni que la lectura de (4.2) coincida con el paper (M3 y M7). ☐ dudas: ninguna registrada


**R014 · `declB2b`** (Declarative.lean) — [`SNFCert/BC/Declarative.lean:117`](../../../SNFCert/BC/Declarative.lean#L117) (declaración: línea 119) · tipo: definición  
- *En matemáticas:* `declB2b T n`: `s − s₁ − s₂ − (H̄, Y, β|_{H̄})` si **ningún** `b_k ∈ ⟨δ⟩`, con `H̄ = ker δ`.
- *Corresponde a:* Paper (4.2), segundo caso (término `Θ₂`).
- *Qué comprobar:* El **signo** de `Θ₂` (`+Θ₂` en el miembro derecho ⇒ `−` en la fila `s − s₁ − s₂ − s₃`), que `Y` se conserva y la condición «ningún». Ver §3.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de este lote»): `declB2b`: `s − s₁ − s₂ − (H̄, Y, β|_{H̄})` si ningún `b_k ∈ ⟨δ⟩` (`Θ₂` de signo positivo) (Declarative.lean / SymbolFacts.lean). Alcance: solo qué afirma cada definición (lectura declarativa de las relaciones del modelo, anclada en `relC`, `relV` y `relB2`, ya aprobadas; `lattice_decl` comprobado con axiomas estándar el 2 dic 2026); no cubre las pruebas de Lean (`decl_le_raw`, `raw_le_decl`), ni que la lectura de (4.2) coincida con el paper (M3 y M7). ☐ dudas: ninguna registrada


**R015 · `declRels`** (Declarative.lean) — [`SNFCert/BC/Declarative.lean:126`](../../../SNFCert/BC/Declarative.lean#L126) (declaración: línea 127) · tipo: definición  
- *En matemáticas:* `declRels T n`: la unión de `declC`, `declV`, `declB2eq`, `declB2a`, `declB2b`.
- *Corresponde a:* Spec §1 «Relations».
- *Qué comprobar:* Que no falta ni sobra ninguna familia (la relación (O) está incorporada: los multiconjuntos son listas ordenadas).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de este lote»): `declRels`: la unión de las cinco familias (Declarative.lean / SymbolFacts.lean). Alcance: solo qué afirma cada definición (lectura declarativa de las relaciones del modelo, anclada en `relC`, `relV` y `relB2`, ya aprobadas; `lattice_decl` comprobado con axiomas estándar el 2 dic 2026); no cubre las pruebas de Lean (`decl_le_raw`, `raw_le_decl`), ni que la lectura de (4.2) coincida con el paper (M3 y M7). ☐ dudas: ninguna registrada



### `SNFCert/BC/SymbolFacts.lean`  (≈ 10 min, estimación)

**R032 · `declB2aP`** (SymbolFacts.lean) — [`SNFCert/BC/SymbolFacts.lean:449`](../../../SNFCert/BC/SymbolFacts.lean#L449) (declaración: línea 451) · tipo: definición  
- *En matemáticas:* `declB2aP`: como R012, pero con la condición escrita como en el paper/spec: «`β|_{H̄}` tiene una entrada cero» (`H̄ = ker δ`).
- *Corresponde a:* Paper (4.2) y Lema B (`01_prerequisitos.md`): `b ∈ ⟨δ⟩ ⇔ b|_{ker δ} = 0`.
- *Qué comprobar:* Que «alguna restricción nula» es la lectura que prefieras de la condición. La equivalencia con `b_k ∈ ⟨δ⟩` está probada (`SideCondition.lean:436`, `mem_charSpan_iff`).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de este lote»): `declB2aP`: como `declB2a` con la condición «`β|_{H̄}` tiene un cero» (Declarative.lean / SymbolFacts.lean). Alcance: solo qué afirma cada definición (lectura declarativa de las relaciones del modelo, anclada en `relC`, `relV` y `relB2`, ya aprobadas; `lattice_decl` comprobado con axiomas estándar el 2 dic 2026); no cubre las pruebas de Lean (`decl_le_raw`, `raw_le_decl`), ni que la lectura de (4.2) coincida con el paper (M3 y M7). ☐ dudas: ninguna registrada


**R033 · `declB2bP`** (SymbolFacts.lean) — [`SNFCert/BC/SymbolFacts.lean:458`](../../../SNFCert/BC/SymbolFacts.lean#L458) (declaración: línea 459) · tipo: definición  
- *En matemáticas:* `declB2bP`: `s − s₁ − s₂ − (H̄, Y, β|_{H̄})` si ninguna restricción `b_k|_{H̄}` es nula.
- *Corresponde a:* Paper (4.2), segundo caso.
- *Qué comprobar:* Mismo signo de `Θ₂` y misma conservación de `Y` que R013.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de este lote»): `declB2bP`: como `declB2b` con la condición «ninguna restricción es nula» (Declarative.lean / SymbolFacts.lean). Alcance: solo qué afirma cada definición (lectura declarativa de las relaciones del modelo, anclada en `relC`, `relV` y `relB2`, ya aprobadas; `lattice_decl` comprobado con axiomas estándar el 2 dic 2026); no cubre las pruebas de Lean (`decl_le_raw`, `raw_le_decl`), ni que la lectura de (4.2) coincida con el paper (M3 y M7). ☐ dudas: ninguna registrada


**R034 · `declRelsP`** (SymbolFacts.lean) — [`SNFCert/BC/SymbolFacts.lean:467`](../../../SNFCert/BC/SymbolFacts.lean#L467) (declaración: línea 468) · tipo: definición  
- *En matemáticas:* `declRelsP`: unión de las relaciones declarativas usando la redacción «restricción nula» de la condición lateral (B2).
- *Corresponde a:* Spec §1.
- *Qué comprobar:* Que equivale a `declRels` (probado en `SymbolFacts.lean`); léelo solo si prefieres esa redacción.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 15 entradas de este lote»): `declRelsP`: unión de las relaciones declarativas con la redacción «restricción nula» (Declarative.lean / SymbolFacts.lean). Alcance: solo qué afirma cada definición (lectura declarativa de las relaciones del modelo, anclada en `relC`, `relV` y `relB2`, ya aprobadas; `lattice_decl` comprobado con axiomas estándar el 2 dic 2026); no cubre las pruebas de Lean (`decl_le_raw`, `raw_le_decl`), ni que la lectura de (4.2) coincida con el paper (M3 y M7). ☐ dudas: ninguna registrada



### `SNFCert/Cert/Lemmas.lean`  (≈ 10 min, estimación)

**R036 · `sparse_group`** (Lemmas.lean) — [`SNFCert/Cert/Lemmas.lean:26`](../../../SNFCert/Cert/Lemmas.lean#L26) (declaración: línea 32) · tipo: enunciado (teorema)  
- *En matemáticas:* Lema `sparse_group`: si el certificado disperso pasa sus cinco comprobaciones (formas, `U·A = T`, `T·V = diag d`, `U·Uinv = 1`, `V·Vinv = 1`), entonces `ℤⁿ/rowspan(A) ≃+ ℤ^f × Π ℤ/T_i`.
- *Corresponde a:* `Certificate.sound` en versión dispersa (`Sparse/Soundness.lean:375`); P1.
- *Qué comprobar:* Que `rowspan` (filas = relaciones) y que `f`, `T` salen de `freeRank`/`torsionInvariants` de la diagonal rellenada con ceros. Los *cinco* hypotheses son todos necesarios; si falta alguno el kernel rechaza.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 7 entradas de este lote»): `sparse_group`: si el certificado disperso pasa sus cinco comprobaciones, `ℤⁿ/rowspan(A) ≃+ ℤ^f × Π ℤ/Tᵢ`. Alcance: solo qué afirma cada lema, definición o comando (anclados en `Certificate.sound`, `toMat`/`WF`, `IsGroupTab` y la decisión del 28 nov sobre `strict`; axiomas de `sparse_group`, `dense_group` y `strictify` comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, el código del elaborador de los comandos (parseo, caché, procesos externos), ni que la tabla del archivo de `#bc_auto` sea el grupo que se quiere. ☐ dudas: ninguna registrada


**R037 · `dense_group`** (Lemmas.lean) — [`SNFCert/Cert/Lemmas.lean:46`](../../../SNFCert/Cert/Lemmas.lean#L46) (declaración: línea 49) · tipo: enunciado (teorema)  
- *En matemáticas:* Lema `dense_group`: lo mismo para `A` como `List (List ℤ)` (con `toMat`): `U·A·V = D`, `U·Uinv = 1`, `V·Vinv = 1`, `D` diagonal ⇒ `Coker A ≃+ ℤ^f × Π ℤ/T_i`.
- *Corresponde a:* `Certificate.sound` (`Checker.lean:91`); P1.
- *Qué comprobar:* Que `toMat` rellena/trunca (entrada `0` si falta): el *parser* rechaza filas irregulares, pero el enunciado en sí no. Revisa `toMat` (`Checker.lean:22`).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 7 entradas de este lote»): `dense_group`: lo mismo con `A` como lista de listas vía `toMat`. Alcance: solo qué afirma cada lema, definición o comando (anclados en `Certificate.sound`, `toMat`/`WF`, `IsGroupTab` y la decisión del 28 nov sobre `strict`; axiomas de `sparse_group`, `dense_group` y `strictify` comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, el código del elaborador de los comandos (parseo, caché, procesos externos), ni que la tabla del archivo de `#bc_auto` sea el grupo que se quiere. ☐ dudas: ninguna registrada



### `SNFCert/Cert/Target.lean`  (≈ 5 min, estimación)

**R038 · `SmithDiag`** (Target.lean) — [`SNFCert/Cert/Target.lean:34`](../../../SNFCert/Cert/Target.lean#L34) (declaración: línea 37) · tipo: definición  
- *En matemáticas:* `SmithDiag d`: `d₀ ∣ d₁ ∣ ⋯ ∣ d_{n−1}` (cadena de divisibilidad; los ceros van al final porque `0 ∣ x ⇔ x = 0`) y cada `d_j ≥ 0`.
- *Corresponde a:* Definición estándar de forma normal de Smith.
- *Qué comprobar:* Que `IsChain` usa `∣` entre términos *consecutivos* y que `0 ≤ d_j` (sin signos negativos).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 7 entradas de este lote»): `SmithDiag`: `d₀ ∣ d₁ ∣ ⋯` entre términos consecutivos y cada `d_j ≥ 0`. Alcance: solo qué afirma cada lema, definición o comando (anclados en `Certificate.sound`, `toMat`/`WF`, `IsGroupTab` y la decisión del 28 nov sobre `strict`; axiomas de `sparse_group`, `dense_group` y `strictify` comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, el código del elaborador de los comandos (parseo, caché, procesos externos), ni que la tabla del archivo de `#bc_auto` sea el grupo que se quiere. ☐ dudas: ninguna registrada


**R039 · `strictify`** (Target.lean) — [`SNFCert/Cert/Target.lean:61`](../../../SNFCert/Cert/Target.lean#L61) (declaración: línea 65) · tipo: enunciado (teorema)  
- *En matemáticas:* `strictify`: si `d` es diagonal de Smith y `T = torsionInvariants d`, se añade `T₀ ∣ T₁ ∣ …` a la conclusión `P`.
- *Corresponde a:* Unicidad de factores invariantes (no probada en Lean aquí).
- *Qué comprobar:* Que la conclusión añadida es solo `List.IsChain (· ∣ ·) T`; **no** se prueba unicidad de la forma de Smith (TRUST §3d fila `strict`).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 7 entradas de este lote»): `strictify`: añade `T₀ ∣ T₁ ∣ …` a la conclusión; no prueba unicidad de la forma de Smith. Alcance: solo qué afirma cada lema, definición o comando (anclados en `Certificate.sound`, `toMat`/`WF`, `IsGroupTab` y la decisión del 28 nov sobre `strict`; axiomas de `sparse_group`, `dense_group` y `strictify` comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, el código del elaborador de los comandos (parseo, caché, procesos externos), ni que la tabla del archivo de `#bc_auto` sea el grupo que se quiere. ☐ dudas: ninguna registrada



### `SNFCert/Lib/BCAuto.lean`  (≈ 5 min, estimación)

**R044 · `bcAutoCmd`** (BCAuto.lean) — [`SNFCert/Lib/BCAuto.lean:241`](../../../SNFCert/Lib/BCAuto.lean#L241) (declaración: línea 244) · tipo: comando  
- *En matemáticas:* `#bc_auto group "g.txt" n k [via …] [check] as T`: el mismo enunciado que `#bc_cert` para el grupo de `g.txt`, con el certificado obtenido de un productor externo (o de la caché) y **re-verificado** por el kernel.
- *Corresponde a:* Tarea F4; TRUST §3b.
- *Qué comprobar:* Que el teorema no menciona al productor; `check` no arranca procesos. Lo no cubierto: que la tabla del archivo sea el grupo que *tú* piensas (el enunciado imprime la tabla).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 7 entradas de este lote»): `bcAutoCmd`: el mismo enunciado que `#bc_cert`, con certificado de un productor externo o de la caché, re-verificado por el kernel. Alcance: solo qué afirma cada lema, definición o comando (anclados en `Certificate.sound`, `toMat`/`WF`, `IsGroupTab` y la decisión del 28 nov sobre `strict`; axiomas de `sparse_group`, `dense_group` y `strictify` comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, el código del elaborador de los comandos (parseo, caché, procesos externos), ni que la tabla del archivo de `#bc_auto` sea el grupo que se quiere. ☐ dudas: ninguna registrada



### `SNFCert/Lib/BCGeneric.lean`  (≈ 5 min, estimación)

**R048 · `(comentario de módulo)`** (BCGeneric.lean) — [`SNFCert/Lib/BCGeneric.lean:21`](../../../SNFCert/Lib/BCGeneric.lean#L21) (declaración: línea 25) · tipo: solo menciona REVIEW  
- *En matemáticas:* Comentario de módulo de `BCGeneric.lean`: describe `bc_of_check`, `bc_of_sparse_check`, `bc_of_data`, `bc_of_table_data` y dice que la conclusión habla de «`BCModel n E`, la definición `REVIEW:` de `BC/Model.lean`».
- *Corresponde a:* Tarea L4. **Solo menciona** `REVIEW`; el enunciado sujeto a revisión está en R049.
- *Qué comprobar:* Nada propio: confirma que la conclusión se refiere a la definición R031 (`BCModel`).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 7 entradas de este lote»): comentario de módulo de `BCGeneric.lean`: solo menciona `REVIEW`; la conclusión habla de `BCModel` (R031). Alcance: solo qué afirma cada lema, definición o comando (anclados en `Certificate.sound`, `toMat`/`WF`, `IsGroupTab` y la decisión del 28 nov sobre `strict`; axiomas de `sparse_group`, `dense_group` y `strictify` comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, el código del elaborador de los comandos (parseo, caché, procesos externos), ni que la tabla del archivo de `#bc_auto` sea el grupo que se quiere. ☐ dudas: ninguna registrada



### `SNFCert/Lib/GroupTab.lean`  (≈ 5 min, estimación)

**R053 · `instance Decidable T.IsGroupTab`** (GroupTab.lean) — [`SNFCert/Lib/GroupTab.lean:240`](../../../SNFCert/Lib/GroupTab.lean#L240) (declaración: línea 241) · tipo: definición  
- *En matemáticas:* `Decidable T.IsGroupTab`: se decide evaluando un `Bool` `check` con `decide +kernel` (coste `O(size³)`).
- *Corresponde a:* Ingeniería.
- *Qué comprobar:* Que el `Bool` equivale a la proposición (`check_iff`). Es *decisión*, no cambia el enunciado.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 7 entradas de este lote»): `Decidable T.IsGroupTab`: se decide evaluando un `Bool` con `decide +kernel`; `check_iff` lo iguala a la proposición. Alcance: solo qué afirma cada lema, definición o comando (anclados en `Certificate.sound`, `toMat`/`WF`, `IsGroupTab` y la decisión del 28 nov sobre `strict`; axiomas de `sparse_group`, `dense_group` y `strictify` comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, el código del elaborador de los comandos (parseo, caché, procesos externos), ni que la tabla del archivo de `#bc_auto` sea el grupo que se quiere. ☐ dudas: ninguna registrada



### `SNFCert/Modular/Action.lean`  (≈ 5 min, estimación)

**R057 · `actionEquiv`** (Action.lean) — [`SNFCert/Modular/Action.lean:68`](../../../SNFCert/Modular/Action.lean#L68) (declaración: línea 77) · tipo: enunciado (teorema)  
- *En matemáticas:* `actionEquiv` (certificado A, modular): si `R·P = X·R`, `R·Q = Y·R`, `P·Q = 1 = Q·P`, entonces `P` induce un automorfismo de `Coker R`, `[v] ↦ [v ᵥ* P]`.
- *Corresponde a:* Pista modular (R6), **no es de la definición de `BC_n(G)`**. «Nada dice que `R` sea la matriz de `B_n(𝔽_p^r)`» (dice la propia docstring).
- *Qué comprobar:* Convención fila/columna (`v ᵥ* P`, filas = relaciones). Solo importa si defiendes la parte modular.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 9 entradas modulares»): `actionEquiv`: si `R·P = X·R`, `R·Q = Y·R`, `P·Q = 1 = Q·P`, `P` induce un automorfismo de `Coker R` (Modular). Alcance: solo qué dice cada definición o teorema de la parte modular (certificados de irreducibilidad con un criterio de Norton, `actionEquiv`, reducción `M ⊗ 𝔽_ℓ`); es una dirección de investigación aparte, NO es sobre `BC_n(G)`; no cubre las pruebas de Lean, que las matrices de los datos modulares sean las de `GL_r(𝔽_p)` actuando sobre `B_n` (validación numérica), ni que `R` sea la matriz de `B_n(𝔽_p^r)`. ☐ dudas: ninguna registrada



### `SNFCert/Modular/Chain.lean`  (≈ 5 min, estimación)

**R058 · `chainSub`** (Chain.lean) — [`SNFCert/Modular/Chain.lean:38`](../../../SNFCert/Modular/Chain.lean#L38) (declaración: línea 42) · tipo: definición  
- *En matemáticas:* `chainSub T blk j`: el subespacio generado por las columnas de `T` cuyo bloque es `< j`.
- *Corresponde a:* Pista modular (certificado B).
- *Qué comprobar:* Convención por columnas; `ρ T = T S` con `S` triangular superior por bloques.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 9 entradas modulares»): `chainSub`: el subespacio generado por las columnas de `T` cuyo bloque es `< j` (Modular). Alcance: solo qué dice cada definición o teorema de la parte modular (certificados de irreducibilidad con un criterio de Norton, `actionEquiv`, reducción `M ⊗ 𝔽_ℓ`); es una dirección de investigación aparte, NO es sobre `BC_n(G)`; no cubre las pruebas de Lean, que las matrices de los datos modulares sean las de `GL_r(𝔽_p)` actuando sobre `B_n` (validación numérica), ni que `R` sea la matriz de `B_n(𝔽_p^r)`. ☐ dudas: ninguna registrada



### `SNFCert/Modular/Data/IrrP3R2N2L3.lean`  (≈ 5 min, estimación)

**R059 · `sym2`** (IrrP3R2N2L3.lean) — [`SNFCert/Modular/Data/IrrP3R2N2L3.lean:196`](../../../SNFCert/Modular/Data/IrrP3R2N2L3.lean#L196) (declaración: línea 197) · tipo: definición  
- *En matemáticas:* `sym2 g`: matriz de `g ∈ GL₂(𝔽₃)` actuando sobre `Sym²` con base `e₁², e₁e₂, e₂²`.
- *Corresponde a:* Dato modular (instancia `IrrP3R2N2L3`).
- *Qué comprobar:* Que las columnas son las coordenadas de `g e₁²`, `g e₁e₂`, `g e₂²`. Solo para la parte modular.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 9 entradas modulares»): `sym2`: la matriz de `g ∈ GL₂(𝔽₃)` sobre `Sym²` con base `e₁², e₁e₂, e₂²` (Modular). Alcance: solo qué dice cada definición o teorema de la parte modular (certificados de irreducibilidad con un criterio de Norton, `actionEquiv`, reducción `M ⊗ 𝔽_ℓ`); es una dirección de investigación aparte, NO es sobre `BC_n(G)`; no cubre las pruebas de Lean, que las matrices de los datos modulares sean las de `GL_r(𝔽_p)` actuando sobre `B_n` (validación numérica), ni que `R` sea la matriz de `B_n(𝔽_p^r)`. ☐ dudas: ninguna registrada



### `SNFCert/Modular/Norton.lean`  (≈ 5 min, estimación)

**R060 · `norton`** (Norton.lean) — [`SNFCert/Modular/Norton.lean:44`](../../../SNFCert/Modular/Norton.lean#L44) (declaración: línea 50) · tipo: enunciado (teorema)  
- *En matemáticas:* `norton`: criterio de irreducibilidad de Norton sobre un cuerpo `K`: con `a` que preserva todo subespacio estable, `ker a = K v`, `ker aᵀ = K w`, y `v`, `w` generan (el único estable que contiene `v` es `V`; el único `ρᵀ`-estable de `V*` que contiene `w` es `V*`), entonces `V` es irreducible.
- *Corresponde a:* Teoría de representaciones modular (R6); no es del paper de BC.
- *Qué comprobar:* Que las hipótesis (`hspin`, `hspin'`) son exactamente las del criterio de Norton. Solo si defiendes la parte modular.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 9 entradas modulares»): `norton`: criterio de irreducibilidad de Norton sobre un cuerpo `K` (Modular). Alcance: solo qué dice cada definición o teorema de la parte modular (certificados de irreducibilidad con un criterio de Norton, `actionEquiv`, reducción `M ⊗ 𝔽_ℓ`); es una dirección de investigación aparte, NO es sobre `BC_n(G)`; no cubre las pruebas de Lean, que las matrices de los datos modulares sean las de `GL_r(𝔽_p)` actuando sobre `B_n` (validación numérica), ni que `R` sea la matriz de `B_n(𝔽_p^r)`. ☐ dudas: ninguna registrada



### `SNFCert/Modular/NortonChain.lean`  (≈ 5 min, estimación)

**R061 · `chain_step_maximal`** (NortonChain.lean) — [`SNFCert/Modular/NortonChain.lean:74`](../../../SNFCert/Modular/NortonChain.lean#L74) (declaración: línea 78) · tipo: enunciado (teorema)  
- *En matemáticas:* `chain_step_maximal`: el paso `U_j ⊂ U_{j+1}` de una cadena es maximal si el `j`-ésimo bloque diagonal es irreducible.
- *Corresponde a:* R8.
- *Qué comprobar:* Que `hD` identifica los bloques con los de `ps` y que `hirr` es irreducibilidad bajo `Ds`. Solo modular.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 9 entradas modulares»): `chain_step_maximal`: el paso `U_j ⊂ U_{j+1}` es maximal si el bloque diagonal `j` es irreducible (Modular). Alcance: solo qué dice cada definición o teorema de la parte modular (certificados de irreducibilidad con un criterio de Norton, `actionEquiv`, reducción `M ⊗ 𝔽_ℓ`); es una dirección de investigación aparte, NO es sobre `BC_n(G)`; no cubre las pruebas de Lean, que las matrices de los datos modulares sean las de `GL_r(𝔽_p)` actuando sobre `B_n` (validación numérica), ni que `R` sea la matriz de `B_n(𝔽_p^r)`. ☐ dudas: ninguna registrada



### `SNFCert/Modular/NortonMat.lean`  (≈ 10 min, estimación)

**R062 · `norton_mat`** (NortonMat.lean) — [`SNFCert/Modular/NortonMat.lean:182`](../../../SNFCert/Modular/NortonMat.lean#L182) (declaración: línea 191) · tipo: enunciado (teorema)  
- *En matemáticas:* `norton_mat`: criterio de Norton en matrices `d×d` explícitas sobre `K`, con un programa de línea recta que da `a`.
- *Corresponde a:* R8.
- *Qué comprobar:* Que cada hipótesis es una identidad decidible sobre `ZMod ℓ` y que `v j = 1`, `a v = 0`, `w a = 0` etc. son como dice la docstring. Solo modular.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 9 entradas modulares»): `norton_mat`: el criterio de Norton en matrices `d×d` explícitas con un programa de línea recta (Modular). Alcance: solo qué dice cada definición o teorema de la parte modular (certificados de irreducibilidad con un criterio de Norton, `actionEquiv`, reducción `M ⊗ 𝔽_ℓ`); es una dirección de investigación aparte, NO es sobre `BC_n(G)`; no cubre las pruebas de Lean, que las matrices de los datos modulares sean las de `GL_r(𝔽_p)` actuando sobre `B_n` (validación numérica), ni que `R` sea la matriz de `B_n(𝔽_p^r)`. ☐ dudas: ninguna registrada


**R063 · `subBlock`** (NortonMat.lean) — [`SNFCert/Modular/NortonMat.lean:276`](../../../SNFCert/Modular/NortonMat.lean#L276) (declaración: línea 279) · tipo: definición  
- *En matemáticas:* `subBlock off s M`: bloque diagonal de `M` con filas/columnas `off … off+s−1` (cero fuera de rango).
- *Corresponde a:* R8.
- *Qué comprobar:* Fuera de rango devuelve 0 en silencio. Solo modular.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 9 entradas modulares»): `subBlock`: el bloque diagonal de `M` con filas y columnas `off … off+s−1` (0 fuera de rango) (Modular). Alcance: solo qué dice cada definición o teorema de la parte modular (certificados de irreducibilidad con un criterio de Norton, `actionEquiv`, reducción `M ⊗ 𝔽_ℓ`); es una dirección de investigación aparte, NO es sobre `BC_n(G)`; no cubre las pruebas de Lean, que las matrices de los datos modulares sean las de `GL_r(𝔽_p)` actuando sobre `B_n` (validación numérica), ni que `R` sea la matriz de `B_n(𝔽_p^r)`. ☐ dudas: ninguna registrada


**R064 · `irreducible_transport`** (NortonMat.lean) — [`SNFCert/Modular/NortonMat.lean:283`](../../../SNFCert/Modular/NortonMat.lean#L283) (declaración: línea 286) · tipo: enunciado (teorema)  
- *En matemáticas:* `irreducible_transport`: la irreducibilidad se transporta por una equivalencia lineal que entrelaza los generadores.
- *Corresponde a:* R8.
- *Qué comprobar:* Que `hX` dice que cada matriz de `Xs` es el transporte de un mapa de `ψs`. Solo modular.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 9 entradas modulares»): `irreducible_transport`: la irreducibilidad se transporta por una equivalencia que entrelaza los generadores (Modular). Alcance: solo qué dice cada definición o teorema de la parte modular (certificados de irreducibilidad con un criterio de Norton, `actionEquiv`, reducción `M ⊗ 𝔽_ℓ`); es una dirección de investigación aparte, NO es sobre `BC_n(G)`; no cubre las pruebas de Lean, que las matrices de los datos modulares sean las de `GL_r(𝔽_p)` actuando sobre `B_n` (validación numérica), ni que `R` sea la matriz de `B_n(𝔽_p^r)`. ☐ dudas: ninguna registrada



### `SNFCert/Modular/Reduction.lean`  (≈ 5 min, estimación)

**R065 · `reductionEquiv`** (Reduction.lean) — [`SNFCert/Modular/Reduction.lean:49`](../../../SNFCert/Modular/Reduction.lean#L49) (declaración: línea 53) · tipo: definición  
- *En matemáticas:* `reductionEquiv`: si `Rk·Q = 0`, `S·Q = 1`, `1 − Q·S = Z·Rk`, entonces `Kⁿ ⧸ rowSpanK Rk ≃ K^d` (`M ⊗ 𝔽_ℓ` explícito).
- *Corresponde a:* R6 certificado de reducción.
- *Qué comprobar:* Que las tres hipótesis dan: `Q` mata relaciones, es sobreyectiva y su núcleo es exactamente el espacio de relaciones. Solo modular.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 9 entradas modulares»): `reductionEquiv`: `Kⁿ ⧸ rowSpanK Rk ≃ K^d` bajo `Rk·Q = 0`, `S·Q = 1`, `1 − Q·S = Z·Rk` (`M ⊗ 𝔽_ℓ` explícito) (Modular). Alcance: solo qué dice cada definición o teorema de la parte modular (certificados de irreducibilidad con un criterio de Norton, `actionEquiv`, reducción `M ⊗ 𝔽_ℓ`); es una dirección de investigación aparte, NO es sobre `BC_n(G)`; no cubre las pruebas de Lean, que las matrices de los datos modulares sean las de `GL_r(𝔽_p)` actuando sobre `B_n` (validación numérica), ni que `R` sea la matriz de `B_n(𝔽_p^r)`. ☐ dudas: ninguna registrada



### `SNFCert/Roadmap/BridgeS3.lean`  (≈ 30 min, estimación)

**R069 · `Hidx`** (BridgeS3.lean) — [`SNFCert/Roadmap/BridgeS3.lean:33`](../../../SNFCert/Roadmap/BridgeS3.lean#L33) (declaración: línea 35) · tipo: definición  
- *En matemáticas:* `Hidx`: los cuatro subgrupos abelianos `≠ 1` de `S₃` como listas de índices del modelo: `⟨(2 3)⟩=[0,1]`, `⟨(1 2)⟩=[0,2]`, `A₃=[0,3,4]`, `⟨(1 3)⟩=[0,5]`.
- *Corresponde a:* Puente concreto S₃ (B2); archivo oráculo `certs/oracle/direct_symbols_S3_n2.txt`.
- *Qué comprobar:* Que los índices corresponden a esas permutaciones en `s3els` (`BC/Groups.lean`). Solo S₃; el puente general (R066–R067) lo hace innecesario, pero sigue en el árbol.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 18 entradas de este lote»): `Hidx`: los cuatro subgrupos abelianos no triviales de S₃ como listas de índices (`[0,1]`, `[0,2]`, `[0,3,4]`, `[0,5]`). Alcance: solo qué afirma cada definición o teorema del puente específico de S₃ (11 columnas, 4 subgrupos abelianos no triviales, 5 caracteres, `Y = H`; superado en general por el puente general, M10); no cubre las pruebas de Lean. Axiomas de `BC2_S3_abstract` comprobados el 2 dic 2026. ☐ dudas: ninguna registrada


**R070 · `chrTab`** (BridgeS3.lean) — [`SNFCert/Roadmap/BridgeS3.lean:113`](../../../SNFCert/Roadmap/BridgeS3.lean#L113) (declaración: línea 116) · tipo: definición  
- *En matemáticas:* `chrTab`: los cinco caracteres del modelo que aparecen en `BC₂(S₃)` como listas de valores mod 6 sobre los elementos de `H`.
- *Corresponde a:* B2 (S₃).
- *Qué comprobar:* Que cada lista es un homomorfismo `H → ℤ/6` y que el orden `⟨(2 3)⟩, ⟨(1 2)⟩, A₃ (dos), ⟨(1 3)⟩` es el de la docstring. Solo S₃.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 18 entradas de este lote»): `chrTab`: los cinco caracteres del modelo que aparecen en `BC₂(S₃)`, como listas de valores mod 6. Alcance: solo qué afirma cada definición o teorema del puente específico de S₃ (11 columnas, 4 subgrupos abelianos no triviales, 5 caracteres, `Y = H`; superado en general por el puente general, M10); no cubre las pruebas de Lean. Axiomas de `BC2_S3_abstract` comprobados el 2 dic 2026. ☐ dudas: ninguna registrada


**R071 · `val`** (BridgeS3.lean) — [`SNFCert/Roadmap/BridgeS3.lean:120`](../../../SNFCert/Roadmap/BridgeS3.lean#L120) (declaración: línea 122) · tipo: definición  
- *En matemáticas:* `val c x`: exponente de `ζ` del carácter `c` en `x ∈ S₃` (el valor del modelo en `H`, y `0` fuera de `H`: R7 extiende por `1`).
- *Corresponde a:* B2 (S₃); `IsChr` (R127).
- *Qué comprobar:* Que «fuera de `H` el valor es 0 (= 1 en `Circle`)» es la convención de R7. Solo S₃.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 18 entradas de este lote»): `val`: exponente de `ζ` del carácter `c` en `x`; 0 fuera de `H` (convención de R7). Alcance: solo qué afirma cada definición o teorema del puente específico de S₃ (11 columnas, 4 subgrupos abelianos no triviales, 5 caracteres, `Y = H`; superado en general por el puente general, M10); no cubre las pruebas de Lean. Axiomas de `BC2_S3_abstract` comprobados el 2 dic 2026. ☐ dudas: ninguna registrada


**R072 · `mmL`** (BridgeS3.lean) — [`SNFCert/Roadmap/BridgeS3.lean:167`](../../../SNFCert/Roadmap/BridgeS3.lean#L167) (declaración: línea 169) · tipo: definición  
- *En matemáticas:* `mmL`: los multiconjuntos `β` de las 11 columnas de `BCModel 2 s3E`, como listas de los 5 caracteres de `chrTab`.
- *Corresponde a:* B2 (S₃).
- *Qué comprobar:* Que el orden de las 11 columnas es el de `s3E.tab.symbols 2`. Solo S₃.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 18 entradas de este lote»): `mmL`: los multiconjuntos `β` de las 11 columnas de `BCModel 2 s3E`. Alcance: solo qué afirma cada definición o teorema del puente específico de S₃ (11 columnas, 4 subgrupos abelianos no triviales, 5 caracteres, `Y = H`; superado en general por el puente general, M10); no cubre las pruebas de Lean. Axiomas de `BC2_S3_abstract` comprobados el 2 dic 2026. ☐ dudas: ninguna registrada


**R073 · `φ`** (BridgeS3.lean) — [`SNFCert/Roadmap/BridgeS3.lean:185`](../../../SNFCert/Roadmap/BridgeS3.lean#L185) (declaración: línea 187) · tipo: definición  
- *En matemáticas:* `φ j`: el símbolo abstracto `(H, Y, β)` de la columna `j`: `H = Hk (hh j)`, `Y = H`, `β` = los caracteres del modelo vistos como `Circle`-valuados.
- *Corresponde a:* B2 (S₃).
- *Qué comprobar:* Que `Y = H` (para S₃ la condición `H ≤ Y ≤ Z(H)` lo fuerza). Solo S₃.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 18 entradas de este lote»): `φ`: el símbolo abstracto `(H, H, β)` de la columna `j`. Alcance: solo qué afirma cada definición o teorema del puente específico de S₃ (11 columnas, 4 subgrupos abelianos no triviales, 5 caracteres, `Y = H`; superado en general por el puente general, M10); no cubre las pruebas de Lean. Axiomas de `BC2_S3_abstract` comprobados el 2 dic 2026. ☐ dudas: ninguna registrada


**R074 · `fe`** (BridgeS3.lean) — [`SNFCert/Roadmap/BridgeS3.lean:364`](../../../SNFCert/Roadmap/BridgeS3.lean#L364) (declaración: línea 365) · tipo: definición  
- *En matemáticas:* `fe : FreeSym S3 2 ≃ₗ ℤ¹¹`: `SC₂(S₃)` identificado con `ℤ¹¹` (columna `j` ↔ símbolo `φ j`).
- *Corresponde a:* B2 (S₃).
- *Qué comprobar:* Que la identificación es la de columnas. Superado en general por `colEquiv` (R093).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 18 entradas de este lote»): `fe`: `FreeSym S₃ 2 ≃ ℤ¹¹`, columna `j` ↔ símbolo `φ j`. Alcance: solo qué afirma cada definición o teorema del puente específico de S₃ (11 columnas, 4 subgrupos abelianos no triviales, 5 caracteres, `Y = H`; superado en general por el puente general, M10); no cubre las pruebas de Lean. Axiomas de `BC2_S3_abstract` comprobados el 2 dic 2026. ☐ dudas: ninguna registrada


**R075 · `map_relBC_eq`** (BridgeS3.lean) — [`SNFCert/Roadmap/BridgeS3.lean:678`](../../../SNFCert/Roadmap/BridgeS3.lean#L678) (declaración: línea 681) · tipo: puente modelo↔R7  
- *En matemáticas:* `map_relBC_eq`: bajo `fe`, el retículo de relaciones abstracto de `BC₂(S₃)` (`relBC true`: (C), (V), (4.1), (4.2) con `Θ₂`) es el espacio fila de la matriz del modelo `BCModel 2 s3E`.
- *Corresponde a:* B2 (S₃).
- *Qué comprobar:* Que `relBC true` incluye `Θ₂` (si fuera `false` sería `BC′`).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 18 entradas de este lote»): `map_relBC_eq`: bajo `fe`, `relBC true` de `BC₂(S₃)` es el espacio fila de la matriz del modelo. Alcance: solo qué afirma cada definición o teorema del puente específico de S₃ (11 columnas, 4 subgrupos abelianos no triviales, 5 caracteres, `Y = H`; superado en general por el puente general, M10); no cubre las pruebas de Lean. Axiomas de `BC2_S3_abstract` comprobados el 2 dic 2026. ☐ dudas: ninguna registrada


**R076 · `BC2_S3_abstract`** (BridgeS3.lean) — [`SNFCert/Roadmap/BridgeS3.lean:736`](../../../SNFCert/Roadmap/BridgeS3.lean#L736) (declaración: línea 737) · tipo: enunciado (teorema)  
- *En matemáticas:* `BC2_S3_abstract`: el `BC₂(S₃)` abstracto es `ℤ/2` (puente + forma de Smith calculada por el kernel).
- *Corresponde a:* Paper §6.3 / valor `BC₂(S₃)=ℤ/2`.
- *Qué comprobar:* Que el lado izquierdo es el abstracto de R7 (no el modelo). El valor `ℤ/2` coincide con el paper.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 18 entradas de este lote»): `BC2_S3_abstract`: `BC₂(S₃)` abstracto `≅ ℤ/2`. Alcance: solo qué afirma cada definición o teorema del puente específico de S₃ (11 columnas, 4 subgrupos abelianos no triviales, 5 caracteres, `Y = H`; superado en general por el puente general, M10); no cubre las pruebas de Lean. Axiomas de `BC2_S3_abstract` comprobados el 2 dic 2026. ☐ dudas: ninguna registrada


**R077 · `BCprime2_S3_abstract`** (BridgeS3.lean) — [`SNFCert/Roadmap/BridgeS3.lean:747`](../../../SNFCert/Roadmap/BridgeS3.lean#L747) (declaración: línea 748) · tipo: enunciado (teorema)  
- *En matemáticas:* `BCprime2_S3_abstract`: `BC′₂(S₃) ≅ ℤ/2`, vía `theorem52`.
- *Corresponde a:* Paper Teorema 5.2.
- *Qué comprobar:* Que `relBC false` es `BC′`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 18 entradas de este lote»): `BCprime2_S3_abstract`: `BC′₂(S₃) ≅ ℤ/2` vía `theorem52`. Alcance: solo qué afirma cada definición o teorema del puente específico de S₃ (11 columnas, 4 subgrupos abelianos no triviales, 5 caracteres, `Y = H`; superado en general por el puente general, M10); no cubre las pruebas de Lean. Axiomas de `BC2_S3_abstract` comprobados el 2 dic 2026. ☐ dudas: ninguna registrada



### `SNFCert/Roadmap/CharBridge.lean`  (≈ 20 min, estimación)

**R078 · `(comentario de módulo)`** (CharBridge.lean) — [`SNFCert/Roadmap/CharBridge.lean:24`](../../../SNFCert/Roadmap/CharBridge.lean#L24) (declaración: línea 28) · tipo: solo menciona REVIEW  
- *En matemáticas:* Comentario de módulo de `CharBridge.lean` (B3): describe `toCircle`, `toCircle_isChr`, `_injective`, `_surjective`, `card_chars_eq_length`, `chars_bridge`; y dice «`IsListOf E H Hs` es el enlace **REVIEW'd** entre una lista de índices y un subgrupo de Lean».
- *Corresponde a:* B3. **Solo menciona** `REVIEW`; el enunciado está en R080 (`IsListOf`).
- *Qué comprobar:* Nada propio. Útil como mapa de lo que prueba B3.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 9 entradas de este lote»): comentario de módulo de `CharBridge.lean`: solo menciona `REVIEW`; mapa de B3 y recordatorio de que `IsListOf` es el enlace revisado. Alcance: solo qué afirma cada definición o teorema (anclados en `IsChr`, `IsListOf` y `Sym.gen`, ya aprobados; axiomas de `toCircle_isChr`, `toCircle_injective`, `card_chars_eq_natCard`, `card_chars_eq_length` y `gen_iff_closure_eq_top` comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean (dualidad de Pontryagin incluida) ni la corrección de los resultados de Mathlib que usan (`AddChar.card_eq`, `AddChar.exists_apply_ne_zero`). ☐ dudas: ninguna registrada


**R082 · `toCircle_isChr`** (CharBridge.lean) — [`SNFCert/Roadmap/CharBridge.lean:733`](../../../SNFCert/Roadmap/CharBridge.lean#L733) (declaración: línea 736) · tipo: puente modelo↔R7  
- *En matemáticas:* (a) `toCircle_isChr`: un carácter del modelo (`isHom`) es, vía `toCircle`, un `IsChr Hs`: 1 fuera de `Hs`, multiplicativo en `Hs`.
- *Corresponde a:* B3.
- *Qué comprobar:* Que `IsChr` (R127) es la noción correcta de carácter de `Hs`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 9 entradas de este lote»): `toCircle_isChr`: un carácter del modelo es, vía `toCircle`, un `IsChr Hs`. Alcance: solo qué afirma cada definición o teorema (anclados en `IsChr`, `IsListOf` y `Sym.gen`, ya aprobados; axiomas de `toCircle_isChr`, `toCircle_injective`, `card_chars_eq_natCard`, `card_chars_eq_length` y `gen_iff_closure_eq_top` comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean (dualidad de Pontryagin incluida) ni la corrección de los resultados de Mathlib que usan (`AddChar.card_eq`, `AddChar.exists_apply_ne_zero`). ☐ dudas: ninguna registrada


**R083 · `toCircle_injective`** (CharBridge.lean) — [`SNFCert/Roadmap/CharBridge.lean:752`](../../../SNFCert/Roadmap/CharBridge.lean#L752) (declaración: línea 754) · tipo: puente modelo↔R7  
- *En matemáticas:* (b) `toCircle_injective`: dos caracteres del modelo con la misma `toCircle` son iguales como listas.
- *Corresponde a:* B3.
- *Qué comprobar:* Que la hipótesis `isHom` (entradas `< D`) basta para inyectividad.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 9 entradas de este lote»): `toCircle_injective`: dos caracteres del modelo con la misma `toCircle` son iguales como listas. Alcance: solo qué afirma cada definición o teorema (anclados en `IsChr`, `IsListOf` y `Sym.gen`, ya aprobados; axiomas de `toCircle_isChr`, `toCircle_injective`, `card_chars_eq_natCard`, `card_chars_eq_length` y `gen_iff_closure_eq_top` comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean (dualidad de Pontryagin incluida) ni la corrección de los resultados de Mathlib que usan (`AddChar.card_eq`, `AddChar.exists_apply_ne_zero`). ☐ dudas: ninguna registrada


**R085 · `extHom`** (CharBridge.lean) — [`SNFCert/Roadmap/CharBridge.lean:854`](../../../SNFCert/Roadmap/CharBridge.lean#L854) (declaración: línea 856) · tipo: definición  
- *En matemáticas:* `extHom Hs f`: la extensión por `1` de un homomorfismo `f : Hs →* Circle` a una función `G → Circle`.
- *Corresponde a:* B3 (auxiliar de conteo).
- *Qué comprobar:* Que fuera de `Hs` vale 1.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 9 entradas de este lote»): `extHom`: extensión por `1` de un homomorfismo `Hs →* Circle` a `G → Circle`. Alcance: solo qué afirma cada definición o teorema (anclados en `IsChr`, `IsListOf` y `Sym.gen`, ya aprobados; axiomas de `toCircle_isChr`, `toCircle_injective`, `card_chars_eq_natCard`, `card_chars_eq_length` y `gen_iff_closure_eq_top` comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean (dualidad de Pontryagin incluida) ni la corrección de los resultados de Mathlib que usan (`AddChar.card_eq`, `AddChar.exists_apply_ne_zero`). ☐ dudas: ninguna registrada


**R086 · `card_chars_eq_natCard`** (CharBridge.lean) — [`SNFCert/Roadmap/CharBridge.lean:889`](../../../SNFCert/Roadmap/CharBridge.lean#L889) (declaración: línea 892) · tipo: enunciado (teorema)  
- *En matemáticas:* `card_chars_eq_natCard`: `(T.chars D H).toFinset.card = Nat.card (Hs →* Circle)`.
- *Corresponde a:* B3.
- *Qué comprobar:* Que habla de `Hom(Hs, Circle)` y no de otra cosa (vale para todo subgrupo).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 9 entradas de este lote»): `card_chars_eq_natCard`: `(T.chars D H)` tiene tantos elementos como `Hom(Hs, Circle)`. Alcance: solo qué afirma cada definición o teorema (anclados en `IsChr`, `IsListOf` y `Sym.gen`, ya aprobados; axiomas de `toCircle_isChr`, `toCircle_injective`, `card_chars_eq_natCard`, `card_chars_eq_length` y `gen_iff_closure_eq_top` comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean (dualidad de Pontryagin incluida) ni la corrección de los resultados de Mathlib que usan (`AddChar.card_eq`, `AddChar.exists_apply_ne_zero`). ☐ dudas: ninguna registrada


**R087 · `card_chars_eq_length`** (CharBridge.lean) — [`SNFCert/Roadmap/CharBridge.lean:936`](../../../SNFCert/Roadmap/CharBridge.lean#L936) (declaración: línea 939) · tipo: enunciado (teorema)  
- *En matemáticas:* `card_chars_eq_length`: para `H` abeliano, el modelo tiene exactamente `|H|` caracteres distintos.
- *Corresponde a:* Spec §2 (`|H^∨| = |H|`); usa B1 (dualidad de Pontryagin).
- *Qué comprobar:* Que es el hecho estándar `|Hom(H, ℂ^×)| = |H|` para `H` abeliano finito.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 9 entradas de este lote»): `card_chars_eq_length`: para `H` abeliano, el modelo tiene exactamente `|H|` caracteres distintos. Alcance: solo qué afirma cada definición o teorema (anclados en `IsChr`, `IsListOf` y `Sym.gen`, ya aprobados; axiomas de `toCircle_isChr`, `toCircle_injective`, `card_chars_eq_natCard`, `card_chars_eq_length` y `gen_iff_closure_eq_top` comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean (dualidad de Pontryagin incluida) ni la corrección de los resultados de Mathlib que usan (`AddChar.card_eq`, `AddChar.exists_apply_ne_zero`). ☐ dudas: ninguna registrada



### `SNFCert/Roadmap/Mobius.lean`  (≈ 5 min, estimación)

**R089 · `(comentario de módulo)`** (Mobius.lean) — [`SNFCert/Roadmap/Mobius.lean:30`](../../../SNFCert/Roadmap/Mobius.lean#L30) (declaración: línea 34) · tipo: solo menciona REVIEW  
- *En matemáticas:* Comentario de módulo de `Mobius.lean`: lista lo que Mathlib ya tiene (`IncidenceAlgebra.mu`, inversión) y lo que se prueba (`psi`, `phi`, Weisner, `lemma_2_1`). Contiene la frase «Nothing here is a `REVIEW:` definition».
- *Corresponde a:* R4 paso 4; paper §2 (Möbius). **Es una mención negativa**: dice que ahí no hay definición para revisar.
- *Qué comprobar:* Nada que revisar. (Los `Ψ`, `Φ` sobre símbolos sí son `REVIEW`: R130, R131.)
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 9 entradas de este lote»): comentario de módulo de `Mobius.lean`: mención negativa («Nothing here is a `REVIEW:` definition»); sin nada que revisar. Alcance: solo qué afirma cada definición o teorema (anclados en `IsChr`, `IsListOf` y `Sym.gen`, ya aprobados; axiomas de `toCircle_isChr`, `toCircle_injective`, `card_chars_eq_natCard`, `card_chars_eq_length` y `gen_iff_closure_eq_top` comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean (dualidad de Pontryagin incluida) ni la corrección de los resultados de Mathlib que usan (`AddChar.card_eq`, `AddChar.exists_apply_ne_zero`). ☐ dudas: ninguna registrada



### `SNFCert/Roadmap/Pontryagin.lean`  (≈ 5 min, estimación)

**R090 · `charSet`** (Pontryagin.lean) — [`SNFCert/Roadmap/Pontryagin.lean:143`](../../../SNFCert/Roadmap/Pontryagin.lean#L143) (declaración: línea 148) · tipo: definición  
- *En matemáticas:* `charSet H β hβ`: el conjunto de caracteres de `H` dados por las restricciones a `H` de los miembros de `β` (como homs `H →* Circle`).
- *Corresponde a:* B1 (Pontryagin); paper §4 «`β` genera `H^∨`».
- *Qué comprobar:* Que solo importa el conjunto subyacente de `β` para «generar».
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 9 entradas de este lote»): `charSet`: caracteres de `H` dados por las restricciones a `H` de los miembros de `β`. Alcance: solo qué afirma cada definición o teorema (anclados en `IsChr`, `IsListOf` y `Sym.gen`, ya aprobados; axiomas de `toCircle_isChr`, `toCircle_injective`, `card_chars_eq_natCard`, `card_chars_eq_length` y `gen_iff_closure_eq_top` comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean (dualidad de Pontryagin incluida) ni la corrección de los resultados de Mathlib que usan (`AddChar.card_eq`, `AddChar.exists_apply_ne_zero`). ☐ dudas: ninguna registrada


**R091 · `gen_iff_closure_eq_top`** (Pontryagin.lean) — [`SNFCert/Roadmap/Pontryagin.lean:152`](../../../SNFCert/Roadmap/Pontryagin.lean#L152) (declaración: línea 165) · tipo: enunciado (teorema)  
- *En matemáticas:* `gen_iff_closure_eq_top`: para `H` finito conmutativo, «ningún `x ≠ 1` de `H` es anulado por todos los `b ∈ β`» ⇔ `Subgroup.closure (charSet H β) = ⊤` («`β` genera `H^∨`»).
- *Corresponde a:* Paper §4 («generating `H^∨`»); R7 la usa como `Sym.gen` (R128).
- *Qué comprobar:* Que el lado derecho es generación como **grupo** bajo producto puntual (la suma del paper) y el izquierdo es la forma de R7 (núcleo común trivial). Esto justifica que R7 no mencione dualidad.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 9 entradas de este lote»): `gen_iff_closure_eq_top`: «ningún `x ≠ 1` anulado por todos» ⇔ «`β` genera `H^∨` como grupo» para `H` finito conmutativo. Alcance: solo qué afirma cada definición o teorema (anclados en `IsChr`, `IsListOf` y `Sym.gen`, ya aprobados; axiomas de `toCircle_isChr`, `toCircle_injective`, `card_chars_eq_natCard`, `card_chars_eq_length` y `gen_iff_closure_eq_top` comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean (dualidad de Pontryagin incluida) ni la corrección de los resultados de Mathlib que usan (`AddChar.card_eq`, `AddChar.exists_apply_ne_zero`). ☐ dudas: ninguna registrada



### `SNFCert/Roadmap/RelBridge.lean`  (≈ 5 min, estimación)

**R092 · `colFin`** (RelBridge.lean) — [`SNFCert/Roadmap/RelBridge.lean:45`](../../../SNFCert/Roadmap/RelBridge.lean#L45) (declaración: línea 46) · tipo: definición  
- *En matemáticas:* `colFin E n s`: la columna de un símbolo del modelo: su posición en `E.tab.symbols n`.
- *Corresponde a:* B6b-1.
- *Qué comprobar:* Que la columna es el índice en la lista `symbols` (el mismo que usa `colOf` en `relB2`).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 10 entradas de este lote»): `colFin`: la columna de un símbolo del modelo es su posición en `E.tab.symbols n`. Alcance: solo qué afirma cada definición o teorema (el puente de las relaciones (C), (V) y (4.1) entre el modelo y R7, anclado en `relC`, `relV`, `Rel.eq` y `Rel.V`, ya aprobados; axiomas de ocho de los teoremas comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean ni que el paper y la formalización lean igual cada relación (M2, M3 y M7). ☐ dudas: ninguna registrada



### `SNFCert/Roadmap/RelBridgeAssembly.lean`  (≈ 5 min, estimación)

**R094 · `rawRows`** (RelBridgeAssembly.lean) — [`SNFCert/Roadmap/RelBridgeAssembly.lean:27`](../../../SNFCert/Roadmap/RelBridgeAssembly.lean#L27) (declaración: línea 28) · tipo: definición  
- *En matemáticas:* `rawRows T n`: las filas de `relationRows` **antes** de `dropTrivialRows`: por cada símbolo, las filas (C), (V), (B2).
- *Corresponde a:* B6c.
- *Qué comprobar:* Que es literalmente `syms.flatMap (relC ++ relV ++ relB2)` (R030, `relationRows`).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 10 entradas de este lote»): `rawRows`: las filas de `relationRows` antes de `dropTrivialRows` (`syms.flatMap (relC ++ relV ++ relB2)`). Alcance: solo qué afirma cada definición o teorema (el puente de las relaciones (C), (V) y (4.1) entre el modelo y R7, anclado en `relC`, `relV`, `Rel.eq` y `Rel.V`, ya aprobados; axiomas de ocho de los teoremas comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean ni que el paper y la formalización lean igual cada relación (M2, M3 y M7). ☐ dudas: ninguna registrada



### `SNFCert/Roadmap/RelBridgeB2.lean`  (≈ 5 min, estimación)

**R101 · `exists_eqSym`** (RelBridgeB2.lean) — [`SNFCert/Roadmap/RelBridgeB2.lean:208`](../../../SNFCert/Roadmap/RelBridgeB2.lean#L208) (declaración: línea 209) · tipo: enunciado (teorema)  
- *En matemáticas:* `exists_eqSym`: si `t.β = b ::ₘ b ::ₘ rest`, entonces `t' = (H, Y, b ::ₘ rest)` es un símbolo.
- *Corresponde a:* Paper (4.1).
- *Qué comprobar:* Que el símbolo reducido sigue cumpliendo `r ≥ 1` y generación.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 10 entradas de este lote»): `exists_eqSym`: si `t.β = b ::ₘ b ::ₘ rest`, `t' = (H, Y, b ::ₘ rest)` es un símbolo. Alcance: solo qué afirma cada definición o teorema (el puente de las relaciones (C), (V) y (4.1) entre el modelo y R7, anclado en `relC`, `relV`, `Rel.eq` y `Rel.V`, ya aprobados; axiomas de ocho de los teoremas comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean ni que el paper y la formalización lean igual cada relación (M2, M3 y M7). ☐ dudas: ninguna registrada



### `SNFCert/Roadmap/RelBridgeB2b.lean`  (≈ 10 min, estimación)

**R107 · `eq_model_to_abs`** (RelBridgeB2b.lean) — [`SNFCert/Roadmap/RelBridgeB2b.lean:390`](../../../SNFCert/Roadmap/RelBridgeB2b.lean#L390) (declaración: línea 392) · tipo: puente modelo↔R7  
- *En matemáticas:* `eq_model_to_abs`: toda fila `s − (s∖{b_j})` del modelo (entradas iguales) es `colEquiv (t − t')` para una instancia `Rel.eq` de (4.1) (vale para ambos `θ`).
- *Corresponde a:* B6b-1; paper (4.1).
- *Qué comprobar:* Que `t'` tiene mismo `H`, `Y` y `β' = b ::ₘ rest`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 10 entradas de este lote»): `eq_model_to_abs`: toda fila (4.1) del modelo es `colEquiv` de una instancia `Rel.eq`. Alcance: solo qué afirma cada definición o teorema (el puente de las relaciones (C), (V) y (4.1) entre el modelo y R7, anclado en `relC`, `relV`, `Rel.eq` y `Rel.V`, ya aprobados; axiomas de ocho de los teoremas comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean ni que el paper y la formalización lean igual cada relación (M2, M3 y M7). ☐ dudas: ninguna registrada


**R108 · `eq_abs_to_model`** (RelBridgeB2b.lean) — [`SNFCert/Roadmap/RelBridgeB2b.lean:402`](../../../SNFCert/Roadmap/RelBridgeB2b.lean#L402) (declaración: línea 404) · tipo: puente modelo↔R7  
- *En matemáticas:* `eq_abs_to_model`: toda instancia `Rel.eq t t' b rest` de (4.1) es `colEquiv` de una fila `s − (s∖{b_j})` del modelo (posiciones `i<j` de entradas iguales).
- *Corresponde a:* B6b-1; paper (4.1).
- *Qué comprobar:* Que cubre *todas* las instancias abstractas (no solo posiciones consecutivas).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 10 entradas de este lote»): `eq_abs_to_model`: toda instancia `Rel.eq` es `colEquiv` de una fila (4.1) del modelo. Alcance: solo qué afirma cada definición o teorema (el puente de las relaciones (C), (V) y (4.1) entre el modelo y R7, anclado en `relC`, `relV`, `Rel.eq` y `Rel.V`, ya aprobados; axiomas de ocho de los teoremas comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean ni que el paper y la formalización lean igual cada relación (M2, M3 y M7). ☐ dudas: ninguna registrada



### `SNFCert/Roadmap/RelBridgeC.lean`  (≈ 10 min, estimación)

**R109 · `isListOf_conjSub`** (RelBridgeC.lean) — [`SNFCert/Roadmap/RelBridgeC.lean:34`](../../../SNFCert/Roadmap/RelBridgeC.lean#L34) (declaración: línea 37) · tipo: puente modelo↔R7  
- *En matemáticas:* `isListOf_conjSub`: la lista ordenada `conjSub (idx γ) H = sort(H.map (conj γ))` es el subgrupo conjugado `γ Hs γ⁻¹` (`cSub γ Hs`, `{x | γ⁻¹xγ ∈ Hs}`): sin duplicados, índices válidos, `x ∈ γHsγ⁻¹ ⇔ idx x ∈ conjSub`.
- *Corresponde a:* B6b-2, relación (C).
- *Qué comprobar:* Que `cSub γ Hs = γ Hs γ⁻¹` coincide con el `gHg⁻¹` del paper.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 10 entradas de este lote»): `isListOf_conjSub`: la lista `conjSub (idx γ) H` es el subgrupo conjugado `γ Hs γ⁻¹`. Alcance: solo qué afirma cada definición o teorema (el puente de las relaciones (C), (V) y (4.1) entre el modelo y R7, anclado en `relC`, `relV`, `Rel.eq` y `Rel.V`, ya aprobados; axiomas de ocho de los teoremas comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean ni que el paper y la formalización lean igual cada relación (M2, M3 y M7). ☐ dudas: ninguna registrada


**R110 · `tc_conjChr`** (RelBridgeC.lean) — [`SNFCert/Roadmap/RelBridgeC.lean:81`](../../../SNFCert/Roadmap/RelBridgeC.lean#L81) (declaración: línea 83) · tipo: puente modelo↔R7  
- *En matemáticas:* `tc_conjChr`: `conjChr (idx γ) H b` (el `b^g` del modelo: lista de valores de `b(g⁻¹h'g)` en `gHg⁻¹`) va bajo `toCircle` al carácter conjugado de R7 `cF γ (toCircle b) = (x ↦ toCircle b (γ⁻¹ x γ))`.
- *Corresponde a:* B6b-2, relación (C); paper `β^g`.
- *Qué comprobar:* Que `b^g(x) = b(g⁻¹xg)` en ambos lados (misma dirección que el subgrupo `gHg⁻¹`).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 10 entradas de este lote»): `tc_conjChr`: `conjChr` del modelo va bajo `toCircle` al `cF γ` de R7 (misma dirección `b(g⁻¹ x g)`). Alcance: solo qué afirma cada definición o teorema (el puente de las relaciones (C), (V) y (4.1) entre el modelo y R7, anclado en `relC`, `relV`, `Rel.eq` y `Rel.V`, ya aprobados; axiomas de ocho de los teoremas comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean ni que el paper y la formalización lean igual cada relación (M2, M3 y M7). ☐ dudas: ninguna registrada



### `SNFCert/Roadmap/RelBridgeV.lean`  (≈ 10 min, estimación)

**R115 · `relV_ne_nil_iff`** (RelBridgeV.lean) — [`SNFCert/Roadmap/RelBridgeV.lean:203`](../../../SNFCert/Roadmap/RelBridgeV.lean#L203) (declaración: línea 205) · tipo: puente modelo↔R7  
- *En matemáticas:* `relV_ne_nil_iff`: para el símbolo del modelo `s` correspondiente al abstracto `t`, `relV` produce la fila `s = 0` **si y solo si** el multiconjunto `t.β` tiene dos miembros cuyo producto es el carácter trivial.
- *Corresponde a:* Paper (V); B6b-2.
- *Qué comprobar:* «Dos miembros» = dos **posiciones** del multiconjunto (`b ::ₘ b' ::ₘ rest`), de modo que `b = b'` de orden 2 repetido cuenta. Es el punto F3.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 10 entradas de este lote»): `relV_ne_nil_iff`: `relV` produce la fila `s = 0` sii `t.β` tiene dos posiciones cuyo producto es trivial. Alcance: solo qué afirma cada definición o teorema (el puente de las relaciones (C), (V) y (4.1) entre el modelo y R7, anclado en `relC`, `relV`, `Rel.eq` y `Rel.V`, ya aprobados; axiomas de ocho de los teoremas comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean ni que el paper y la formalización lean igual cada relación (M2, M3 y M7). ☐ dudas: ninguna registrada


**R116 · `V_model_to_abs`** (RelBridgeV.lean) — [`SNFCert/Roadmap/RelBridgeV.lean:235`](../../../SNFCert/Roadmap/RelBridgeV.lean#L235) (declaración: línea 236) · tipo: puente modelo↔R7  
- *En matemáticas:* `V_model_to_abs`: toda fila de `relV` es `colEquiv` de un generador (V) abstracto `single t 1`.
- *Corresponde a:* B6b-2.
- *Qué comprobar:* Que el abstracto `Rel.V` es la relación (V) de R125.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 10 entradas de este lote»): `V_model_to_abs`: toda fila de `relV` es `colEquiv` de un generador abstracto `Rel.V`. Alcance: solo qué afirma cada definición o teorema (el puente de las relaciones (C), (V) y (4.1) entre el modelo y R7, anclado en `relC`, `relV`, `Rel.eq` y `Rel.V`, ya aprobados; axiomas de ocho de los teoremas comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean ni que el paper y la formalización lean igual cada relación (M2, M3 y M7). ☐ dudas: ninguna registrada


**R117 · `V_abs_to_model`** (RelBridgeV.lean) — [`SNFCert/Roadmap/RelBridgeV.lean:252`](../../../SNFCert/Roadmap/RelBridgeV.lean#L252) (declaración: línea 254) · tipo: puente modelo↔R7  
- *En matemáticas:* `V_abs_to_model`: todo generador (V) abstracto `single t 1` (`t.β = b ::ₘ b' ::ₘ rest`, `b·b' = 1`) es `colEquiv` de la fila `[(col s, 1)]` que produce el modelo.
- *Corresponde a:* B6b-2.
- *Qué comprobar:* Que no hay generadores abstractos sin fila del modelo.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 10 entradas de este lote»): `V_abs_to_model`: todo generador abstracto `Rel.V` es `colEquiv` de una fila de `relV`. Alcance: solo qué afirma cada definición o teorema (el puente de las relaciones (C), (V) y (4.1) entre el modelo y R7, anclado en `relC`, `relV`, `Rel.eq` y `Rel.V`, ya aprobados; axiomas de ocho de los teoremas comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean ni que el paper y la formalización lean igual cada relación (M2, M3 y M7). ☐ dudas: ninguna registrada



### `SNFCert/Roadmap/Thm52Sym.lean`  (≈ 5 min, estimación)

**R130 · `Psi`** (Thm52Sym.lean) — [`SNFCert/Roadmap/Thm52Sym.lean:200`](../../../SNFCert/Roadmap/Thm52Sym.lean#L200) (declaración: línea 201) · tipo: definición  
- *En matemáticas:* `Psi`: `Ψ((H,Y,β)) = Σ_{H′ ≤ H} (H′, Y, β|_{H′})`, con la convención «un cero ⇒ símbolo nulo» (`rF`).
- *Corresponde a:* Paper §5.4.
- *Qué comprobar:* Que la suma es sobre todos los subgrupos `H′ ≤ H` (incluido `H′ = H`) y la convención del cero. Solo importa para `theorem52` (R67), no para el puente del modelo.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R130, R131, R147, R148 y las cinco filas»): `Psi`: `Ψ((H,Y,β)) = Σ_{H′ ≤ H} (H′, Y, β|_{H′})` con la convención del cero (`rF`). Alcance: solo qué afirma cada definición, teorema o herramienta (`Ψ` y `Φ` de §5.4, `theorem52` como el isomorfismo inducido por `Ψ` con inverso inducido por `Φ`, transferencia de isomorfismos del modelo al grupo abstracto, y las herramientas de orden, caracteres y tabla del grupo; axiomas de `theorem52`, `theorem52_mk`, `theorem52_symm_mk`, `abstract_of_model` y `BCModel_enum_independent` comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, que la `μ` de `Subgroup G` usada en `Phi` coincida con la del paper (la coincidencia sobre `[K,H]` no está formalizada en el proyecto), ni que `lexLt` sea un orden total (se supone). ☐ dudas: ninguna registrada


**R131 · `Phi`** (Thm52Sym.lean) — [`SNFCert/Roadmap/Thm52Sym.lean:204`](../../../SNFCert/Roadmap/Thm52Sym.lean#L204) (declaración: línea 206) · tipo: definición  
- *En matemáticas:* `Phi`: `Φ((H,Y,β)) = Σ_{H′ ≤ H} μ(H′,H)(H′, Y, β|_{H′})`, con `μ` la función de Möbius del retículo de subgrupos.
- *Corresponde a:* Paper §5.4.
- *Qué comprobar:* Que `μ(H′,H)` (primer argumento el más pequeño). Solo para `theorem52`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R130, R131, R147, R148 y las cinco filas»): `Phi`: `Φ((H,Y,β)) = Σ_{H′ ≤ H} μ(H′,H)(H′, Y, β|_{H′})`, con `μ` de `Subgroup G`. Alcance: solo qué afirma cada definición, teorema o herramienta (`Ψ` y `Φ` de §5.4, `theorem52` como el isomorfismo inducido por `Ψ` con inverso inducido por `Φ`, transferencia de isomorfismos del modelo al grupo abstracto, y las herramientas de orden, caracteres y tabla del grupo; axiomas de `theorem52`, `theorem52_mk`, `theorem52_symm_mk`, `abstract_of_model` y `BCModel_enum_independent` comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, que la `μ` de `Subgroup G` usada en `Phi` coincida con la del paper (la coincidencia sobre `[K,H]` no está formalizada en el proyecto), ni que `lexLt` sea un orden total (se supone). ☐ dudas: ninguna registrada



### Entradas añadidas el 11 nov 2026 (R134–R151)

Añadidas al actualizar el paquete en la rama `claude/review-fixes-2026-11`: los seis corolarios abstractos y los dos lemas `theorem52_mk` son de esa rama; las de `DpCerts/` y `Thm52CrossMore.lean` ya estaban en `master` pero el paquete no las recogía. Mismas reglas que el resto: la columna «En matemáticas» es paráfrasis mía de la docstring, no una verificación.

**R134 · `BC2_S4_abstract`** (AbstractExamples.lean) — [`SNFCert/AbstractExamples.lean:22`](../../../SNFCert/AbstractExamples.lean#L22) (declaración: línea 24) · tipo: enunciado (teorema)  
- *En matemáticas:* `BC₂(S₄) ≅ (ℤ/2)³` para el grupo abstracto `Equiv.Perm (Fin 4)`: símbolos de R7 módulo (C), (V), (B2).
- *Corresponde a:* Paper §6 (tabla). Prueba: `abstract_of_model s4E 2 BC2_S4`.
- *Qué comprobar:* Que el grupo es `S₄`, que `relBC true` es (B2) y que el lado derecho es `(Fin 3 → ZMod 2)`. El riesgo real está en `FreeSym`/`relBC` (R123, R128) y en `bridge_general`, no aquí.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 18 entradas de este lote»): `BC2_S4_abstract`: `BC₂(S₄) ≅ (ℤ/2)³` con `G = Equiv.Perm (Fin 4)`. Alcance: solo qué afirma cada teorema o definición sobre el grupo concreto (el grupo es el que se dice, `true` selecciona (B2) con `Θ₂` y `false` (B2′); enunciados comprobados con `#check` y axiomas el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean ni los certificados de datos. ☐ dudas: ninguna registrada


**R135 · `BCprime2_S4_abstract`** (AbstractExamples.lean) — [`SNFCert/AbstractExamples.lean:29`](../../../SNFCert/AbstractExamples.lean#L29) (declaración: línea 30) · tipo: enunciado (teorema)  
- *En matemáticas:* `BC′₂(S₄) ≅ (ℤ/2)³`: lo mismo con (B2′) (`relBC false`).
- *Corresponde a:* Paper §5 + §6. Prueba: `abstract_prime_of_model` (usa `theorem52`).
- *Qué comprobar:* Que `false` selecciona (B2′).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 18 entradas de este lote»): `BCprime2_S4_abstract`: `BC′₂(S₄) ≅ (ℤ/2)³`. Alcance: solo qué afirma cada teorema o definición sobre el grupo concreto (el grupo es el que se dice, `true` selecciona (B2) con `Θ₂` y `false` (B2′); enunciados comprobados con `#check` y axiomas el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean ni los certificados de datos. ☐ dudas: ninguna registrada


**R136 · `BC2_C2S3_abstract`** (AbstractExamples.lean) — [`SNFCert/AbstractExamples.lean:35`](../../../SNFCert/AbstractExamples.lean#L35) (declaración: línea 37) · tipo: enunciado (teorema)  
- *En matemáticas:* `BC₂(C₂ × S₃) ≅ (ℤ/2)⁵ × ℤ/4`, con `G = Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)`.
- *Corresponde a:* Paper §6.5 (`D₆ ≅ C₂ × S₃`).
- *Qué comprobar:* Que `Multiplicative (ZMod 2)` es el grupo cíclico de orden 2 escrito multiplicativamente y que el lado derecho es `(Fin 5 → ZMod 2) × ZMod 4`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 18 entradas de este lote»): `BC2_C2S3_abstract`: `BC₂(C₂ × S₃) ≅ (ℤ/2)⁵ × ℤ/4`. Alcance: solo qué afirma cada teorema o definición sobre el grupo concreto (el grupo es el que se dice, `true` selecciona (B2) con `Θ₂` y `false` (B2′); enunciados comprobados con `#check` y axiomas el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean ni los certificados de datos. ☐ dudas: ninguna registrada


**R137 · `BCprime2_C2S3_abstract`** (AbstractExamples.lean) — [`SNFCert/AbstractExamples.lean:43`](../../../SNFCert/AbstractExamples.lean#L43) (declaración: línea 44) · tipo: enunciado (teorema)  
- *En matemáticas:* `BC′₂(C₂ × S₃) ≅ (ℤ/2)⁵ × ℤ/4`.
- *Corresponde a:* Paper §5 + §6.5.
- *Qué comprobar:* Igual que R136 con (B2′).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 18 entradas de este lote»): `BCprime2_C2S3_abstract`: `BC′₂(C₂ × S₃) ≅ (ℤ/2)⁵ × ℤ/4`. Alcance: solo qué afirma cada teorema o definición sobre el grupo concreto (el grupo es el que se dice, `true` selecciona (B2) con `Θ₂` y `false` (B2′); enunciados comprobados con `#check` y axiomas el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean ni los certificados de datos. ☐ dudas: ninguna registrada


**R138 · `BC2_A5_abstract`** (AbstractExamples.lean) — [`SNFCert/AbstractExamples.lean:50`](../../../SNFCert/AbstractExamples.lean#L50) (declaración: línea 52) · tipo: enunciado (teorema)  
- *En matemáticas:* `BC₂(A₅) ≅ (ℤ/2)³`, con `G = alternatingGroup (Fin 5)`.
- *Corresponde a:* Paper §6 (tabla).
- *Qué comprobar:* Que `alternatingGroup (Fin 5)` (un subgrupo de `Equiv.Perm (Fin 5)` visto como grupo) es `A₅`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 18 entradas de este lote»): `BC2_A5_abstract`: `BC₂(A₅) ≅ (ℤ/2)³` con `G = alternatingGroup (Fin 5)`. Alcance: solo qué afirma cada teorema o definición sobre el grupo concreto (el grupo es el que se dice, `true` selecciona (B2) con `Θ₂` y `false` (B2′); enunciados comprobados con `#check` y axiomas el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean ni los certificados de datos. ☐ dudas: ninguna registrada


**R139 · `BCprime2_A5_abstract`** (AbstractExamples.lean) — [`SNFCert/AbstractExamples.lean:57`](../../../SNFCert/AbstractExamples.lean#L57) (declaración: línea 58) · tipo: enunciado (teorema)  
- *En matemáticas:* `BC′₂(A₅) ≅ (ℤ/2)³`.
- *Corresponde a:* Paper §5 + §6.
- *Qué comprobar:* Igual que R138 con (B2′).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 18 entradas de este lote»): `BCprime2_A5_abstract`: `BC′₂(A₅) ≅ (ℤ/2)³`. Alcance: solo qué afirma cada teorema o definición sobre el grupo concreto (el grupo es el que se dice, `true` selecciona (B2) con `Θ₂` y `false` (B2′); enunciados comprobados con `#check` y axiomas el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean ni los certificados de datos. ☐ dudas: ninguna registrada


**R140 · (comentario de módulo de `Certs.lean`)** (Certs.lean) — [`SNFCert/DpCerts/Certs.lean:12`](../../../SNFCert/DpCerts/Certs.lean#L12) · tipo: solo menciona REVIEW  
- *En matemáticas:* Explica qué prueban `dp5`…`dp31`: `FormulaStatement p` y cadena de divisibilidad para la presentación `Q_p`.
- *Corresponde a:* Paper §6.2 (fórmula de `D_p`).
- *Qué comprobar:* Lee el aviso: son teoremas sobre la presentación `Q_p`; que `Q_p = BC₂(D_p)` **no** está probado en general, ni la fórmula para todo `p`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 7 entradas de este lote»): comentario de módulo de `Certs.lean`: `dp5…dp31` prueban `FormulaStatement p` y la cadena de divisibilidad para `Q_p`; no `BC₂(D_p)`. Alcance: solo qué dice cada definición o comentario sobre la presentación `Q_p` (no sobre `BC₂(D_p)`); contrastado el 2 dic 2026 con la fórmula evaluada para `p = 5, 7, 11, 13, 17, 19, 23, 29, 31` (`p = 5`: `[2,2]`; `p = 7`: `[2,2,4]`, que coinciden con las matrices de Julia certificadas de `D₅` y `D₇`) y con los axiomas de `dp5` y `dp31` (solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, los certificados de `certs/dp/`, que `Q_p` sea `BC₂(D_p)` (no probado), la fórmula para todo `p`, ni la presentación de origen (un informe teórico escrito por IA y sin revisar). ☐ dudas: ninguna registrada


**R141 · `predRank`** (Formula.lean) — [`SNFCert/DpCerts/Formula.lean:10`](../../../SNFCert/DpCerts/Formula.lean#L10) (declaración: línea 13) · tipo: definición  
- *En matemáticas:* Rango libre de la fórmula: `(p−5)(p−7)/24` (división natural).
- *Corresponde a:* Paper §6.2.
- *Qué comprobar:* Que la fórmula es la del artículo; para `p < 5` la resta natural trunca (solo se usa con primos `p ≥ 5`).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 7 entradas de este lote»): `predRank`: rango libre `(p−5)(p−7)/24` (división natural). Alcance: solo qué dice cada definición o comentario sobre la presentación `Q_p` (no sobre `BC₂(D_p)`); contrastado el 2 dic 2026 con la fórmula evaluada para `p = 5, 7, 11, 13, 17, 19, 23, 29, 31` (`p = 5`: `[2,2]`; `p = 7`: `[2,2,4]`, que coinciden con las matrices de Julia certificadas de `D₅` y `D₇`) y con los axiomas de `dp5` y `dp31` (solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, los certificados de `certs/dp/`, que `Q_p` sea `BC₂(D_p)` (no probado), la fórmula para todo `p`, ni la presentación de origen (un informe teórico escrito por IA y sin revisar). ☐ dudas: ninguna registrada


**R142 · `predTors`** (Formula.lean) — [`SNFCert/DpCerts/Formula.lean:15`](../../../SNFCert/DpCerts/Formula.lean#L15) (declaración: línea 20) · tipo: definición  
- *En matemáticas:* Torsión de la fórmula `(ℤ/2)^{(p−3)/2} × ℤ/((p²−1)/12)` escrita como factores invariantes (`[2,…,2,m]` si `m` es par, `[2,…,2,2m]` con un 2 menos si `m` es impar).
- *Corresponde a:* Paper §6.2 + teorema chino del resto.
- *Qué comprobar:* El caso `m` impar: `ℤ/2 × ℤ/m ≅ ℤ/2m`; esa identificación **no** está formalizada, solo la forma de factores invariantes.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 7 entradas de este lote»): `predTors`: torsión `(ℤ/2)^{(p−3)/2} × ℤ/((p²−1)/12)` como factores invariantes. Alcance: solo qué dice cada definición o comentario sobre la presentación `Q_p` (no sobre `BC₂(D_p)`); contrastado el 2 dic 2026 con la fórmula evaluada para `p = 5, 7, 11, 13, 17, 19, 23, 29, 31` (`p = 5`: `[2,2]`; `p = 7`: `[2,2,4]`, que coinciden con las matrices de Julia certificadas de `D₅` y `D₇`) y con los axiomas de `dp5` y `dp31` (solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, los certificados de `certs/dp/`, que `Q_p` sea `BC₂(D_p)` (no probado), la fórmula para todo `p`, ni la presentación de origen (un informe teórico escrito por IA y sin revisar). ☐ dudas: ninguna registrada


**R143 · `FormulaStatement`** (Formula.lean) — [`SNFCert/DpCerts/Formula.lean:24`](../../../SNFCert/DpCerts/Formula.lean#L24) (declaración: línea 26) · tipo: definición  
- *En matemáticas:* «La fórmula vale para `Q_p`»: `Coker (interiorMat p) ≅ ℤ^{predRank p} × Π ℤ/(predTors p)ᵢ`.
- *Corresponde a:* Paper §6.2.
- *Qué comprobar:* Que habla de `interiorMat p` (la presentación), no de `BC₂(D_p)`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 7 entradas de este lote»): `FormulaStatement`: `Coker (interiorMat p) ≅ ℤ^{predRank p} × Π ℤ/(predTors p)ᵢ`. Alcance: solo qué dice cada definición o comentario sobre la presentación `Q_p` (no sobre `BC₂(D_p)`); contrastado el 2 dic 2026 con la fórmula evaluada para `p = 5, 7, 11, 13, 17, 19, 23, 29, 31` (`p = 5`: `[2,2]`; `p = 7`: `[2,2,4]`, que coinciden con las matrices de Julia certificadas de `D₅` y `D₇`) y con los axiomas de `dp5` y `dp31` (solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, los certificados de `certs/dp/`, que `Q_p` sea `BC₂(D_p)` (no probado), la fórmula para todo `p`, ni la presentación de origen (un informe teórico escrito por IA y sin revisar). ☐ dudas: ninguna registrada


**R144 · (comentario de módulo de `Interior.lean`)** (Interior.lean) — [`SNFCert/DpCerts/Interior.lean:7`](../../../SNFCert/DpCerts/Interior.lean#L7), [`SNFCert/DpCerts/Interior.lean:8`](../../../SNFCert/DpCerts/Interior.lean#L8) · tipo: solo menciona REVIEW  
- *En matemáticas:* Describe `Q_p`: generadores `y_{a,b}` con `a, b ≠ 0`, `y_{a,b} = y_{b,a} = y_{−a,−b}`; (V) `y_{a,−a} = 0`; (B) `y_{a,b} = y_{a−b,b} + y_{a,b−a}`, incluido `b = −a`. (La línea 8 solo contiene la palabra «UNREVIEWED».)
- *Corresponde a:* `docs/reports/research_theory_claude.md` §3.1 (informe sin revisar).
- *Qué comprobar:* Que la presentación es la que quieres; el caso `b = −a` de (B).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 7 entradas de este lote»): comentario de módulo de `Interior.lean`: la presentación `Q_p` (generadores `y_{a,b}`, (V) `y_{a,−a} = 0`, (B) con el caso `b = −a`). Alcance: solo qué dice cada definición o comentario sobre la presentación `Q_p` (no sobre `BC₂(D_p)`); contrastado el 2 dic 2026 con la fórmula evaluada para `p = 5, 7, 11, 13, 17, 19, 23, 29, 31` (`p = 5`: `[2,2]`; `p = 7`: `[2,2,4]`, que coinciden con las matrices de Julia certificadas de `D₅` y `D₇`) y con los axiomas de `dp5` y `dp31` (solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, los certificados de `certs/dp/`, que `Q_p` sea `BC₂(D_p)` (no probado), la fórmula para todo `p`, ni la presentación de origen (un informe teórico escrito por IA y sin revisar). ☐ dudas: ninguna registrada


**R145 · `interiorRows`** (Interior.lean) — [`SNFCert/DpCerts/Interior.lean:63`](../../../SNFCert/DpCerts/Interior.lean#L63) (declaración: línea 65) · tipo: definición  
- *En matemáticas:* Todas las relaciones de `Q_p` como filas dispersas: primero (V), luego (B).
- *Corresponde a:* Informe §3.1.
- *Qué comprobar:* Que `vRows`/`bRows` (sin etiqueta, justo encima) implementan (V) y (B).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 7 entradas de este lote»): `interiorRows`: todas las relaciones de `Q_p` como filas dispersas, (V) y luego (B). Alcance: solo qué dice cada definición o comentario sobre la presentación `Q_p` (no sobre `BC₂(D_p)`); contrastado el 2 dic 2026 con la fórmula evaluada para `p = 5, 7, 11, 13, 17, 19, 23, 29, 31` (`p = 5`: `[2,2]`; `p = 7`: `[2,2,4]`, que coinciden con las matrices de Julia certificadas de `D₅` y `D₇`) y con los axiomas de `dp5` y `dp31` (solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, los certificados de `certs/dp/`, que `Q_p` sea `BC₂(D_p)` (no probado), la fórmula para todo `p`, ni la presentación de origen (un informe teórico escrito por IA y sin revisar). ☐ dudas: ninguna registrada


**R146 · `interiorMat`** (Interior.lean) — [`SNFCert/DpCerts/Interior.lean:73`](../../../SNFCert/DpCerts/Interior.lean#L73) (declaración: línea 76) · tipo: definición  
- *En matemáticas:* Matriz de relaciones de `Q_p` (filas = relaciones, columnas = generadores).
- *Corresponde a:* Informe §3.1.
- *Qué comprobar:* Solo para `p` primo impar (para `N` compuesto la definición no implementa `gcd(a,b,N) = 1`).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 7 entradas de este lote»): `interiorMat`: la matriz de relaciones de `Q_p`, solo para `p` primo impar. Alcance: solo qué dice cada definición o comentario sobre la presentación `Q_p` (no sobre `BC₂(D_p)`); contrastado el 2 dic 2026 con la fórmula evaluada para `p = 5, 7, 11, 13, 17, 19, 23, 29, 31` (`p = 5`: `[2,2]`; `p = 7`: `[2,2,4]`, que coinciden con las matrices de Julia certificadas de `D₅` y `D₇`) y con los axiomas de `dp5` y `dp31` (solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, los certificados de `certs/dp/`, que `Q_p` sea `BC₂(D_p)` (no probado), la fórmula para todo `p`, ni la presentación de origen (un informe teórico escrito por IA y sin revisar). ☐ dudas: ninguna registrada


**R147 · `theorem52_mk`** (Thm52Conj.lean) — [`SNFCert/Roadmap/Thm52Conj.lean:232`](../../../SNFCert/Roadmap/Thm52Conj.lean#L232) (declaración: línea 236) · tipo: enunciado (teorema)  
- *En matemáticas:* `theorem52 [x] = [Ψ x]`: el isomorfismo del Teorema 5.2 es el inducido por `Ψ`.
- *Corresponde a:* Paper §5.4. Prueba: `rfl`.
- *Qué comprobar:* Que el lado izquierdo es la clase módulo `relBC true` y el derecho módulo `relBC false`. Depende de `Psi` (R130).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R130, R131, R147, R148 y las cinco filas»): `theorem52_mk`: `theorem52` manda la clase de `x` en `BC_n(G)` a la clase de `Ψ x` en `BC′_n(G)`. Alcance: solo qué afirma cada definición, teorema o herramienta (`Ψ` y `Φ` de §5.4, `theorem52` como el isomorfismo inducido por `Ψ` con inverso inducido por `Φ`, transferencia de isomorfismos del modelo al grupo abstracto, y las herramientas de orden, caracteres y tabla del grupo; axiomas de `theorem52`, `theorem52_mk`, `theorem52_symm_mk`, `abstract_of_model` y `BCModel_enum_independent` comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, que la `μ` de `Subgroup G` usada en `Phi` coincida con la del paper (la coincidencia sobre `[K,H]` no está formalizada en el proyecto), ni que `lexLt` sea un orden total (se supone). ☐ dudas: ninguna registrada


**R148 · `theorem52_symm_mk`** (Thm52Conj.lean) — [`SNFCert/Roadmap/Thm52Conj.lean:240`](../../../SNFCert/Roadmap/Thm52Conj.lean#L240) (declaración: línea 242) · tipo: enunciado (teorema)  
- *En matemáticas:* `theorem52⁻¹ [y] = [Φ y]`.
- *Corresponde a:* Paper §5.4. Prueba: `rfl`.
- *Qué comprobar:* Depende de `Phi` (R131).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R130, R131, R147, R148 y las cinco filas»): `theorem52_symm_mk`: el inverso de `theorem52` manda la clase de `y` en `BC′_n(G)` a la clase de `Φ y` en `BC_n(G)`. Alcance: solo qué afirma cada definición, teorema o herramienta (`Ψ` y `Φ` de §5.4, `theorem52` como el isomorfismo inducido por `Ψ` con inverso inducido por `Φ`, transferencia de isomorfismos del modelo al grupo abstracto, y las herramientas de orden, caracteres y tabla del grupo; axiomas de `theorem52`, `theorem52_mk`, `theorem52_symm_mk`, `abstract_of_model` y `BCModel_enum_independent` comprobados el 2 dic 2026: solo `propext`, `Classical.choice`, `Quot.sound`); no cubre las pruebas de Lean, que la `μ` de `Subgroup G` usada en `Phi` coincida con la del paper (la coincidencia sobre `[K,H]` no está formalizada en el proyecto), ni que `lexLt` sea un orden total (se supone). ☐ dudas: ninguna registrada


**R149 · `thm52_A5_iso_BCModel`** (Thm52CrossMore.lean) — [`SNFCert/Thm52CrossMore.lean:20`](../../../SNFCert/Thm52CrossMore.lean#L20) (declaración: línea 31) · tipo: enunciado (teorema)  
- *En matemáticas:* El conúcleo de la matriz 45×26 de Julia para `A₅` es isomorfo (como grupo abstracto) a `BCModel 2 a5E`.
- *Corresponde a:* Comparación Julia ↔ definición directa.
- *Qué comprobar:* Lo que **no** dice: que el isomorfismo sea `Ψ`/`Φ` (pasa por el destino común `(ℤ/2)³`).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 18 entradas de este lote»): `thm52_A5_iso_BCModel`: el conúcleo de la matriz de Julia 45×26 de `A₅` es isomorfo a `BCModel 2 a5E`. Alcance: solo qué afirma cada teorema (el conúcleo de la matriz de Julia es isomorfo a `BCModel` del mismo grupo, calculando ambos lados por separado; el isomorfismo NO es `Ψ`/`Φ`); no cubre las pruebas de Lean, los certificados de datos, ni que las tablas de `D₅` y `D₇` sean las diédricas (el kernel comprueba que son grupos de ese orden). Axiomas comprobados el 2 dic 2026. ☐ dudas: ninguna registrada


**R150 · `thm52_D5_iso_BCModel`** (Thm52CrossMore.lean) — [`SNFCert/Thm52CrossMore.lean:61`](../../../SNFCert/Thm52CrossMore.lean#L61) (declaración: línea 72) · tipo: enunciado (teorema)  
- *En matemáticas:* Lo mismo para el grupo diédrico de orden 10 (tabla `data/crossmore/D5.group`): matriz 26×16 de Julia frente a la 74×24 del modelo.
- *Corresponde a:* Comparación Julia ↔ definición directa.
- *Qué comprobar:* El núcleo comprueba que la tabla es un grupo, no **cuál** (orden 10 y recuentos coinciden con `D₅`).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 18 entradas de este lote»): `thm52_D5_iso_BCModel`: lo mismo para el diédrico de orden 10 (26×16 de Julia frente a 74×24 del modelo). Alcance: solo qué afirma cada teorema (el conúcleo de la matriz de Julia es isomorfo a `BCModel` del mismo grupo, calculando ambos lados por separado; el isomorfismo NO es `Ψ`/`Φ`); no cubre las pruebas de Lean, los certificados de datos, ni que las tablas de `D₅` y `D₇` sean las diédricas (el kernel comprueba que son grupos de ese orden). Axiomas comprobados el 2 dic 2026. ☐ dudas: ninguna registrada


**R151 · `thm52_D7_iso_BCModel`** (Thm52CrossMore.lean) — [`SNFCert/Thm52CrossMore.lean:79`](../../../SNFCert/Thm52CrossMore.lean#L79) (declaración: línea 82) · tipo: enunciado (teorema)  
- *En matemáticas:* Lo mismo para el diédrico de orden 14: 50×29 frente a 146×41, `(ℤ/2)² × ℤ/4`.
- *Corresponde a:* Comparación Julia ↔ definición directa.
- *Qué comprobar:* Mismas salvedades que R150.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo las 18 entradas de este lote»): `thm52_D7_iso_BCModel`: lo mismo para el diédrico de orden 14 (50×29 frente a 146×41), `(ℤ/2)² × ℤ/4`. Alcance: solo qué afirma cada teorema (el conúcleo de la matriz de Julia es isomorfo a `BCModel` del mismo grupo, calculando ambos lados por separado; el isomorfismo NO es `Ψ`/`Φ`); no cubre las pruebas de Lean, los certificados de datos, ni que las tablas de `D₅` y `D₇` sean las diédricas (el kernel comprueba que son grupos de ese orden). Axiomas comprobados el 2 dic 2026. ☐ dudas: ninguna registrada



### Añadidas el 22 nov 2026 (Lema 5.1, `Roadmap/Lemma51*.lean`)

**R152 · `BnOK`** (Lemma51Def.lean) — [`SNFCert/Roadmap/Lemma51Def.lean:26`](../../../SNFCert/Roadmap/Lemma51Def.lean#L26) · tipo: definición  
- *En matemáticas:* Una `n`-tupla (multiconjunto) `β` de caracteres de `H` (funciones `G → Circle` extendidas por 1; el «cero» es `1`) con `card β = n`, que generan `H^∨` en el sentido «ningún `x ≠ 1` de `H` es anulado por todas las entradas».
- *Corresponde a:* Paper §3 (`S_n(G)`: `n`-tuplas con ceros permitidos que generan `G^∨`; (O) está incorporada por usar `Multiset`).
- *Qué comprobar:* Que los ceros SÍ están permitidos (a diferencia de `Sym`, donde las entradas son no triviales) y que `card = n` exactamente; el criterio de generación es el de `Sym.gen` (dualidad de Pontryagin en `Roadmap/Pontryagin.lean`).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R152, R153, R157, R158, R159 y R160»): `BnOK`: multiconjunto de exactamente `n` caracteres de `H` (ceros permitidos) sin `x ≠ 1` anulado por todos (Lema 5.1). Alcance: solo la descripción matemática del enunciado; no cubre las pruebas de Lean, ni que `RelB` sea la lectura correcta de `B_n(H)` (decidido en R154; sigue abierta la comparación con las relaciones `k ≥ 3` de KPT), ni la identificación de las matrices por bloques de Julia con estos cocientes (L12), ni `n = 0`. ☐ dudas: ninguna registrada


**R153 · `BnGen`** (Lemma51Def.lean) — [`SNFCert/Roadmap/Lemma51Def.lean:33`](../../../SNFCert/Roadmap/Lemma51Def.lean#L33) · tipo: definición  
- *En matemáticas:* El tipo de las tuplas anteriores: los generadores de `S_n(H)`.
- *Corresponde a:* Paper §3.
- *Qué comprobar:* Nada nuevo sobre `BnOK`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R152, R153, R157, R158, R159 y R160»): `BnGen`: el tipo de esas tuplas, generadores de `S_n(H)` (Lema 5.1). Alcance: solo la descripción matemática del enunciado; no cubre las pruebas de Lean, ni que `RelB` sea la lectura correcta de `B_n(H)` (decidido en R154; sigue abierta la comparación con las relaciones `k ≥ 3` de KPT), ni la identificación de las matrices por bloques de Julia con estos cocientes (L12), ni `n = 0`. ☐ dudas: ninguna registrada


**R154 · `RelB`** (Lemma51Def.lean) — [`SNFCert/Roadmap/Lemma51Def.lean:39`](../../../SNFCert/Roadmap/Lemma51Def.lean#L39) · tipo: definición  
- *En matemáticas:* Relaciones **operativas** de `B_n(H)` para entradas NO nulas: (V) `(b,b',…)=0` si `b·b'=1`; (D) `(b,b,…)=(0,b,…)`; (B) `(b₁,b₂,…)=(b₁−b₂,b₂,…)+(b₁,b₂−b₁,…)` si `b₁≠b₂`.
- *Corresponde a:* Prueba del Lema 5.1 (paper p. 10: las tres «identidades en `B_n(H)` por definición») y `bn_quotient` de Julia (`BurnsideC.jl`). **No** es el (B) impreso en §3 del paper. Comprobado leyendo `bn_quotient` (líneas 440–483 de `BurnsideC.jl`, commit `055d1b5`): las relaciones coinciden una a una.
- *Qué comprobar:* **Decisión de lectura que te corresponde:** el (B) impreso, leído literalmente, da `β=2β` con dos ceros y `(b,b,…)=2(0,b,…)` (informe R4 E1, E2; pregunta 2 de `docs/paper_notes/06_questions_for_authors_EN.md`, sin respuesta). Aquí se usa la versión de la prueba del Lema 5.1.
- *Contraste con KPT [7] (22 nov 2026, leído de arXiv:1902.09894v2, §1 y Ejemplo 1):* KPT definen `B_n(G)` con tuplas que **admiten ceros** y la relación (B) «para todo `2 ≤ k ≤ n`», con la suma sobre `i` con `a_i ≠ a_{i'}` para `i' < i`. Para `k = 2`: si `a₁ = a₂ = a` queda `[a,a,…] = [a,0,…]` (mi (D)); si `a₁ ≠ a₂` y ambos no nulos, la identidad de dos términos (mi (B)); si uno es `0` (o `a₁ = a₂ = 0`), la identidad se reduce a `[−b,b,…] = 0` (mi (V)) o es trivial. Su Ejemplo 1 para `B₂` lista exactamente (S), (B) con `a₁ ≠ a₂` y `[a,a] = [a,0]`. Así `RelB` = subsistema `k = 2` de KPT (derivado a mano por Claude, no verificado en Lean). **Diferencia abierta:** KPT imponen también `k ≥ 3`; su Lema 8 («`k ≥ 3` se sigue de `k = 2`») está probado para `M_n` (conos), no para `B_n`, y ellos mismos dicen que para `n ≥ 3` el sistema de `B_n` está «muy sobredeterminado». El paper de TYZ (y Julia) usan solo el (B2) por pares, que es lo que formaliza `RelB`; no sé si `k ≥ 3` cambia el grupo para `B_n` (no lo comprobé).
- *Veredicto:* ☑ **aprobado por el estudiante, 22 nov 2026** (lectura operativa de `B_n(H)`, relaciones por pares como en TYZ y Julia) ☐ dudas: queda abierta la comparación con las relaciones `k ≥ 3` de KPT (arriba).
- *Nota posterior (2 dic 2026; no cambia la aprobación anterior):* después del veredicto de arriba cambió **únicamente la explicación documental** de `RelB` en el docstring de `Lemma51Def.lean` (mismo número de líneas; no cambiaron la definición `RelB`, `relB`, ni los teoremas). El docstring ya no dice que el (B) literal «contradice el Lema 5.1»: dice que el (B) con distinción de casos de los PDFs de 3 may 2022 y 15 ene 2024 (p. 5) equivale, por argumento manual y no teorema de Lean, a estas relaciones, y que la fórmula única de arXiv v1 da otro grupo para `C₃`, `n = 2` (`paper/writeup_merged.tex`, `scripts/bn_variants_check.py`). Se conserva tal cual la aprobación del 22 nov 2026 (lectura operativa de `B_n(H)`); la explicación nueva se registra aparte en la línea siguiente.
- *Veredicto sobre la explicación documental (registrado aparte; no sustituye ni modifica el del 22 nov):* ☑ **aprobada por el estudiante, 2 dic 2026** («Sí, apruebo; me apoyo en tu lectura»). **Alcance:** la descripción, en el docstring de `RelB` y en el apartado «Relation to the printed (B)» del informe, de (1) lo que imprimen sobre (B) arXiv v1 §3 y los PDFs de 3 may 2022 y 15 ene 2024 (p. 5), (2) la equivalencia manual entre la (B) con distinción de casos y `RelB`, y (3) el ejemplo `C₃`, `n = 2` (`ℤ ⊕ ℤ/2` con la fórmula única de v1, `ℤ` con la de casos). **Base:** el estudiante **no leyó por sí mismo** los textos impresos: se apoya en la lectura de Claude (PDFs: pp. 1–8 del de Tschinkel y pp. 1–2 y 5–8 del de Zhang, leídos el 2 dic 2026; v1: HTML leído mediante un agente de lectura web, no literalmente por Claude). Sí explicó con sus palabras el origen del factor 2 en la tupla `(1,1)` y resolvió el caso `(1,0)` en `C₃` (da `V`). **No cubre** las pruebas de Lean, ni afirma que el texto impreso sea la intención de los autores; la equivalencia y el ejemplo son un argumento manual y un cálculo en Python (`scripts/bn_variants_check.py`), no teoremas de Lean.


**R155 · `relCHY`** (Lemma51Def.lean) — [`SNFCert/Roadmap/Lemma51Def.lean:61`](../../../SNFCert/Roadmap/Lemma51Def.lean#L61) · tipo: definición  
- *En matemáticas:* `(C_{(H,Y)})`: `β − β^g` para `β ∈ S_n(H)` y `g` con `gHg⁻¹=H`, `gYg⁻¹=Y`.
- *Corresponde a:* Paper §5, `(C_{(H,Y)})`.
- *Qué comprobar:* Que `g` recorre exactamente `N_G(H) ∩ N_G(Y)` y que `β^g = β.map (cF g)` es la misma conjugación que `Sym.conj` (R121).
- *Veredicto:* ☑ **aprobado por el estudiante, 22 nov 2026** ☐ dudas: ninguna


**R156 · `BnQuot`** (Lemma51Def.lean) — [`SNFCert/Roadmap/Lemma51Def.lean:67`](../../../SNFCert/Roadmap/Lemma51Def.lean#L67) · tipo: definición  
- *En matemáticas:* `B_n(H)/(C_{(H,Y)}) = (BnFree H n) ⧸ (relB ⊔ relCHY)`.
- *Corresponde a:* Paper (5.3), lado derecho.
- *Qué comprobar:* Que el cociente es por la suma de `RelB` y `(C_{(H,Y)})`, sin nada más.
- *Veredicto:* ☑ **aprobado por el estudiante, 22 nov 2026** ☐ dudas: ninguna


**R157 · `Blk`** (Lemma51.lean) — [`SNFCert/Roadmap/Lemma51.lean:22`](../../../SNFCert/Roadmap/Lemma51.lean#L22) · tipo: definición  
- *En matemáticas:* El sumando de la clase `i` en `BCprime_decomp`: grupo libre sobre los símbolos de la clase módulo las relaciones de `BC′` que caen en ella.
- *Corresponde a:* Paper (5.2), `B_n([H,Y])`.
- *Qué comprobar:* Que coincide con el sumando de `BCprime_decomp` (R7): es una abreviatura del tipo que ya aparece ahí.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R152, R153, R157, R158, R159 y R160»): `Blk n i`: el sumando de la clase `i` en `BCprime_decomp` (símbolos de la clase módulo las relaciones de `BC′`) (Lema 5.1). Alcance: solo la descripción matemática del enunciado; no cubre las pruebas de Lean, ni que `RelB` sea la lectura correcta de `B_n(H)` (decidido en R154; sigue abierta la comparación con las relaciones `k ≥ 3` de KPT), ni la identificación de las matrices por bloques de Julia con estos cocientes (L12), ni `n = 0`. ☐ dudas: ninguna registrada


**R158 · `lemma51`** (Lemma51.lean) — [`SNFCert/Roadmap/Lemma51.lean:248`](../../../SNFCert/Roadmap/Lemma51.lean#L248) · tipo: enunciado (teorema)  
- *En matemáticas:* Para `H ≤ Y ≤ C_G(H)`, `H ≠ 1`: `Blk n [H,Y] ≃ₗ[ℤ] B_n(H)/(C_{(H,Y)})`. La ida es (5.4) (conjugar a `(H,Y)` y rellenar con ceros), la vuelta quita los ceros.
- *Corresponde a:* Paper, Lema 5.1.
- *Qué comprobar:* `H ≠ ⊥` es hipótesis necesaria (si no, la tupla de ceros sobreviviría); depende de R154 (qué es `B_n(H)`). Axiomas: solo `propext`, `Classical.choice`, `Quot.sound`.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R152, R153, R157, R158, R159 y R160»): `lemma51`: para `H ≤ Y ≤ C_G(H)`, `H ≠ 1`, `Blk n [H,Y] ≃ B_n(H)/(C_{(H,Y)})` (Lema 5.1). Alcance: solo la descripción matemática del enunciado; no cubre las pruebas de Lean, ni que `RelB` sea la lectura correcta de `B_n(H)` (decidido en R154; sigue abierta la comparación con las relaciones `k ≥ 3` de KPT), ni la identificación de las matrices por bloques de Julia con estos cocientes (L12), ni `n = 0`. ☐ dudas: ninguna registrada


**R159 · `BCprime_strong`** (Lemma51Assembly.lean) — [`SNFCert/Roadmap/Lemma51Assembly.lean:81`](../../../SNFCert/Roadmap/Lemma51Assembly.lean#L81) · tipo: enunciado (teorema)  
- *En matemáticas:* `BC′_n(G) ≃ ∏_{[H,Y]} B_n(H)/(C_{(H,Y)})` sobre las clases con algún símbolo, con representante `Quot.out`.
- *Corresponde a:* Paper (5.2)+(5.3).
- *Qué comprobar:* Que el producto es sobre clases con símbolos (las demás tienen bloque 0 y `B_n(1)` no sería 0).
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R152, R153, R157, R158, R159 y R160»): `BCprime_strong`: `BC′_n(G) ≃ ∏_{[H,Y]} B_n(H)/(C_{(H,Y)})` sobre las clases con algún símbolo (Lema 5.1). Alcance: solo la descripción matemática del enunciado; no cubre las pruebas de Lean, ni que `RelB` sea la lectura correcta de `B_n(H)` (decidido en R154; sigue abierta la comparación con las relaciones `k ≥ 3` de KPT), ni la identificación de las matrices por bloques de Julia con estos cocientes (L12), ni `n = 0`. ☐ dudas: ninguna registrada


**R160 · `BC_strong`** (Lemma51Assembly.lean) — [`SNFCert/Roadmap/Lemma51Assembly.lean:92`](../../../SNFCert/Roadmap/Lemma51Assembly.lean#L92) · tipo: enunciado (teorema)  
- *En matemáticas:* `BC_n(G) ≃ ∏_{[H,Y]} B_n(H)/(C_{(H,Y)})`: `theorem52` seguido de `BCprime_strong`.
- *Corresponde a:* Paper, Teorema 5.2 + (5.2) + Lema 5.1.
- *Qué comprobar:* Depende de R7 (`theorem52`, ya en el packet) y de R154.
- *Veredicto:* ☑ **aprobado por el estudiante, 2 dic 2026** («Sí, apruebo R152, R153, R157, R158, R159 y R160»): `BC_strong`: `BC_n(G) ≃ ∏_{[H,Y]} B_n(H)/(C_{(H,Y)})`, `theorem52` seguido de `BCprime_strong` (Lema 5.1). Alcance: solo la descripción matemática del enunciado; no cubre las pruebas de Lean, ni que `RelB` sea la lectura correcta de `B_n(H)` (decidido en R154; sigue abierta la comparación con las relaciones `k ≥ 3` de KPT), ni la identificación de las matrices por bloques de Julia con estos cocientes (L12), ni `n = 0`. ☐ dudas: ninguna registrada


## 6. Preguntas para los autores / el profesor donde el paper es ambiguo

Reutiliza `docs/paper_notes/06_questions_for_authors_EN.md` (numeración «N» = esa lista). Aquí solo las que afectan a **lo que debes revisar** (orden de prioridad para este paquete).

**Sobre la definición (afectan directamente a `relB2`, `relV`, `symbols`):**

1. **(4.2), `H̄`.** El paper escribe `H̄ := ker(⟨b₁ − b₂⟩)`. ¿Es el subgrupo de `H` donde se anula el carácter `b₁ − b₂` (equivalentemente, donde se anula todo `⟨b₁−b₂⟩`)? (Lectura del modelo; R009, R099.) *Nueva; no está en la lista N.*
2. **(4.2), qué pares.** ¿La relación (B2) vale para **cualquier** par de posiciones de `β` (vía (O)) o solo para las dos primeras con alguna normalización? (R029: todos los pares `i<j`.) *Nueva.*
3. **(4.2), condición lateral.** «`b_i ∈ ⟨b₁ − b₂⟩` para algún `i`»: ¿el `i` recorre también `1` y `2`? ¿Es la condición equivalente a «`β|_{H̄}` tiene una entrada nula»? (Lema B de nuestras notas.) *Nueva.*
4. **(4.2), `Y` en `Θ₂`.** `Θ₂ = (H̄, Y, β̄)`: ¿se conserva el mismo `Y` (como asumimos) y es legal porque `H̄ ≤ H ≤ Y ≤ Z_G(H) ≤ Z_G(H̄)`? *Nueva.*
5. **(V) y orden 2 (N6).** ¿«`b₁ + b₂ = 0` para algunos caracteres `b₁, b₂` de `β`» significa dos **posiciones** (como lee el modelo: `i<j`, de modo que un `b` de orden 2 repetido se anula) o dos valores distintos? ¿Qué pasa cuando `r = n` y no se puede alargar `β` repitiendo el carácter? (R011, R028, R115.)
6. **(4.3) (N8).** ¿Es (4.3) —anulación por sumas parciales, tomada de otro artículo— consecuencia de (V)+(B2) con prueba autocontenida? El modelo **no** la impone (R030).
7. **Definición de `B_n(G)` (N2).** (B) impreso con ceros permitidos daría `β = 2β` si `b₁ = b₂ = 0`; ¿la definición operativa es la de la prueba del Lema 5.1? (Afecta al §5 y a `theorem52`, R7.)
8. **`n = 0`.** El paper fija `SC₀(G) := ℤ`; el modelo solo cubre `n ≥ 1` (`BCModel 0 E` es trivial). ¿Se espera que `BC₀(G) = ℤ` sea parte de los enunciados? (R049, R067.) *Nueva (viene de la auditoría GPT).*
9. **(C) para todo `g`.** ¿Se impone (C) para todos los elementos de `G` (como el modelo) o basta con generadores (como el código Julia)? El retículo debería ser el mismo; ¿lo confirman? (R027.) *Nueva.*
10. **Símbolo del §6.5 (N3).** `(C₃, C₂×C₃, (1,2))` se anula por (V) con `H = C₃`; ¿qué símbolo se quiso decir? (No afecta al modelo, afecta a la lectura de (V).)
11. **Código (N11).** ¿Hay una implementación independiente (Magma/Sage/GAP) para comparar `BC_n(G)` con la nuestra? Es la mejor evidencia externa posible para `relB2`.

**Para el profesor** (decisiones tuyas, no de los autores): (a) ¿basta con la lectura *humana* de los enunciados R7 + bridge, o quiere una segunda lectura por otra persona? (b) ¿Se acepta `Circle`-valued characters + `Subgroup G` de Mathlib como «la» definición abstracta (spec D1), y `GroupEnum` como interfaz? (c) ¿Cómo quiere que se presente la incertidumbre de `n = 0` y de que los grupos leídos de archivo (`#bc_cert`) no se contrastan con el grupo «pretendido»? (d) ¿Cuenta como «statement mío» el enunciado de `bridge_general`, que no escribí yo, o solo las definiciones `REVIEW`? (e) ¿Qué subconjunto de las 134 líneas espera que pueda defender oralmente? (Sugerencia de este paquete: M1–M10.)

*Preguntas de la lista N que NO afectan a la revisión de enunciados* (Conjetura 4.2, fórmulas de `D_p`, tablas de valores, anillo): ver `06_questions_for_authors_EN.md` ítems 1, 4, 5, 7, 9, 10.


## 7. Índice de cobertura (cada línea con `REVIEW` ↔ una entrada)

Reproduce el recuento con el comando de la sección 1; `python3 scripts/review_packet_check.py` comprueba que **cada** una de estas líneas figura en este documento como `archivo:línea` y que sigue conteniendo `REVIEW`.

| id | archivo:línea(s) | nombre | tipo | dónde |
|---|---|---|---|---|
| R001 | `SNFCert/BC/Char.lean:22` | `Chr.val` | definición | §4 M5 |
| R002 | `SNFCert/BC/Char.lean:74` | `isHom` | definición | §4 M5 |
| R003 | `SNFCert/BC/Char.lean:81` | `chars` | definición | §4 M5 |
| R004 | `SNFCert/BC/Declarative.lean:46` | `conj` | definición | §5 Declarative.lean |
| R005 | `SNFCert/BC/Declarative.lean:51` | `dropAt` | definición | §5 Declarative.lean |
| R006 | `SNFCert/BC/Declarative.lean:54` | `diff` | definición | §5 Declarative.lean |
| R007 | `SNFCert/BC/Declarative.lean:57` | `setAt` | definición | §5 Declarative.lean |
| R008 | `SNFCert/BC/Declarative.lean:61` | `restrict` | definición | §5 Declarative.lean |
| R009 | `SNFCert/BC/Declarative.lean:68` | `kernelOf` | definición | §5 Declarative.lean |
| R010 | `SNFCert/BC/Declarative.lean:91` | `declC` | definición | §5 Declarative.lean |
| R011 | `SNFCert/BC/Declarative.lean:96` | `declV` | definición | §5 Declarative.lean |
| R012 | `SNFCert/BC/Declarative.lean:102` | `declB2eq` | definición | §5 Declarative.lean |
| R013 | `SNFCert/BC/Declarative.lean:108` | `declB2a` | definición | §5 Declarative.lean |
| R014 | `SNFCert/BC/Declarative.lean:117` | `declB2b` | definición | §5 Declarative.lean |
| R015 | `SNFCert/BC/Declarative.lean:126` | `declRels` | definición | §5 Declarative.lean |
| R016 | `SNFCert/BC/Group.lean:59` | `GroupEnum` | definición | §4 M5 |
| R017 | `SNFCert/BC/Group.lean:75` | `GroupEnum.tab` | definición | §4 M5 |
| R018 | `SNFCert/BC/Group.lean:105` | `exponent` | definición | §4 M5 |
| R019 | `SNFCert/BC/Group.lean:150` | `subgroups` | definición | §4 M5 |
| R020 | `SNFCert/BC/Group.lean:165` | `isAbelian` | definición | §4 M5 |
| R021 | `SNFCert/BC/Group.lean:169` | `cent` | definición | §4 M5 |
| R022 | `SNFCert/BC/Group.lean:173` | `ysOf` | definición | §4 M5 |
| R023 | `SNFCert/BC/Model.lean:21` | `Sym` | definición | §4 M1 |
| R024 | `SNFCert/BC/Model.lean:54` | `generates` | definición | §4 M1 |
| R025 | `SNFCert/BC/Model.lean:59` | `symbolsOfH` | definición | §4 M1 |
| R026 | `SNFCert/BC/Model.lean:68` | `symbols` | definición | §4 M1 |
| R027 | `SNFCert/BC/Model.lean:86` | `relC` | definición | §4 M2 |
| R028 | `SNFCert/BC/Model.lean:96` | `relV` | definición | §4 M2 |
| R029 | `SNFCert/BC/Model.lean:104` | `relB2` | definición | §4 M3 |
| R030 | `SNFCert/BC/Model.lean:137` | `relationRows` | definición | §4 M4 |
| R031 | `SNFCert/BC/Model.lean:147` | `BCModel` | definición | §4 M4 |
| R032 | `SNFCert/BC/SymbolFacts.lean:449` | `declB2aP` | definición | §5 SymbolFacts.lean |
| R033 | `SNFCert/BC/SymbolFacts.lean:458` | `declB2bP` | definición | §5 SymbolFacts.lean |
| R034 | `SNFCert/BC/SymbolFacts.lean:467` | `declRelsP` | definición | §5 SymbolFacts.lean |
| R035 | `SNFCert/Cert/Cmd.lean:356` | `snfCertCmd` | comando | §4 M12 |
| R036 | `SNFCert/Cert/Lemmas.lean:26` | `sparse_group` | enunciado (teorema) | §5 Lemmas.lean |
| R037 | `SNFCert/Cert/Lemmas.lean:46` | `dense_group` | enunciado (teorema) | §5 Lemmas.lean |
| R038 | `SNFCert/Cert/Target.lean:34` | `SmithDiag` | definición | §5 Target.lean |
| R039 | `SNFCert/Cert/Target.lean:61` | `strictify` | enunciado (teorema) | §5 Target.lean |
| R040 | `SNFCert/Cert/Target.lean:71` | `sparse_group_target` | enunciado (teorema) | §4 M12 |
| R041 | `SNFCert/Cert/Target.lean:89` | `dense_group_target` | enunciado (teorema) | §4 M12 |
| R042 | `SNFCert/Cert/Target.lean:105` | `sparse_group_list` | enunciado (teorema) | §4 M12 |
| R043 | `SNFCert/Cert/Target.lean:121` | `dense_group_list` | enunciado (teorema) | §4 M12 |
| R044 | `SNFCert/Lib/BCAuto.lean:241` | `bcAutoCmd` | comando | §5 BCAuto.lean |
| R045 | `SNFCert/Lib/BCCert.lean:45` | `bc_table_dense` | enunciado (teorema) | §4 M13 |
| R046 | `SNFCert/Lib/BCCert.lean:61` | `bc_table_sparse` | enunciado (teorema) | §4 M13 |
| R047 | `SNFCert/Lib/BCCert.lean:275`, `SNFCert/Lib/BCCert.lean:282` | `bcCertCmd` | comando | §4 M13 |
| R048 | `SNFCert/Lib/BCGeneric.lean:21` | `(comentario de módulo)` | solo menciona REVIEW | §5 BCGeneric.lean |
| R049 | `SNFCert/Lib/BCGeneric.lean:31` | `bc_of_check` | enunciado (teorema) | §4 M13 |
| R050 | `SNFCert/Lib/BCGeneric.lean:178` | `bc_of_table_data` | enunciado (teorema) | §4 M13 |
| R051 | `SNFCert/Lib/GroupTab.lean:29` | `FinGroupTable` | definición | §4 M14 |
| R052 | `SNFCert/Lib/GroupTab.lean:107` | `IsGroupTab` | definición | §4 M14 |
| R053 | `SNFCert/Lib/GroupTab.lean:240` | `instance Decidable T.IsGroupTab` | definición | §5 GroupTab.lean |
| R054 | `SNFCert/Lib/GroupTab.lean:246` | `Carrier` | definición | §4 M14 |
| R055 | `SNFCert/Lib/GroupTab.lean:274` | `instance instGroup` | definición | §4 M14 |
| R056 | `SNFCert/Lib/GroupTab.lean:284` | `enum` | definición | §4 M14 |
| R057 | `SNFCert/Modular/Action.lean:68` | `actionEquiv` | enunciado (teorema) | §5 Action.lean |
| R058 | `SNFCert/Modular/Chain.lean:38` | `chainSub` | definición | §5 Chain.lean |
| R059 | `SNFCert/Modular/Data/IrrP3R2N2L3.lean:196` | `sym2` | definición | §5 IrrP3R2N2L3.lean |
| R060 | `SNFCert/Modular/Norton.lean:44` | `norton` | enunciado (teorema) | §5 Norton.lean |
| R061 | `SNFCert/Modular/NortonChain.lean:74` | `chain_step_maximal` | enunciado (teorema) | §5 NortonChain.lean |
| R062 | `SNFCert/Modular/NortonMat.lean:182` | `norton_mat` | enunciado (teorema) | §5 NortonMat.lean |
| R063 | `SNFCert/Modular/NortonMat.lean:276` | `subBlock` | definición | §5 NortonMat.lean |
| R064 | `SNFCert/Modular/NortonMat.lean:283` | `irreducible_transport` | enunciado (teorema) | §5 NortonMat.lean |
| R065 | `SNFCert/Modular/Reduction.lean:49` | `reductionEquiv` | definición | §5 Reduction.lean |
| R066 | `SNFCert/Roadmap/BridgeGeneral.lean:34` | `abstractEquivGeneral` | puente modelo↔R7 | §4 M10 |
| R067 | `SNFCert/Roadmap/BridgeGeneral.lean:44` | `bridge_general` | puente modelo↔R7 | §4 M10 |
| R068 | `SNFCert/Roadmap/BridgeGeneral.lean:57` | `bridge_general_prime` | puente modelo↔R7 | §4 M10 |
| R069 | `SNFCert/Roadmap/BridgeS3.lean:33` | `Hidx` | definición | §5 BridgeS3.lean |
| R070 | `SNFCert/Roadmap/BridgeS3.lean:113` | `chrTab` | definición | §5 BridgeS3.lean |
| R071 | `SNFCert/Roadmap/BridgeS3.lean:120` | `val` | definición | §5 BridgeS3.lean |
| R072 | `SNFCert/Roadmap/BridgeS3.lean:167` | `mmL` | definición | §5 BridgeS3.lean |
| R073 | `SNFCert/Roadmap/BridgeS3.lean:185` | `φ` | definición | §5 BridgeS3.lean |
| R074 | `SNFCert/Roadmap/BridgeS3.lean:364` | `fe` | definición | §5 BridgeS3.lean |
| R075 | `SNFCert/Roadmap/BridgeS3.lean:678` | `map_relBC_eq` | puente modelo↔R7 | §5 BridgeS3.lean |
| R076 | `SNFCert/Roadmap/BridgeS3.lean:736` | `BC2_S3_abstract` | enunciado (teorema) | §5 BridgeS3.lean |
| R077 | `SNFCert/Roadmap/BridgeS3.lean:747` | `BCprime2_S3_abstract` | enunciado (teorema) | §5 BridgeS3.lean |
| R078 | `SNFCert/Roadmap/CharBridge.lean:24` | `(comentario de módulo)` | solo menciona REVIEW | §5 CharBridge.lean |
| R079 | `SNFCert/Roadmap/CharBridge.lean:34` | `zeta` | definición | §4 M15 |
| R080 | `SNFCert/Roadmap/CharBridge.lean:652` | `IsListOf` | definición | §4 M15 |
| R081 | `SNFCert/Roadmap/CharBridge.lean:709` | `toCircle` | definición | §4 M15 |
| R082 | `SNFCert/Roadmap/CharBridge.lean:733` | `toCircle_isChr` | puente modelo↔R7 | §5 CharBridge.lean |
| R083 | `SNFCert/Roadmap/CharBridge.lean:752` | `toCircle_injective` | puente modelo↔R7 | §5 CharBridge.lean |
| R084 | `SNFCert/Roadmap/CharBridge.lean:783` | `toCircle_surjective` | puente modelo↔R7 | §4 M15 |
| R085 | `SNFCert/Roadmap/CharBridge.lean:854` | `extHom` | definición | §5 CharBridge.lean |
| R086 | `SNFCert/Roadmap/CharBridge.lean:889` | `card_chars_eq_natCard` | enunciado (teorema) | §5 CharBridge.lean |
| R087 | `SNFCert/Roadmap/CharBridge.lean:936` | `card_chars_eq_length` | enunciado (teorema) | §5 CharBridge.lean |
| R088 | `SNFCert/Roadmap/CharBridge.lean:976` | `chars_bridge` | puente modelo↔R7 | §4 M15 |
| R089 | `SNFCert/Roadmap/Mobius.lean:30` | `(comentario de módulo)` | solo menciona REVIEW | §5 Mobius.lean |
| R090 | `SNFCert/Roadmap/Pontryagin.lean:143` | `charSet` | definición | §5 Pontryagin.lean |
| R091 | `SNFCert/Roadmap/Pontryagin.lean:152` | `gen_iff_closure_eq_top` | enunciado (teorema) | §5 Pontryagin.lean |
| R092 | `SNFCert/Roadmap/RelBridge.lean:45` | `colFin` | definición | §5 RelBridge.lean |
| R093 | `SNFCert/Roadmap/RelBridge.lean:66` | `colEquiv` | puente modelo↔R7 | §4 M8 |
| R094 | `SNFCert/Roadmap/RelBridgeAssembly.lean:27` | `rawRows` | definición | §5 RelBridgeAssembly.lean |
| R095 | `SNFCert/Roadmap/RelBridgeAssembly.lean:195` | `map_relBC_eq_rowLattice` | puente modelo↔R7 | §4 M10 |
| R096 | `SNFCert/Roadmap/RelBridgeAssembly.lean:203` | `map_relBC_eq_rowSpan` | puente modelo↔R7 | §4 M10 |
| R097 | `SNFCert/Roadmap/RelBridgeB2.lean:48` | `toCircle_cneg` | puente modelo↔R7 | §4 M9 |
| R098 | `SNFCert/Roadmap/RelBridgeB2.lean:56` | `toCircle_csub` | puente modelo↔R7 | §4 M9 |
| R099 | `SNFCert/Roadmap/RelBridgeB2.lean:128` | `eqSub` | definición | §4 M9 |
| R100 | `SNFCert/Roadmap/RelBridgeB2.lean:145` | `exists_B2Ctx` | enunciado (teorema) | §4 M9 |
| R101 | `SNFCert/Roadmap/RelBridgeB2.lean:208` | `exists_eqSym` | enunciado (teorema) | §5 RelBridgeB2.lean |
| R102 | `SNFCert/Roadmap/RelBridgeB2b.lean:29` | `b2s1` | definición | §4 M9 |
| R103 | `SNFCert/Roadmap/RelBridgeB2b.lean:33` | `b2s2` | definición | §4 M9 |
| R104 | `SNFCert/Roadmap/RelBridgeB2b.lean:51` | `mem_relB2` | puente modelo↔R7 | §4 M9 |
| R105 | `SNFCert/Roadmap/RelBridgeB2b.lean:254` | `B2_model_to_abs` | puente modelo↔R7 | §4 M9 |
| R106 | `SNFCert/Roadmap/RelBridgeB2b.lean:270` | `B2_abs_to_model` | puente modelo↔R7 | §4 M9 |
| R107 | `SNFCert/Roadmap/RelBridgeB2b.lean:390` | `eq_model_to_abs` | puente modelo↔R7 | §5 RelBridgeB2b.lean |
| R108 | `SNFCert/Roadmap/RelBridgeB2b.lean:402` | `eq_abs_to_model` | puente modelo↔R7 | §5 RelBridgeB2b.lean |
| R109 | `SNFCert/Roadmap/RelBridgeC.lean:34` | `isListOf_conjSub` | puente modelo↔R7 | §5 RelBridgeC.lean |
| R110 | `SNFCert/Roadmap/RelBridgeC.lean:81` | `tc_conjChr` | puente modelo↔R7 | §5 RelBridgeC.lean |
| R111 | `SNFCert/Roadmap/RelBridgeOrd.lean:42` | `B2_abs_to_model_ord` | puente modelo↔R7 | §4 M9 |
| R112 | `SNFCert/Roadmap/RelBridgeTheta.lean:52` | `kerChr` | definición | §4 M9 |
| R113 | `SNFCert/Roadmap/RelBridgeTheta.lean:101` | `tc_restrictChr` | puente modelo↔R7 | §4 M9 |
| R114 | `SNFCert/Roadmap/RelBridgeTheta.lean:255` | `restrictSym` | definición | §4 M9 |
| R115 | `SNFCert/Roadmap/RelBridgeV.lean:203` | `relV_ne_nil_iff` | puente modelo↔R7 | §5 RelBridgeV.lean |
| R116 | `SNFCert/Roadmap/RelBridgeV.lean:235` | `V_model_to_abs` | puente modelo↔R7 | §5 RelBridgeV.lean |
| R117 | `SNFCert/Roadmap/RelBridgeV.lean:252` | `V_abs_to_model` | puente modelo↔R7 | §5 RelBridgeV.lean |
| R118 | `SNFCert/Roadmap/SubgroupBridge.lean:666` | `subgroups_complete` | enunciado (teorema) | §4 M15 |
| R119 | `SNFCert/Roadmap/SymBridge2.lean:24` | `Rel` | puente modelo↔R7 | §4 M8 |
| R120 | `SNFCert/Roadmap/SymBridge2.lean:206` | `symOfModel` | puente modelo↔R7 | §4 M8 |
| R121 | `SNFCert/Roadmap/Thm52Conj.lean:66` | `Sym.conj` | definición | §4 M7 |
| R122 | `SNFCert/Roadmap/Thm52Conj.lean:133` | `relC` | definición | §4 M7 |
| R123 | `SNFCert/Roadmap/Thm52Conj.lean:137` | `relBC` | definición | §4 M7 |
| R124 | `SNFCert/Roadmap/Thm52Rel.lean:31` | `theta` | definición | §4 M7 |
| R125 | `SNFCert/Roadmap/Thm52Rel.lean:38` | `B2Ctx` | definición | §4 M7 |
| R126 | `SNFCert/Roadmap/Thm52Rel.lean:52` | `Rel` | definición | §4 M7 |
| R127 | `SNFCert/Roadmap/Thm52Sym.lean:30` | `IsChr` | definición | §4 M6 |
| R128 | `SNFCert/Roadmap/Thm52Sym.lean:85` | `Sym` | definición | §4 M6 |
| R129 | `SNFCert/Roadmap/Thm52Sym.lean:118` | `Sym.restr` | definición | §4 M6 |
| R130 | `SNFCert/Roadmap/Thm52Sym.lean:200` | `Psi` | definición | §5 Thm52Sym.lean |
| R131 | `SNFCert/Roadmap/Thm52Sym.lean:204` | `Phi` | definición | §5 Thm52Sym.lean |
| R132 | `SNFCert/Sparse/Defs.lean:38` | `SparseMat.toMat` | definición | §4 M11 |
| R133 | `SNFCert/Sparse/Soundness.lean:303` | `SparseCertificate` | definición | §4 M11 |
| R134 | `SNFCert/AbstractExamples.lean:22` | `BC2_S4_abstract` | enunciado (teorema) | §5 añadidas 11 nov |
| R135 | `SNFCert/AbstractExamples.lean:29` | `BCprime2_S4_abstract` | enunciado (teorema) | §5 añadidas 11 nov |
| R136 | `SNFCert/AbstractExamples.lean:35` | `BC2_C2S3_abstract` | enunciado (teorema) | §5 añadidas 11 nov |
| R137 | `SNFCert/AbstractExamples.lean:43` | `BCprime2_C2S3_abstract` | enunciado (teorema) | §5 añadidas 11 nov |
| R138 | `SNFCert/AbstractExamples.lean:50` | `BC2_A5_abstract` | enunciado (teorema) | §5 añadidas 11 nov |
| R139 | `SNFCert/AbstractExamples.lean:57` | `BCprime2_A5_abstract` | enunciado (teorema) | §5 añadidas 11 nov |
| R140 | `SNFCert/DpCerts/Certs.lean:12` | (comentario de módulo de `Certs.lean`) | solo menciona REVIEW | §5 añadidas 11 nov |
| R141 | `SNFCert/DpCerts/Formula.lean:10` | `predRank` | definición | §5 añadidas 11 nov |
| R142 | `SNFCert/DpCerts/Formula.lean:15` | `predTors` | definición | §5 añadidas 11 nov |
| R143 | `SNFCert/DpCerts/Formula.lean:24` | `FormulaStatement` | definición | §5 añadidas 11 nov |
| R144 | `SNFCert/DpCerts/Interior.lean:7`, `SNFCert/DpCerts/Interior.lean:8` | (comentario de módulo de `Interior.lean`) | solo menciona REVIEW | §5 añadidas 11 nov |
| R145 | `SNFCert/DpCerts/Interior.lean:63` | `interiorRows` | definición | §5 añadidas 11 nov |
| R146 | `SNFCert/DpCerts/Interior.lean:73` | `interiorMat` | definición | §5 añadidas 11 nov |
| R147 | `SNFCert/Roadmap/Thm52Conj.lean:232` | `theorem52_mk` | enunciado (teorema) | §5 añadidas 11 nov |
| R148 | `SNFCert/Roadmap/Thm52Conj.lean:240` | `theorem52_symm_mk` | enunciado (teorema) | §5 añadidas 11 nov |
| R149 | `SNFCert/Thm52CrossMore.lean:20` | `thm52_A5_iso_BCModel` | enunciado (teorema) | §5 añadidas 11 nov |
| R150 | `SNFCert/Thm52CrossMore.lean:61` | `thm52_D5_iso_BCModel` | enunciado (teorema) | §5 añadidas 11 nov |
| R151 | `SNFCert/Thm52CrossMore.lean:79` | `thm52_D7_iso_BCModel` | enunciado (teorema) | §5 añadidas 11 nov |
| R152 | `SNFCert/Roadmap/Lemma51Def.lean:26` | `BnOK` | definición | §5 añadidas 22 nov |
| R153 | `SNFCert/Roadmap/Lemma51Def.lean:33` | `BnGen` | definición | §5 añadidas 22 nov |
| R154 | `SNFCert/Roadmap/Lemma51Def.lean:39` | `RelB` | definición | §5 añadidas 22 nov |
| R155 | `SNFCert/Roadmap/Lemma51Def.lean:61` | `relCHY` | definición | §5 añadidas 22 nov |
| R156 | `SNFCert/Roadmap/Lemma51Def.lean:67` | `BnQuot` | definición | §5 añadidas 22 nov |
| R157 | `SNFCert/Roadmap/Lemma51.lean:22` | `Blk` | definición | §5 añadidas 22 nov |
| R158 | `SNFCert/Roadmap/Lemma51.lean:248` | `lemma51` | enunciado (teorema) | §5 añadidas 22 nov |
| R159 | `SNFCert/Roadmap/Lemma51Assembly.lean:81` | `BCprime_strong` | enunciado (teorema) | §5 añadidas 22 nov |
| R160 | `SNFCert/Roadmap/Lemma51Assembly.lean:92` | `BC_strong` | enunciado (teorema) | §5 añadidas 22 nov |

## 8. Límites de este paquete (honestidad)

* **No es una revisión matemática.** Las columnas «En matemáticas» y «Corresponde a» son mi paráfrasis (LEÍDO), no una verificación. Un error mío en ellas es posible: confía en el código y en el paper, no en mi resumen, y corrígeme.
* **El paper se leyó en el PDF de arXiv (pp. 4–6) y en las notas**; los pasajes de §5–§6 (Ψ, Φ, Teorema 5.2, ejemplos) los cité desde `docs/paper_notes/02_el_paper.md`, no re-leídos en el PDF hoy.
* **Actualización del 11 nov 2026:** se corrigieron nueve números de línea que se habían movido (`BC/Group.lean`, `BC/SymbolFacts.lean`) y se añadieron R134–R151. Las entradas R001–R133 no se releyeron; solo se comprobó, con el script, que sus líneas siguen conteniendo `REVIEW`. Desde esta fecha `scripts/ci.sh` ejecuta el comprobador.
* **No se corrió Lean** (ni `lake build`, ni `#eval`, ni `#print axioms`). Los números de línea son de `master` `103a96d`; si el código se mueve, `python3 scripts/review_packet_check.py` lo dice.
* **Tiempos:** estimaciones mías sin medir.
* **Nota del 2 dic 2026:** tras las aprobaciones, la explicación documental de `RelB` (R154) cambió en el docstring (solo comentario, mismas líneas); esa explicación fue aprobada por el estudiante el 2 dic 2026, con el alcance y la base indicados en R154 (no cubre las pruebas de Lean).
* Las entradas de la parte **modular** (R057–R065) y de **infraestructura de certificados** son menos críticas para `BC_n(G)`; las incluí para cubrir el 100 % de los hits, no porque dependa de ellas la definición.
* El apéndice A (declaraciones sin etiqueta) es una lista mía de lo que *también* se confía; puede estar incompleta (no hay una herramienta que enumere «todo lo que entra en un enunciado»; `TRUST.md` §2 y `docs/guide/lean/trust_map.md` son la fuente cruzada).
* El generador de este documento (recuentos, enlaces, tablas) fue un script de usar y tirar a partir de `grep` + anotaciones escritas a mano; lo que se conserva en el repo es el comprobador `scripts/review_packet_check.py`.

