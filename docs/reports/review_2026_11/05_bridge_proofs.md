# 05 — Teorema 5.2 y pruebas del puente (revisor B)

Árbol revisado: `master` = `96bc293`. Alcance: `SNFCert/Roadmap/*.lean` (29 archivos) + `SNFCert/Thm52CrossMore.lean`,
8 541 líneas. **No se ejecutó Lean** (regla de la revisión); todo lo que sigue es lectura + `grep`/Python.

## 1. Resumen

* **No encontré ningún hallazgo crítico ni alto.** Los enunciados titulares dicen lo que anuncian sus docstrings y
  `TRUST.md` (líneas 107–115), y las limitaciones que vi ya están escritas allí o en `docs/reports/B6c_assembly.md`.
* `theorem52` es un `≃ₗ[ℤ]` **explícito** (un `def`, no un `Nonempty`), inducido por `PsiEquiv` vía
  `Submodule.Quotient.equiv`: es la flecha inferior del diagrama del Teorema 5.2, con inversa inducida por `Φ`.
* `bridge_general` es `Nonempty (… ≃+ BCModel n E)`, pero al lado está el mapa explícito `abstractEquivGeneral` y
  `abstractEquivGeneral_mk` (por `rfl`) dice a qué columna va cada símbolo; `map_relBC_eq_rowSpan` es una igualdad de
  retículos probada en los dos sentidos. `GroupEnum G` no se puede satisfacer «de forma trivial»: es una lista sin
  repetidos y completa de un `Group G` de Lean y la tabla se *calcula* de la multiplicación de `G`.
* (V), (4.1), (4.2) y `Θ₂` coinciden con el artículo (p. 6) en el lado abstracto y en el modelo; listo abajo (§3.1)
  cada diferencia de forma con el argumento de por qué es inocua.
* Hallazgos de gravedad media (mejoras): (B1) ninguna ancla de cordura del lado abstracto ejercita el régimen no
  degenerado (`Θ₂ ≠ 0`, `Ψ ≠ id`); (B2) la descomposición (5.2) está en forma débil (`comap`) y el Lema 5.1 no está;
  (B3) duplicación y dispersión de la API de `IsChr` y de objetos del término `Θ₂`.
* Cifras: 565 teoremas, 153 definiciones, 338 `simp` sin `only` (171 `simp only`, 135 `simpa`), 50 `decide +kernel`
  (33 en `BridgeS3`), 82 `omega`, 0 `aesop`, 0 `sorry`/`native_decide`/`axiom`, 0 `set_option maxHeartbeats`
  (solo 2 `synthInstance.*` en `BridgeS3.lean:505-506`), 110 `#print axioms`, 69 docstrings `REVIEW`.

## 2. Qué revisé y cómo

| archivo(s) | cómo |
|---|---|
| `Thm52Sym`, `Thm52Rel`, `Thm52Conj`, `Thm52Decomp`, `Thm52S3`, `Thm52Example`, `Mobius`, `LemmaB` | leídos completos (enunciados y pruebas) |
| `BridgeGeneral`, `RelBridgeAssembly`, `RelBridge`, `SymBridge2`, `RelBridgeTheta`, `Thm52Cross`, `Thm52CrossMore`, `PresentedIso`, `PsiS3` | leídos completos |
| `BC/Model.lean`, `BC/Group.lean` (`GroupEnum`, `GTab`) | leídos, para comparar con el lado abstracto |
| `RelBridgeB2`, `RelBridgeB2b`, `RelBridgeOrd`, `RelBridgeC`, `RelBridgeV`, `SymBridge`, `Pontryagin` | todos los **enunciados** (script que imprime las firmas) + pruebas clave (`mem_relB2`, `mem_symbols_of_fields`) |
| `CharBridge`, `SubgroupBridge`, `BridgeS3`, `SymBridgeS3`, `PsiS3Data` | solo titulares y secciones de cordura (ver §7) |
| artículo `~/Groups/bc/paper.pdf` pp. 5–13 | leído; comparación línea a línea de (C), (V), (B2), (4.1)–(4.2), §5 |
| `TRUST.md` 107–115, `docs/reports/B6c_assembly.md` («What the final theorem does NOT cover») | comparados con los enunciados |

Scripts (solo lectura, en el scratch): `/private/tmp/claude-501/-Users-juancagc-Final-CAFM-Lean/9edd8f4d-542a-4d27-9a3e-f66929386649/scratchpad/B/stats.py`
(conteos por archivo y pruebas más largas; los conteos son por expresión regular, aproximados) y
`/private/tmp/claude-501/-Users-juancagc-Final-CAFM-Lean/9edd8f4d-542a-4d27-9a3e-f66929386649/scratchpad/B/sigs.py` (firmas).

### 2.1 Qué dice exactamente cada teorema titular

| nombre (archivo) | enunciado matemático | hipótesis / clases | ¿coincide con lo anunciado? |
|---|---|---|---|
| `theorem52` (`Thm52Conj.lean:227`) | `FreeSym G n ⧸ relBC true ≃ₗ[ℤ] FreeSym G n ⧸ relBC false`, mapa `[x] ↦ [Ψ x]`, inversa `[y] ↦ [Φ y]` | `G : Type*`, `[Group G]`, `[Fintype (Subgroup G)]` (⇔ `G` finito); todo `n` | Sí. Es explícito por construcción; falta el lema que lo diga (B4) |
| `Psi_Phi`, `Phi_Psi`, `PsiEquiv` (`Thm52Sym`) | `Ψ∘Φ = id`, `Φ∘Ψ = id` en `FreeSym G n` | ídem | Sí (Lema 2.1 / inversión de Möbius sobre `{K ≤ H}`) |
| `phi_psi`, `psi_phi`, `psiPhiEquiv` (`Mobius`) | inversión de Möbius en coordenadas, cualquier orden parcial finito | `[PartialOrder]`, `[Fintype]`, `LocallyFiniteOrder` | Sí; no se usa aguas abajo (B8) |
| `lemma_2_1'` (`Mobius`) | `¬ H ≤ H'` ⇒ `∑_{K ≤ H, K ⊓ H' = H''} μ(K,H) = 0` | `[Fintype (Subgroup G)]` | Sí (Weisner dual); es la forma que usa `Phi_rel` |
| `map_Psi_relBC` (`Thm52Conj`) | `(relBC true).map Ψ = relBC false` | ídem | Sí; `≤` por `Psi_maps_relBC`, `≥` por `Phi_maps_relBC` + `Psi_Phi` |
| `symbolsEquiv` (`SymBridge2`) | `{s // s ∈ E.tab.symbols n} ≃ Thm52.Sym G n`, con `Rel E n s t`: `IsListOf s.H t.H`, `IsListOf s.Y t.Y`, `t.β = s.β.map (tc E s.H)` | `G : Type`, `[Group G] [DecidableEq G]`, `E : GroupEnum G` | Sí; biyección por `Equiv.ofBijective` (inversa por elección) |
| `map_relBC_eq_rowSpan` (`RelBridgeAssembly:205`) | `(relBC true).map colEquiv = rowSpan (relMatrix … relationRows)` | ídem | Sí; igualdad, no inclusión |
| `abstractEquivGeneral` + `_mk` (`BridgeGeneral`) | `FreeSym G n ⧸ relBC true ≃ₗ[ℤ] BCModel n E`, `[single t 1] ↦ [colEquiv (single t 1)]` | ídem | Sí; **manda símbolo a símbolo** (`colEquiv_single`) |
| `bridge_general`, `bridge_general_prime` | `Nonempty (… ≃+ …)` para `relBC true` y (componiendo con `theorem52`) `relBC false` | ídem | Sí; se anuncian como `Nonempty` |
| `abstract_of_model`, `abstract_prime_of_model` | `Nonempty (BCModel n E ≃+ T)` ⇒ `Nonempty (abstracto ≃+ T)` | `T : Type`, `[AddCommGroup T]` | Sí |
| `BCModel_enum_independent` | `Nonempty (BCModel n E ≃+ BCModel n E')` para dos enumeraciones del **mismo** tipo `G` | ídem | Sí; solo isomorfismo abstracto (documentado, `TRUST.md:107`) |
| `thm52_{S3,S4,C2S3,A5,D5,D7}_iso_BCModel` | `Nonempty (Coker (matriz 5.2 de Julia) ≃+ BCModel 2 E)`, compuesto por el grupo explícito común | ninguna | Sí; los docstrings dicen expresamente que **no** es `Ψ` ni prueba el Teorema 5.2 |
| `PsiS3.equiv`, `equiv_mk`, `thm52_S3_psi_iso` | `Coker A1 ≃+ Coker A2` con mapa en generadores `x ↦ x ᵥ* Q`; el teorema final vuelve a ser `Nonempty` | 4 `decide +kernel` | El contenido explícito está en `equiv_mk`, no en el teorema (B9) |
| `BCprime_decomp` (`Thm52Decomp`) | `BC′ ≃ₗ[ℤ] ∏_{i} (fibra_i →₀ ℤ) ⧸ (relBC false).comap (embed i)` | `[Fintype (Subgroup G)]` | Más débil que (5.2) del artículo (B2) |

Sobre el parámetro `Bool`: `relBC true` = `BC_n(G)` (con `Θ₂`), `relBC false` = `BC′_n(G)` (B2′). Lo comprobé en
`theta` (`if θ then … else 0`), en `theta_false`, en `theorem52` (`true → false`) y en `bridge_general` (`true`, el
modelo tiene `Θ₂`). No hay confusión. Universos: `Thm52*` es `Type*`; el puente es `G : Type` y `T : Type` (suficiente
para todos los usos; `GroupEnum` está declarado en `Type`).

## 3. Hallazgos

| ID | gravedad | dónde | qué | confianza |
|---|---|---|---|---|
| B1 | medio | `Thm52Example.lean`, `Thm52S3.lean`, `BridgeGeneral.lean` (sección S₃) | todas las anclas de cordura del lado abstracto están en el régimen degenerado (`Ψ = id`, `Θ₂ = 0`, `relCore true = relCore false`) | leído |
| B2 | medio | `Thm52Decomp.lean:5,194-203` | (5.2) con sumandos `comap`, no «relaciones de la clase»; Lema 5.1 sin formalizar | leído |
| B3 | medio | `Thm52S3:25`, `SymBridge2:39`, `RelBridgeB2:97-112`, `LemmaB:27`, `RelBridgeTheta:41,257`, `RelBridgeB2:129`, `RelBridgeB2b:38` | API de `IsChr` repartida en 6 archivos (4 copias de `b 1 = 1`); `kerSub`/`eqSub` y `b2s3`/`restrictSym` duplicados | reproducido (grep) |
| B4 | bajo | `Thm52Conj.lean:227` | no hay lema `theorem52 (mk x) = mk (Psi x)` ni su simétrico con `Phi` | leído |
| B5 | bajo | `LemmaB.lean:78`, `Thm52Rel.lean:111` | `lemmaB` no se usa fuera de su archivo; el vínculo abstracto «condición lateral ⇔ `β̄` tiene un cero» no está enunciado (sí en el modelo) | reproducido (grep) |
| B6 | bajo | `BridgeGeneral.lean:1-4`, `CharBridge.lean:1016-1062`, `SubgroupBridge.lean:800-817` | módulos generales importan/contienen ejemplos (`BridgeS3`, `s3E`, `c3E`, `c2s3E`); `BridgeS3` (776 líneas, 33 `decide +kernel`) quedó superado por `bridge_general_S3` | leído |
| B7 | bajo | `Thm52Sym.lean:204-205` | el docstring de `Phi` cita `mu_map` para una igualdad que no está probada | leído |
| B8 | bajo | `Mobius.lean:189` y coordenadas | `lemma_2_1` con hipótesis sin usar `_h`; `psi`/`phi`/`psiPhiEquiv` sin uso aguas abajo | reproducido (grep) |
| B9 | bajo | `PsiS3.lean:63` | `thm52_S3_psi_iso` tiene el mismo enunciado que `thm52_S3_iso_BCModel`; el docstring promete «cuyo mapa en generadores es `Q`» | leído |
| B10 | bajo | `RelBridgeTheta.lean:71,104`, `RelBridgeV.lean:35` | hipótesis sin usar marcadas con `_` (`_hL`, `_hi`) | reproducido (grep) |
| B11 | bajo | 25 de 29 archivos | `import Mathlib` completo; 338 `simp` no terminales/no `only` | reproducido (grep) |

### B1 (medio) — Ninguna ancla abstracta ejercita `Θ₂ ≠ 0` ni `Ψ ≠ id`

* **Qué.** Los teoremas de cordura que impiden la vacuidad del lado abstracto son: `c2Sym` (`Thm52Example`, existe un
  `Sym (C₂) 1`), `card_symbols` (`SymBridge2`), `S3_sizes` (11 columnas, 26 filas) y `BC2_S3_abstract_general`
  (`FreeSym S₃ 2 ⧸ relBC true ≃+ ZMod 2`). Este último descarta `relBC true = ⊤` y «tipo de símbolos vacío» para
  `S₃`. Pero en `S₃` todo subgrupo abeliano no trivial es de orden primo, de modo que `H̄ = 1`, `Θ₂ = 0`, `Ψ = Φ = id`
  y `relCore true = relCore false`: el propio repositorio lo prueba (`S3_Psi_eq_id`, `S3_Phi_eq_id`,
  `S3_relCore_eq` en `Thm52S3.lean`). Es decir, ningún teorema *enunciado* distingue `relBC true` de `relBC false`
  ni exhibe un `Ψ` que no sea la identidad.
* **Por qué importa.** No afecta la validez de `theorem52` ni de `bridge_general` (son generales y están probados).
  Afecta a la pregunta «¿podría ser cierto por una razón tonta?»: hoy la respuesta formal solo cubre el caso en que
  el teorema es trivial. El caso interesante está cubierto *de hecho*, porque `abstract_of_model` + `BC2_S4`
  (`BCModel 2 s4E ≃+ (Fin 3 → ZMod 2)`, 542 filas, con filas `Θ₂` activas: `C₄`, `C₂×C₂ ≤ S₄`) da el grupo abstracto de
  `S₄`, pero ese corolario no está escrito (`grep abstract_of_model` fuera de `BridgeGeneral.lean`: 0 resultados).
* **Evidencia.** `grep -n "abstract_of_model\|abstract_prime_of_model" -r SNFCert | grep -v BridgeGeneral.lean` → vacío;
  `Thm52S3.lean` (`S3_relCore_eq`); `PsiS3.lean:17-18` («`Ψ` is the *identity* on the 11 symbols … `Θ₂ = 0`»).
* **Cómo arreglar.** (i) Tres corolarios de una línea en un archivo de ejemplos (experimento E2); (ii) un ejemplo
  pequeño con `G = Multiplicative (ZMod 4)`, `n = 2`, `s = (C₄, C₄, {χ, χ})`: probar `Psi (single s 1) ≠ single s 1`
  (el sumando `(C₂, C₄, {χ|, χ|})` es un símbolo legal); `Pontryagin.lean` ya tiene `chiI`.

### B2 (medio) — La descomposición (5.2) está en forma débil; el Lema 5.1 no está

* **Qué.** `BCprime_decomp` da `BC′ ≃ ∏_i (fibra_i →₀ ℤ) ⧸ (relBC false).comap (embed symClass i)`. El artículo
  define `B_n([H,Y])` por generadores y relaciones propias de la clase y afirma `BC′_n(G) = ⊕ B_n([H,Y])`, y el Lema 5.1
  identifica `B_n([H,Y]) ≃ B_n(H)/(C_(H,Y))`. En Lean el sumando es «los elementos de la fibra que caen en `relBC
  false`»; no se prueba que ese submódulo sea el generado por las relaciones (V), (4.1), (B2′), (C) *de la clase*
  (es cierto: la prueba de `quotient_decomp` proyecta generadores sobre su fibra, pero no se enuncia). El índice es
  `Quot ClsRel` sobre **todas** las parejas de subgrupos, incluidas las que no tienen símbolos (sumando 0).
* **Por qué importa.** Es justo la identificación que usa Julia para construir la «matriz del Teorema 5.2» por clases;
  sin ella, `thm52_*_iso_BCModel` sigue siendo solo una coincidencia de dos cálculos (como dicen sus docstrings).
  El docstring del teorema es honesto («the relations of `BC′` lying in that class»); el título del archivo
  («(relations of the class)») sugiere algo más fuerte.
* **Evidencia.** `Thm52Decomp.lean:5` y `:193-197`.
* **Cómo arreglar.** Añadir `comap_embed_eq_span : R.comap (embed c i) = span {z | embed c i z ∈ gens}` en la parte
  genérica (≈ 25 líneas, reutiliza `projFib`) y cambiar el título o enunciar el corolario. El Lema 5.1 es trabajo
  nuevo (no lo pido; decir en el informe R7/README que no está).

### B3 (medio) — Duplicación y dispersión de lemas

* **Qué.** (a) «`b 1 = 1` para `IsChr`» está cuatro veces: `IsChr.map_one'` (`Thm52S3.lean:25`), `isChr_one`
  (`SymBridge2.lean:39`), `IsChr.apply_one` (`RelBridgeB2.lean:107`) y en línea dentro de `IsChr.hom`
  (`LemmaB.lean:27`). (b) La API de clausura de `IsChr` (`res`, `res_self`, `hom`, `mul'`, `inv'`, `one'`,
  `apply_inv`, `isChr_pow`, `isChr_cF`) vive en 6 archivos, con nombres primados. (c) El núcleo de `b₁ − b₂` se
  construye dos veces como subgrupo: `eqSub` (`RelBridgeB2.lean:129`, `{x ∈ H | b₁ x = b₂ x}`) y `kerSub`/`kerChr`
  (`RelBridgeTheta.lean:41-55`, `{x ∈ H | d x = 1}`), y `RelBridgeOrd.theta_b2_kernel` existe solo para
  reconciliarlos. (d) El símbolo `s₃` del modelo está definido tres veces: en `GTab.relB2` (`Model.lean`), `b2s3`
  (`RelBridgeB2b.lean:38`) y `restrictSym` (`RelBridgeTheta.lean:257`), más `Sym.restrict` de `Declarative.lean`.
  (e) Dos `finite_of_enum` con enunciados distintos (`SymBridge.lean:412`: `Finite G`; `BridgeGeneral.lean:51`:
  `Nonempty (Fintype (Subgroup G))`), dos `go_closed`, dos `val_lt`. (f) `RelBridgeV.lean:27-93` y
  `SymBridge.lean:72-146` re-prueban hechos de listas (`perm_eraseAt`, `setAt_perm`, `length_setAt`, `sortBy_perm`,
  `sortBy_sorted`, `insertBy_perm`) porque el modelo usa `eraseAt`/`setAt`/`sortBy` propios en vez de
  `List.eraseIdx`/`List.set`/`List.insertionSort`.
* **Por qué importa.** No hay error, pero es lo primero que verá quien lea las pruebas, y cada copia es un sitio
  más que mantener si cambia `IsChr`.
* **Cómo arreglar.** Un archivo `Roadmap/IsChr.lean` (después de `Thm52Sym`) con toda la API, sin primas
  (≈ −40 líneas netas, 6 archivos tocados, riesgo bajo). Probar una vez `eraseAt l i = l.eraseIdx i` y
  `setAt l i v = l.set i v` (2 lemas por inducción) y sustituir `perm_eraseAt`, `length_setAt`, `setAt_perm`,
  `eraseAt_sublist` por `List.perm_…`/`List.length_set`/`List.eraseIdx_sublist` (≈ −50 líneas). Unificar `eqSub`
  con `kerSub` (≈ −30 líneas y desaparece `theta_b2_kernel`).

### 3.1 (B2) y `Θ₂` contra el artículo, línea a línea (pregunta 3)

Artículo (p. 6): para `b₁ = b₂`, (4.1) `(H,Y,(b₁,b₂,…,b_r)) = (H,Y,(b₂,…,b_r))`; para `b₁ ≠ b₂`,
`(H,Y,β) = (H,Y,β₁) + (H,Y,β₂)` si `b_i ∈ ⟨b₁−b₂⟩` para algún `i`, y `+ (H̄,Y,β̄)` en otro caso, con
`β₁ = (b₁−b₂, b₂, b₃,…)`, `β₂ = (b₁, b₂−b₁, b₃,…)`, `H̄ = ker(b₁−b₂)`, `β̄ = β|_{H̄}`.

| punto | artículo | abstracto (`Thm52Rel`) | modelo (`Model.lean`, `relB2`) | ¿diferencia? argumento |
|---|---|---|---|---|
| qué parejas | `b₁, b₂` (las dos primeras; (O) permite reordenar) | cualquier descomposición `s.β = b₁ ::ₘ b₂ ::ₘ rest`, en los dos órdenes | posiciones `i < j` de la lista ordenada | Inocua. El orden `(b₂,b₁)` da la misma relación (se intercambian `s₁, s₂`; `Hb` es el mismo; `theta_inv_eq`). `B2_abs_to_model_ord` cubre los dos órdenes; `exists_pos_two` da `i<j` |
| `b₁ = b₂` | (4.1), se quita una copia | `Rel.eq`: `b ::ₘ b ::ₘ rest` vs `b ::ₘ rest` | fila `s − (β sin la posición j)` | Coincide. `s'` siempre existe como símbolo (`exists_eqSym`): quedan `r−1 ≥ 1` caracteres y generan lo mismo |
| `β₁`, `β₂` | arriba | `(b₁*b₂⁻¹) ::ₘ b₂ ::ₘ rest`, `b₁ ::ₘ (b₂*b₁⁻¹) ::ₘ rest` | `β[i ↦ bᵢ − bⱼ]`, `β[j ↦ bⱼ − bᵢ]`, reordenadas | Coincide. `s₁, s₂` se piden como `Sym` pero siempre existen (`exists_B2Ctx`: `b₁b₂⁻¹ ≠ 1`, misma longitud, misma intersección de núcleos), así que no se pierde ninguna relación |
| condición lateral | «`b_i ∈ ⟨b₁−b₂⟩` para algún `i`» | `∃ c ∈ s.β, ∃ m : ℤ, c = δ ^ m`, sobre **todas** las `r` entradas (incluidas `b₁, b₂`) | `s.β.any (charSpan D H [δ]).contains`, todas las `r` | Coincide. Igualdad de funciones `G → Circle` ⇔ pertenencia a `⟨δ⟩ ⊂ H^∨` porque ambos lados valen `1` fuera de `H`. `side_iff_theta` prueba modelo ⇔ abstracto |
| `H̄` | `ker(b₁−b₂) ⊆ H` | `Hb` con `x ∈ Hb ↔ x ∈ s.H ∧ b₁ x = b₂ x` (`B2Ctx.hHb`; determina `Hb`) | `H.filter (val δ x == 0)` | Coincide (`isListOf_kernel`, `mem_kerChr_of_eq`) |
| `β̄` | `β|_{H̄}`, las `r` entradas | `rF s Hb` → `s.β.map (res Hb)`, `r` entradas | `sortBy (β.map (restrictChr H H̄))`, `r` entradas | Coincide literalmente. La prueba de la p. 13 usa después la forma con `r−1` entradas, que es la misma clase módulo (4.1) (porque `b₁| = b₂|`); Lean lo trata en `b2_term` |
| `Y` de `Θ₂` | `Y` | `Sym.restr` conserva `Y` | `Y := s.Y` | Coincide; `Y ≤ Z(H) ≤ Z(H̄)` |
| símbolo restringido ilegal | no se menciona (por el Lema «B» no ocurre en la rama «otherwise») | `rF` devuelve `0` si `β|_{Hb}` tiene un `1` (`¬ ZF`) | `colOf` daría un índice fuera de rango (que `relMatrix` ignora) | Inocua. `theta_true_eq` muestra `theta true s δ Hb = rF s Hb` siempre que `δ|_{Hb} = 1`; `side_iff_not_zf` prueba (modelo) condición lateral ⇔ `¬ZF`; `theta_b2_neg` da `b2s3 ∈ symbols`, así que nunca se usa la columna fuera de rango. Ver B5 |

Diferencia de diseño (no de contenido): en `theta` la condición lateral está codificada dos veces (el `if ∃ c …` y la
prueba de legalidad dentro de `rF`); por `theta_true_eq` el `if` es redundante en todo contexto `B2Ctx`. Podría
definirse `theta θ s δ Hb := if θ then rF s Hb else 0` y dejar la condición del artículo como lema.

### 3.2 Vacuidad y casos degenerados (pregunta 2)

| caso | qué pasa | veredicto |
|---|---|---|
| `GroupEnum` trivial | `els.Nodup` + `∀ g, g ∈ els` sobre un `Group G` real; `E.tab` = `idxOf (a*b)` | No hay forma de «cumplir» la hipótesis con una tabla que no sea la de `G` |
| `G = 1` | `Sym G n` vacío (un carácter de `⊥` es `1`, contradice `ne_one` + `card_pos`); `symbols = []` | Ambos lados son `0`; cierto y trivial |
| `H = 1` | excluido en ambos lados (límite documentado) | sin cambio |
| `r = 0`, `n = 0` | `card_pos`/`card_le` y `r < n` con `r+1` entradas: ambos conjuntos vacíos | cierto y trivial; documentado en B6c §3 |
| caracteres repetidos | `Multiset` / lista ordenada con `LeC` (admite iguales) | cubierto; es el caso de (4.1) |
| `Y ⊉ H`, `Y ⊄ Z(H)` | `hHY`, `hY` en `Sym`; `mem_ysOf` en el modelo | coinciden con `H ⊆ Y ⊆ Z_G(H)` |
| `H` no abeliano | `Sym` no lo pide explícitamente, pero `H ≤ Y ≤ centralizer H` lo fuerza (`Sym.comm`, `Pontryagin.lean:182`); el modelo lo comprueba (`isAbelian`) y `isAbelian_of_comm` los une | correcto |
| «genera `H^∨`» | campo `gen` = núcleo común trivial; `Sym.generates` / `gen_of_generates` (`Pontryagin.lean:186-191`) prueban la equivalencia con `Subgroup.closure … = ⊤` en `H →* Circle` | correcto, con contraejemplo `chiNeg_not_gen` |
| `Circle` vs `ℤ/D` | `tc`/`toCircle` (`ζ_D^v`, `1` fuera de `H`), `toCircle_injective`/`_surjective`, `chrOf_spec`, `chrOf_tc` | biyección probada para `D = exponent` |
| `relBC = ⊤` | descartado solo para `S₃`, `n = 2` (`≃+ ZMod 2`) | ver B1 |
| `relBC true` vs `false` | ningún teorema enunciado los distingue | ver B1 |

## 4. Lo que está bien

* `theorem52` y `abstractEquivGeneral` son equivalencias lineales explícitas; `bridge_general` solo las empaqueta.
* `relBC`, `relCore`, `relC`, `theta`, `rF` no dependen de la instancia `Fintype (Subgroup G)` (están fuera de la
  sección `Maps`), así que el tipo del cociente no depende de instancias; `Psi`/`Phi` solo la usan vía `Finset.univ`.
* `Rel θ` no tiene generadores «de más»: `s₁, s₂, s'`, `Hb` quedan determinados por los campos (`Sym.ext`, `hHb`).
* (C): `cSub g K = gKg⁻¹`, `cF g b x = b (g⁻¹ x g)` coincide con `β^g` del artículo; `relC_bridge` lo une con
  `conjSub`/`conjChr` del modelo para todo `g`.
* `b2_term` trata los cuatro casos que la prueba de la p. 13 despacha en una línea; `Phi_rel` usa `lemma_2_1'` con
  `¬ H ≤ H̄` (de `b₁ ≠ b₂`), que es exactamente la hipótesis del Lema 2.1.
* La igualdad de retículos se monta contra las filas **crudas** y luego se pasa por `rowLattice_dropTrivialRows`
  (ya probado), sin volver a normalizar.
* `symIdx` descansa en `symbols_nodup` y en una instancia `LawfulBEq BC.Sym` probada (no asumida).
* Los docstrings de `Thm52Cross*` y `PsiS3` dicen con precisión lo que **no** prueban.
* Higiene: 0 `sorry`, 0 `native_decide`, 0 `axiom`, 0 `aesop`, 0 `maxHeartbeats`; 110 `#print axioms`.

## 5. Opciones de mejora / optimización

| # | acción | ganancia esperada | coste |
|---|---|---|---|
| 1 | Añadir `theorem52_mk` / `theorem52_symm_mk` (B4) | hace explícito «inducido por `Ψ`, inversa `Φ`» | 6 líneas (E1) |
| 2 | Corolarios `BC2_S4_abstract`, `BC2_C2S3_abstract`, `BC2_A5_abstract` vía `abstract_of_model` (B1) | anclas no degeneradas del lado abstracto | 3 × 3 líneas, en Examples |
| 3 | Ejemplo `C₄`, `n = 2`: `Psi (single s 1) ≠ single s 1` (B1) | prueba que `Ψ` no es trivial | ≈ 60 líneas |
| 4 | `Roadmap/IsChr.lean` con toda la API (B3 a,b) | −40 líneas, una sola fuente | 6 archivos, bajo riesgo |
| 5 | `eraseAt = eraseIdx`, `setAt = set` y usar Mathlib (B3 f) | −50 líneas en `RelBridgeV`/`RelBridgeB2b` | medio (reajustar `simp`) |
| 6 | Unificar `eqSub`/`kerSub` y `b2s3`/`restrictSym` (B3 c,d) | −30 a −50 líneas; desaparece `theta_b2_kernel` | medio |
| 7 | Mover `BridgeS3`, `SymBridgeS3` y la sección S₃ de `BridgeGeneral` a Examples (B6) | elimina la violación de `scripts/layers_known.txt`; `BridgeGeneral` deja de depender de 33 `decide +kernel` | bajo (solo imports + un archivo nuevo) |
| 8 | Mover las secciones de cordura de `CharBridge.lean:1016-1062` y `SubgroupBridge.lean:800-817` a un `Roadmap/BridgeSanity.lean` | `CharBridge`/`SubgroupBridge` dejan de importar `BC.Groups`, `BC.GroupsS4C2S3` | bajo |
| 9 | `comap_embed_eq_span` en `Thm52Decomp` (B2) | (5.2) en la forma del artículo | ≈ 25 líneas |
| 10 | Corolario abstracto de `lemmaB`: en `B2Ctx`, `¬(∃ c ∈ s.β, ∃ m, c = δ^m) → ZF s Hb` (B5) | `lemmaB` deja de ser código muerto; `Θ₂` «es un símbolo» queda enunciado | ≈ 15 líneas (E3) |
| 11 | Sustituir `import Mathlib` por imports mínimos en `Thm52*`, `LemmaB`, `Pontryagin` (B11) | reconstrucción incremental más rápida tras tocar Mathlib; `Mobius.lean` ya lo hace | `lake exe shake` o a mano |
| 12 | Partir las 5 pruebas > 75 líneas (`generates_iff` 89, `B2_abs_to_model_ord` 82, `B2_core` 80, `exists_model` 77, `B2_abs_to_model` 75) en lemas con nombre | legibilidad; `B2_abs_to_model` y `_ord` comparten casi todo el cuerpo (≈ −60 líneas si `_ord` sustituye al otro) | medio |

Pruebas más largas (líneas, incluye enunciado): `SymBridge.generates_iff` 89, `RelBridgeOrd.B2_abs_to_model_ord` 82,
`RelBridgeB2b.B2_core` 80, `SymBridge2.exists_model` 77, `RelBridgeB2b.B2_abs_to_model` 75, `SymBridge.mem_msets_iff`
70, `Thm52Rel.b2_term` 64, `RelBridgeB2.exists_B2Ctx` 62, `CharBridge.toCircle_surjective` 60. Conteos por archivo
(teoremas / `simp` sin `only`): `CharBridge` 78/41, `SubgroupBridge` 57/66, `BridgeS3` 90/27, `SymBridge` 39/28,
`RelBridgeB2` 14/29, `Thm52Rel` 24/23, `RelBridgeV` 17/20, `Thm52Sym` 26/19. `omega`: 82 en total, 17 en
`RelBridgeV`, 15 en `RelBridgeB2b`. Único bloque frágil que vi: `Thm52S3.S3_minimal` (`interval_cases` +
`first | … | omega | norm_num`).

## 6. Experimentos para el revisor principal

**E1 — `theorem52` es el mapa inducido por `Ψ` (B4).** Archivo `scratch/E1.lean`:
```lean
import SNFCert.Roadmap.Thm52Conj
open SNFCert.Roadmap.Thm52
variable {G : Type*} [Group G] [Fintype (Subgroup G)] {n : ℕ}
example (x : FreeSym G n) :
    theorem52 (Submodule.Quotient.mk x) = Submodule.Quotient.mk (Psi x) := rfl
example (y : FreeSym G n) :
    (theorem52 (G := G) (n := n)).symm (Submodule.Quotient.mk y) = Submodule.Quotient.mk (Phi y) := rfl
```
Esperado: compila (si `rfl` falla por transparencia, `by simp [theorem52, PsiEquiv]`). Si no compila de ninguna de las
dos formas, B4 sube a medio.

**E2 — ancla no degenerada (B1).** Archivo `scratch/E2.lean`:
```lean
import SNFCert.Roadmap.BridgeGeneral
import SNFCert.BC.BC2S4
open SNFCert SNFCert.BC SNFCert.Roadmap.BridgeGeneral
#check (abstract_of_model s4E 2 BC2_S4)
#check (abstract_prime_of_model s4E 2 BC2_S4)
```
Esperado: `Nonempty ((FreeSym (Equiv.Perm (Fin 4)) 2 ⧸ relBC true) ≃+ (Fin 3 → ZMod 2))` y lo mismo con `relBC false`
(puede hacer falta ajustar los `open` o el nombre del segundo lema).

**E3 — corolario abstracto del Lema B (B5).** Añadir a un archivo de prueba, tras `import SNFCert.Roadmap.Thm52Rel`:
```lean
open SNFCert.Roadmap.Thm52 in
example {G : Type*} [Group G] [Finite G] {n : ℕ} {s s₁ s₂ : Sym G n} {b₁ b₂ : G → Circle}
    {rest : Multiset (G → Circle)} {Hb : Subgroup G} (h : B2Ctx s s₁ s₂ b₁ b₂ rest Hb)
    (hno : ¬ ∃ c ∈ s.β, ∃ m : ℤ, c = (b₁ * b₂⁻¹) ^ m) : ZF s Hb := by
  sorry
```
Esperado: demostrable en ≈ 15 líneas con `lemmaB (s.isChr c hc) (hδ : IsChr s.H (b₁ * b₂⁻¹))` (dirección `→`) y
`h.hHb`. No lo probé; es la afirmación implícita del artículo de que `Θ₂` es un símbolo.

**E4 — variables sin usar.** Buscar en el log del CI que ya terminó:
`grep -n "unused variable" <log> | grep Roadmap`. Esperado: 0 avisos (las cuatro hipótesis sin usar que encontré
llevan `_`). Si aparecen avisos, añadirlos a B10.

**E5 — imports.** `lake exe shake SNFCert.Roadmap.Thm52Conj` (si `shake` está disponible con este Mathlib). Esperado:
lista corta de imports que sustituye a `import Mathlib` en `Thm52Sym/Rel/Conj`, `LemmaB`.

## 7. Lo que no revisé

* **Pruebas** de `CharBridge.lean` (1 079 líneas), `SubgroupBridge.lean` (827), `SymBridge.lean` (577) y el cuerpo de
  `BridgeS3.lean` (776): solo enunciados titulares y secciones de cordura. Me fío de que compilan (CI) y de los
  `#print axioms`; no busqué simplificaciones dentro de ellas.
* Cuerpos de `B2_core`, `B2_abs_to_model(_ord)`, `eq_*`, `V_*`, `relC_gens_eq`, `generates_iff`: leí las firmas, no
  cada paso.
* `PsiS3Data.lean` (datos generados) y `scripts/r4_psi_s3.py`.
* Los informes `R4`, `R7`, `B1`–`B6b`, `B7_cross`, `B7_feasibility` y `docs/guide/research/review_packet.md`: solo
  cotejé `TRUST.md` 107–115 y la sección de límites de `B6c_assembly.md`. Si alguno de esos informes afirma que el
  Lema 5.1 o la forma fuerte de (5.2) están probados, B2 subiría de gravedad; no lo comprobé.
* No ejecuté Lean: nada de lo de arriba está «reproducido» salvo los conteos por `grep`/Python.
* La versión de 2024 del artículo (`paper_yang_site.pdf`) no la comparé; solo arXiv v1.
