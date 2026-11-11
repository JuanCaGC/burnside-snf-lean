# 03 — La definición de `BC_n(G)` en Lean frente al artículo

Fuente: Tschinkel–Yang–Zhang, arXiv:2112.12801**v1** (`~/Groups/bc/paper.pdf`), §4 (pp. 5–7) y §5 (pp. 9–13).
Archivos Lean leídos completos por el revisor principal: `SNFCert/BC/Model.lean` (modelo ejecutable),
`SNFCert/Roadmap/Thm52Sym.lean`, `Thm52Rel.lean` (formalización abstracta); leídos en parte: `Thm52Conj.lean`
(definiciones y enunciado de `theorem52`), `Thm52Decomp.lean` (enunciado de `BCprime_decomp`),
`BridgeGeneral.lean` (enunciados), `BC/Group.lean` (`GroupEnum`), `RelBridgeB2.lean` (`exists_B2Ctx`).
**No** leí en detalle `BC/Char.lean`, `BC/Declarative.lean` ni `Roadmap/Mobius.lean`: su papel queda cubierto por
los teoremas que los usan (`bridge_general`, `theorem52`), que Lean acepta, pero no los comparé línea a línea.

## Veredicto
**Las dos definiciones (la ejecutable y la abstracta) dicen lo que dice el §4 del artículo v1**, con las
convenciones conocidas (`H ≠ 1`, `n ≥ 1`). No encontré ninguna discrepancia matemática nueva. La recomputación
independiente de `09_recompute.md` (escrita solo a partir del artículo) reproduce los valores del §6, lo que
respalda esta lectura con números.

Esto no sustituye la lectura del estudiante: es la opinión de un modelo. Lo que sigue está pensado para que esa
lectura sea rápida: qué línea del artículo corresponde a qué línea de Lean, y dónde hay que mirar con cuidado.

## Tabla de correspondencia

| artículo (v1) | modelo ejecutable (`BC/Model.lean`) | formalización abstracta (`Roadmap/Thm52*.lean`) | ¿coincide? |
|---|---|---|---|
| símbolo `(H, Y, β)`: `H` abeliano, `H ⊆ Y ⊆ Z_G(H)` | `symbolsOfH`: `H` abeliano `≠ 1`, `Y ∈ ysOf H` | `Thm52.Sym`: campos `hHY : H ≤ Y`, `hY : Y ≤ centralizer H` (esto fuerza `H` abeliano) | sí |
| `β = (b₁,…,b_r)`, `1 ≤ r ≤ n`, caracteres **no triviales** | `msets` de tamaño `1..n` sobre los caracteres `≠ 0` | `β : Multiset (G → Circle)`, `isChr`, `ne_one`, `card_pos`, `card_le` | sí |
| los `bᵢ` **generan** `H^∨` | `generates` (clausura aditiva de los `bᵢ` = todos los caracteres) | `gen`: el núcleo común de los `bᵢ` es trivial | sí, por dualidad de Pontryagin (véase la observación D5) |
| (O) el orden de los `bᵢ` no importa | `β` se guarda ordenado (representante canónico) | `Multiset` | sí |
| (C) `(H,Y,β) = (gHg⁻¹, gYg⁻¹, β^g)` para todo `g ∈ G` | `relC`: una fila por cada `g` de la enumeración | `relC` (en `Thm52Conj`): `cSub g K = gKg⁻¹`, `cF g b x = b(g⁻¹xg)` | sí |
| (V) `(H,Y,β) = 0` si `b₁ + b₂ = 0` (o `H = 1`) | `relV`: fila `[(col, 1)]` si `bᵢ + bⱼ = 0` para algún `i < j` | `Rel.V`: `b * b' = 1` con `b, b'` dos entradas de `β` | sí (la cláusula `H = 1` es vacía: D2) |
| (B2), (4.1): si `b₁ = b₂`, `(H,Y,β) = (H,Y,(b₂,…,b_r))` | `relB2`, rama `bi == bj`: se borra una copia | `Rel.eq` | sí |
| (B2), (4.2): si `b₁ ≠ b₂`, `(H,Y,β) = Θ₁ + Θ₂` con `Θ₁ = (H,Y,(b₁−b₂,b₂,…)) + (H,Y,(b₁,b₂−b₁,…))` | `base = [(col,1),(col s1,−1),(col s2,−1)]` | `Rel.b2` con `B2Ctx` (`s₁.β = (b₁b₂⁻¹) ::ₘ b₂ ::ₘ rest`, `s₂.β = b₁ ::ₘ (b₂b₁⁻¹) ::ₘ rest`) | sí |
| `Θ₂ = 0` si algún `bᵢ ∈ ⟨b₁−b₂⟩`; si no, `Θ₂ = (H̄, Y, β̄)`, `H̄ = ker(b₁−b₂)`, `β̄ = β|_H̄` | `if s.β.any (charSpan … [δ]).contains then [base] else base ++ [(col s3,−1)]`, `Hbar = {x ∈ H ∣ δ(x) = 0}` | `theta θ s δ Hb` con `hHb : x ∈ Hb ↔ x ∈ s.H ∧ b₁ x = b₂ x` | sí (D1) |
| `BC′_n(G)`: (B2′) sin `Θ₂` | — | `relBC false` (`theta false = 0`) | sí |
| Teorema 5.2: `BC_n(G) ≅ BC′_n(G)` vía `Ψ` (suma sobre `K ⊆ H`) y `Φ` (Möbius) | — | `theorem52 : FreeSym ⧸ relBC true ≃ₗ[ℤ] FreeSym ⧸ relBC false` | sí |
| descomposición (5.2) por clases `[H, Y]` | (la usa Julia, no Lean) | `BCprime_decomp` | sí |
| Lema 5.1 (cada bloque es un cociente de coinvariantes) | — | **no formalizado** | hueco conocido |

El enlace entre las dos columnas de Lean es `bridge_general (E : GroupEnum G) (n : ℕ) :
Nonempty ((FreeSym G n ⧸ relBC true) ≃+ BCModel n E)`, para todo grupo finito dado por una enumeración sin
repeticiones y completa (`GroupEnum`: `els`, `nodup`, `complete`; no se puede satisfacer con otro grupo).

## Puntos donde la lectura exige cuidado (y por qué concluyo que están bien)

**D1 — `Θ₂` con `r` o con `r − 1` entradas.** La fórmula (4.2) define `β̄` restringiendo **todas** las entradas
de `β` a `H̄` (entonces `b₁|_H̄ = b₂|_H̄`, dos entradas iguales). En la prueba del Teorema 5.2 (p. 13) el
artículo escribe el símbolo con una de las dos copias borrada. Lean sigue (4.2) al pie de la letra (`r`
entradas). Las dos lecturas dan el mismo grupo: (4.1) identifica un símbolo con dos entradas iguales con el que
tiene una. Nada que corregir; merece una frase en el write-up porque es lo primero que un lector atento pregunta.

**D2 — `H = 1`.** En Lean no existe ningún símbolo con `H = 1`: un carácter del grupo trivial es trivial, y
`ne_one` + `card_pos` lo prohíben (en el modelo: `H ≠ 1` explícito). Con el v1 esto es coherente (esos símbolos
son `0` por (V)). La versión de enero de 2024 conserva el sector `H = 1`; es el límite ya documentado. Ojo con
`Θ₂`: `H̄ = 1` solo puede ocurrir si `δ = b₁ − b₂` es fiel en `H`, y entonces `⟨δ⟩ = H^∨` contiene a todos los
`bᵢ`, así que se cae en la rama `Θ₂ = 0`. El caso «`Θ₂` sería un símbolo con `H = 1`» nunca se presenta.

**D3 — Los términos de (4.2) son símbolos genuinos.** Hay que comprobar que `s₁`, `s₂`, `s₃` cumplen las
condiciones de símbolo (si no, la relación mencionaría algo que no es generador). `δ ≠ 0` porque `b₁ ≠ b₂`;
`{b₁−b₂, b₂, …}` genera lo mismo que `{b₁, b₂, …}`; para `s₃`, `bₖ|_H̄ = 0 ⇔ bₖ ∈ ⟨δ⟩` (dualidad), así que en la
rama «ningún `bₖ ∈ ⟨δ⟩`» todas las restricciones son no triviales, y generan `H̄^∨` porque la restricción
`H^∨ → H̄^∨` es sobreyectiva. En la formalización abstracta esto es `exists_B2Ctx`
(`Roadmap/RelBridgeB2.lean:147`): para todo símbolo y todo par `b₁ ≠ b₂` existen `t₁`, `t₂`, `Hb` con `B2Ctx`.
Sin ese teorema, `Rel.b2` podría ser vacía; con él, no lo es. En el modelo ejecutable no hay un teorema general
equivalente en `Model.lean` (`colOf` devuelve «número de símbolos» si no encuentra el símbolo); lo cubren
`rowsInRangeOK` por grupo y, en general, el propio `bridge_general`.

**D4 — Solo pares `i < j`.** (V) es simétrica en `(i, j)`. Para (B2), intercambiar `i` y `j` cambia `δ` por
`−δ`, intercambia `s₁` con `s₂` y deja `H̄` y `⟨δ⟩` iguales: da la misma relación. Recorrer `i < j` basta. El
artículo enuncia (B2) para las dos primeras entradas y usa (O) para llegar a cualquier par: es lo mismo.

**D5 — «Generan `H^∨`» frente a «núcleo común trivial».** La formalización abstracta usa la segunda forma
(`gen`), el modelo ejecutable la primera (`generates`). Son equivalentes para `H` abeliano finito; el puente
necesita justamente esa equivalencia y la prueba (`B1_pontryagin`, `B3_char_bridge`). Si el estudiante quiere
que el enunciado se parezca más al artículo, se puede añadir un lema `gen ↔ (clausura de β = todos los
caracteres)` junto a `Sym`, sin tocar la definición.

**D6 — Caracteres como funciones `G → Circle`.** `IsChr H b` exige `b = 1` fuera de `H` y multiplicatividad en
`H`. Es una codificación (extensión por `1`) para que todos los caracteres vivan en un mismo tipo; dos caracteres
de `H` distintos dan funciones distintas y la operación del artículo (suma en `H^∨`) es el producto puntual.
`cF g b x = b(g⁻¹ x g)` manda caracteres de `H` a caracteres de `gHg⁻¹`. Correcto.

**D7 — Convención (B) del §3.** El §3 del artículo enuncia la relación de «blow-up» con una convención que, leída
literalmente, no coincide con (4.2) (es la «Question q:B» de las notas del estudiante). Lean y Julia siguen el
§4. No es un error de Lean; es una pregunta sobre el artículo que sigue abierta y está bien marcada.

**D8 — `n = 0`.** `bridge_general` admite `n = 0` y entonces ambos lados son el grupo trivial; el artículo pone
`BC₀(G) = ℤ`. Límite conocido; el docstring lo dice.

## Hallazgos

| ID | gravedad | dónde | qué | estado |
|---|---|---|---|---|
| D-a | baja | `Roadmap/Thm52Rel.lean:34` | El docstring de `theta` remite a `theta_ne_zero`, que no existe en `SNFCert/` (búsqueda textual). Borrar la referencia o añadir el lema. | reproducido (`grep`) |
| D-b | baja | `BC/Model.lean` (`colOf`) | `colOf` devuelve un índice fuera de rango si el símbolo no está en la lista; que eso no ocurre se prueba por grupo (`rowsInRangeOK`) o indirectamente (`bridge_general`). Un lema general «toda fila de `relationRows` tiene columnas `< symbols.length`» haría innecesario el chequeo por grupo. Mejora, no error. | leído |
| D-c | media (documentación) | write-up / `docs/guide` | Los puntos D1 (r frente a r−1 entradas) y D2 (por qué `Θ₂` nunca tiene `H̄ = 1`) no aparecen explicados para el lector. Son dos frases y evitan la objeción más natural. | leído |
| D-d | conocido | `Roadmap/` | Lema 5.1 sin formalizar: los teoremas de S₅ y S₆ hablan de la matriz de Julia, no de `BC₂`. | — |

## Qué queda para la revisión humana
1. Leer `Thm52.Sym` (30 líneas) y `Rel` (3 constructores) con el artículo abierto en la p. 6: es toda la
   definición. La tabla de arriba dice qué buscar.
2. Decidir si D1 y D2 van al write-up.
3. Decidir la convención para `H = 1` y `n = 0` (v1 frente a 2024) y decirlo en una línea en el enunciado final.
