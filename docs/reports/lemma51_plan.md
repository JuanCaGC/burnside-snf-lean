# lemma51_plan — plan para formalizar el Lema 5.1 y la forma fuerte de (5.2) en Lean

Escrito por Claude (IA) el 22 nov 2026 a petición del estudiante («haz un plan para intentar probarlo e intenta ejecutarlo; puedes tomarte todo el tiempo que necesites»).
Rama: `claude/lemma51-2026-11-22` (local). Los enunciados y definiciones nuevos llevan `REVIEW:` y **son para que el estudiante los apruebe**; nada de esto
sustituye su revisión. Resultado y estado final: sección «Resultado» al final de este archivo (se rellena al terminar).

## 1. Qué es «el teorema que falta»

Hoy está probado (`SNFCert/Roadmap/`):
* `theorem52 : BC_n(G) ≃ BC′_n(G)` (inducido por `Ψ`, inverso `Φ`);
* `BCprime_decomp`: `BC′_n(G) ≃ ∏_{[H,Y]} (símbolos de la clase [H,Y]) / (relaciones de `BC′` dentro de la clase)` (forma **débil** de (5.2)).

Falta (paper §5, Lema 5.1 + (5.2)): **cada bloque de clase es `B_n(H)/(C_{(H,Y)})`**, donde `B_n(H)` son las `n`-tuplas de caracteres de `H` (con ceros)
que generan `H^∨`, módulo (O), blow-up (B), y `(C_{(H,Y)})` identifica `β` con `β^g` para `g ∈ N_G(H) ∩ N_G(Y)`.
Con eso se tiene `BC_n(G) ≃ ⨁_{[H,Y]} B_n(H)/(C_{(H,Y)})`, la presentación que usa Julia (`bn_quotient`) y la que haría de las matrices de S₅, S₆ teoremas sobre `BC₂(G)` (L12, ver §6).

## 2. Enunciado formal (borrador; todo `REVIEW:`)

Convenciones de `Thm52Sym.lean` (se reutilizan): un carácter de `H ≤ G` es una función `G → Circle` extendida por `1` (`IsChr H b`); el carácter «cero» es `1`;
la resta del paper es `b₁ * b₂⁻¹`; `Sym G n` es el símbolo `(H,Y,β)` con `β : Multiset (G → Circle)` de caracteres **no triviales**, `1 ≤ card β ≤ n`, núcleo común trivial.

**Definición nueva 1 (`BnGen H n`).** Las `n`-tuplas con ceros: `{β : Multiset (G → Circle) // card β = n ∧ (∀ b ∈ β, IsChr H b) ∧ ∀ x ∈ H, (∀ b ∈ β, b x = 1) → x = 1}`.
(Mismo criterio de generación que `Sym.gen`; (O) está incorporado por usar `Multiset`.)

**Definición nueva 2 (relaciones operativas de `B_n(H)`).** Sobre `BnGen H n →₀ ℤ`:
* (V): `β = b ::ₘ b' ::ₘ rest`, `b * b' = 1`, `b ≠ 1` ⟹ `β = 0`;
* (D): `β = b ::ₘ b ::ₘ rest`, `b ≠ 1` ⟹ `β = (1 ::ₘ b ::ₘ rest)`;
* (B): `β = b₁ ::ₘ b₂ ::ₘ rest`, `b₁ ≠ b₂`, `b₁ ≠ 1`, `b₂ ≠ 1` ⟹ `β = (b₁b₂⁻¹ ::ₘ b₂ ::ₘ rest) + (b₁ ::ₘ b₂b₁⁻¹ ::ₘ rest)`.
**Esto es la definición operativa de la prueba del Lema 5.1 y de `bn_quotient` de Julia, no el (B) impreso en §3** (que, leído literalmente, da `β = 2β` con dos ceros
y `(b,b,…) = 2(0,b,…)`; informe R4 E1, E2 y pregunta 2 a los autores, aún sin respuesta). Es una decisión de lectura que debe aprobar el estudiante.

**Definición nueva 3 (`(C_{(H,Y)})`).** `β = β.map (cF g)` para todo `g` con `cSub g H = H` y `cSub g Y = Y`.

**Teorema (Lema 5.1, `lemma51`).** Sea `H ≤ Y ≤ C_G(H)`, `H ≠ ⊥`. Entonces el bloque de la clase `[H,Y]` de `BC′_n(G)`
(`({s // symClass s = [H,Y]} →₀ ℤ) ⧸ (relBC false).comap (embed symClass _)`, el sumando de `BCprime_decomp`) es isomorfo como `ℤ`-módulo a
`(BnGen H n →₀ ℤ) ⧸ (relB H n ⊔ relCHY H Y n)`.

**Corolario (forma fuerte de (5.2), `BCprime_strong`)** y, con `theorem52`, `BC_n(G) ≃ ∏_{[H,Y] con símbolos} B_n(H)/(C_{(H,Y)})` (ver etapa 2).

## 3. Esquema de la prueba (en papel; ya revisado contra los tipos de R7)

Sea `pad t := replicate (n − card t.β) 1 + t.β` (símbolo → tupla con ceros) y `strip β := β.filter (· ≠ 1)` (tupla → símbolo, con `H, Y` fijos).

* **`F` (bloque → `B_n(H)/C`)**: `s ↦ [pad (s.conj g)]` para cualquier `g` con `(s.conj g).H = H`, `(s.conj g).Y = Y` (existe por pertenecer a la clase).
  1. *Independencia de `g`*: dos elecciones difieren en `h ∈ N(H) ∩ N(Y)` y `(s.conj g).conj h = s.conj (h g)`, `pad` conmuta con `cF h` ⟹ relación `(C_{(H,Y)})`.
  2. *Respeta* (V) (las entradas conjugadas siguen siendo `≠ 1` y de producto `1`), (4.1) = (D), (B2′) = (B) y (C) (por 1 con `g'' = g g'⁻¹`).
* **`G51` (`B_n(H)/C` → bloque)**: `β ↦ [(H, Y, strip β)]`. Es símbolo: `card strip β ≥ 1` porque `H ≠ ⊥` y el núcleo común es trivial; `≤ n`; no triviales por el filtro; núcleo común trivial.
  Respeta (V), (D), (B) (a través de `Rel.V`, `Rel.eq`, `Rel.b2` con `θ = false`, `Hb = {x ∈ H | b₁ x = b₂ x}`) y `(C_{(H,Y)})` (porque `strip (β.map (cF g)) = (strip β).map (cF g)` y `(H,Y,·)` es fijo bajo `g`).
* **Inversas**: `strip (pad t) = t.β` (las entradas de `t.β` son `≠ 1`) y `pad (strip β) = β` (cuenta de unos `= n − card (strip β)`); `s ≡ s.conj g` por (C).

Lo delicado (riesgo): tipos de subtipo de fibra, `Submodule.liftQ` con `comap`, y manipulación de `Multiset` (`cons`, `replicate`, `filter`). No hay matemática nueva.

## 4. Grafo de lemas y hitos

| id | contenido | tamaño estimado (mío, no medido) |
|---|---|---|
| M1 | `BnGen`, `relB`, `relCHY`, `pad`, `strip` y lemas de multiconjuntos (`strip_pad`, `pad_strip`, `strip_map_cF`, `card_strip_pos`) | 120–200 líneas |
| M2 | `F` bien definida (independencia de `g`) y respeta las 4 familias de relaciones | 150–250 |
| M3 | `G51` bien definida y respeta las 4 familias | 120–200 |
| M4 | Composiciones identidad ⟹ `lemma51` | 60–100 |
| M5 | Ensamblado (etapa 2): `BCprime_strong` y `BC_n(G) ≃ ∏` con `theorem52` | 100–150 |
| M6 | (opcional, etapa 3) L12 para S₃: la matriz 10×7 de Julia presenta `⨁ B₂(H)/C` | por decidir tras M5 |

Orden: M1 → M2 → M3 → M4 (cada hito compila solo; `lake env lean` por archivo; un proceso de Lean a la vez). Archivos: `SNFCert/Roadmap/Lemma51Def.lean`, `Lemma51Maps.lean`, `Lemma51.lean`.

## 5. Criterios de parada y honestidad
* Si M2 o M3 se atascan más de un día de trabajo en el mismo `sorry` de plomería: dejar el archivo **fuera** de `SNFCert.lean` (en `experiments/` o sin importar), con `sorry` solo ahí, y reportar «no logrado» con las piezas que sí compilan.
* Nada con `sorry`, `native_decide`, `axiom` entra en módulos alcanzables desde `SNFCert.lean`; `#print axioms` de `lemma51` debe dar solo `propext`, `Classical.choice`, `Quot.sound`.
* No se cambia ningún enunciado existente (`theorem52`, `BCprime_decomp`, …). Todo es aditivo.
* El resultado **no** cierra el hueco de las matrices de Julia (L12) salvo que M6 se haga; y no resuelve la pregunta E1/E2 (qué `B_n(H)` quiere el paper).

## 6. Qué haría falta para S₅/S₆ (para dimensionar, no se promete)
Con `lemma51` y `theorem52`: `BC₂(G) ≃ ⨁_{[H,Y]} B₂(H)/C`. Para que el certificado de S₅/S₆ sea un teorema sobre `BC₂(G)`, hay que ligar la matriz de Julia a esa presentación (L12):
las clases `[H,Y]`, los estabilizadores `N(H) ∩ N(Y)` y su acción sobre `Ĥ` (los calcula GAP en `bc_structure.g`) se darían como **datos con comprobación en el kernel** (que son subgrupos, que las clases cubren, etc.).
Es trabajo por grupo y de volumen: se decide tras M5 con la medida del costo de S₃.

## Resultado (22 nov 2026)

**Hecho (probado en Lean, solo axiomas `propext`, `Classical.choice`, `Quot.sound`; CI 14/14, 248 declaraciones auditadas por el gate de axiomas):**

| hito | archivo | resultado |
|---|---|---|
| M1 | `SNFCert/Roadmap/Lemma51Def.lean` | `BnOK`, `BnGen`, `RelB`, `relB`, `relCHY`, `BnQuot`; `padOf`, `strip`, `symOfPad` y sus lemas |
| M2 | `Lemma51Maps.lean` | `F` (paper (5.4)): independencia de `g` (`eP_indep`), `Fmap_relBC` (respeta (C), (V), (4.1), (B2′)) |
| M3–M4 | `Lemma51.lean` | `G` respeta (V), (D), (B) y `(C_{(H,Y)})`; composites identidad; **`lemma51`** |
| M5 | `Lemma51Assembly.lean` | **`BCprime_strong`** y **`BC_strong : BC_n(G) ≃ ∏_{[H,Y]} B_n(H)/(C_{(H,Y)})`** |

Tamaño real: 775 líneas en 4 archivos (mi estimación del plan sumaba 450–750). Lo delicado, como se previó, fue la plomería (cociente por `comap`, multiconjuntos); no hubo matemática nueva.
Wiring: `SNFCert.lean` importa `Lemma51Assembly`; entradas R152–R160 en `docs/guide/research/review_packet.md` (el gate de cobertura pasa).

**Comprobaciones hechas (aparte de la compilación):**
* `RelB` coincide relación a relación con `bn_quotient` de Julia (`bc/BurnsideC.jl`, líneas 440–483 del commit local `055d1b5`): generadores = multiconjuntos de tamaño `n` que generan todo `Ĥ`
  (ceros permitidos); para cada par de posiciones: par de ceros se omite; iguales no nulos: `(b,b,…)=(0,b,…)` y, si `2b=0`, también (V); distintos no nulos: (V) si suman 0 y (B) con
  `β₁[i]=a−b`, `β₂[j]=b−a`; entradas distintas con un cero: ninguna relación. `(C_{(H,Y)})` por los generadores de la imagen del estabilizador (generan lo mismo que todos los `g`).
* A mano, `C₃` (`n=2`): `RelB` da `ℤ` (`BC₂(C₃)=ℤ`, valor del paper); `S₃`: la clase `[C₃,C₃]` da `ℤ/2` y `[C₂,C₂]` da `0` (coincide con los bloques de Julia, `guided_bc_s3_2026_11_17`).

**Lo que NO está hecho / NO se afirma:**
* L12: la identificación de las matrices por bloques de Julia (S₅, S₆) con `BnQuot`. Hace falta, por grupo: la lista de clases `[H,Y]` y que es completa, los estabilizadores `N(H) ∩ N(Y)` y su acción sobre `Ĥ`, y el iso de `BnGen H n` con la lista de generadores de Julia (caracteres explícitos).
  Con la maquinaria de `bridge_general` (B3, B4) es el trabajo de «un modelo reducido por representantes» (OQ-A11), de días a semanas por grupo; no se intentó.
* Que `RelB` sea el `B_n(H)` que el paper tiene en mente: coincide con la prueba del Lema 5.1 y con Julia, pero el (B) impreso en §3 dice otra cosa (R4 E1–E2). Es una **decisión de lectura del estudiante** (packet R154; **aprobada el 22 nov 2026**) y una pregunta a los autores. Contraste con KPT [7]: `RelB` = su subsistema `k = 2`; no se comparó con sus relaciones `k ≥ 3`.
* `n = 0`; ninguna instancia concreta; nada sobre `H = 1` (excluido por hipótesis en `lemma51`).
* Nada de esto fue revisado por una persona ni auditado por otra IA.
