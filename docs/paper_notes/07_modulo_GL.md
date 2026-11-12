# 7. El módulo de `GL_r(𝔽_p)`: hacia el Problema 6.1

Este archivo cubre teoría que **no está** en `01`–`05`: representaciones de grupos finitos no
abelianos (necesaria porque, a partir de aquí, el grupo que actúa, `GL_r(𝔽_p)`, ya no es
abeliano, a diferencia de todo lo anterior). Sigue las mismas convenciones de etiquetado que el
resto de la guía (ver `00` §"Convenciones de etiquetado"): **[P]** paper, **[C]** calculado por
código, **[D]** deducción propia o hecho estándar, **[H]** heurística. Motivación: es la línea de
trabajo que Tschinkel pidió explorar en la primera reunión, y **no aparece en el paper** (es el
Problema 6.1, abierto).

Léase después de `02` (en particular §6.1 del paper) y de `01` §2 (acción de `N_G(H)` sobre
`H^∨`, que aquí se generaliza). Nivel: se asume manejo de `01`–`04`, y se introduce desde cero
todo lo de teoría de representaciones de grupos no abelianos que haga falta (caracteres,
tabla de caracteres, inducción), citando sin demostrar los hechos más profundos
(representaciones de `GL_2(𝔽_q)`), igual que el paper mismo cita `[7]`,`[8]`,`[11]`,`[12]`
sin reprobarlos.

---

## 0. Qué está resuelto, qué está calculado, qué sigue abierto

Para no perderse en el detalle: esto es lo que hay, de más sólido a más especulativo.

| # | afirmación | estado |
|---|---|---|
| 1 | `Aut(G)=GL_r(𝔽_p)` actúa sobre **todo** `BC_n(G)`, no sumando por sumando | **[D] demostrado**, §2 |
| 2 | la pieza de dimensión `m` de la fórmula (6.1) es un módulo **inducido** desde un parabólico | **[D] demostrado**, §3–§4 |
| 3 | para `p=2,r=2,n=2`: `B_2(𝔽_2^2)` ≅ módulo natural de `GL_2(𝔽_2)` (autodual) | **[C] calculado y verificado dos veces** (aquí a mano, y por computadora), §6 |
| 4 | para `p=3,r=2,n=2`: el módulo de rango 7 se parte como (Steinberg-torcido)⊕(serie principal) | **[C] calculado y verificado por caracteres ordinarios**, §7 |
| 5 | para `p=5,r=2,n=2`: `(ℤ/5)^2` (no fiel, factoriza por el carácter cuadrático) más `ℤ^{46}` (2 Steinberg-torcidos + 5 series principales), sin partirse | **[C] calculado y verificado**, §8 |
| 6 | para `p=2`: `B_n(𝔽_2^n)` es el módulo de Steinberg de `GL_n(𝔽_2)` | **[C] verificado para `n=2,3,4`**, conjetura general, §10 |
| 7 | forma general de la pieza inducida para `r,m` arbitrarios | **abierto**, solo se probaron los tres casos de arriba |
| 8 | estructura de anillo de `BC_*(𝔽_p^r)` | **abierto**, ni planteado computacionalmente |
| 9 | patrón entre distintos `p` | **abierto**. Hay regularidades empíricas (torsión, §11) y una pista sin probar sobre el género de `X_0(p)`, no un patrón demostrado |

Todo lo de esta guía vive en el código en `gl_module_notes.md` (la deducción original, en
inglés, sin revisar por nadie más en el momento de escribirse), `gl_module_codex_report.md`
(los datos crudos y el caso `p=2`/`p=3` en bruto), `gl_classify_p3.jl` +
`gl_classify_p3_output.txt` (la clasificación del caso `p=3`), y `gl_action_p5.jl` +
`gl_classify_p5.jl` (el caso `p=5`, hecho después e independientemente de los anteriores).
`REPORT.md` tiene el resumen para un lector externo.
Esta guía es la versión con todos los pasos intermedios.

---

## 1. Recordatorio: fórmula (6.1) para `G` abeliano

**[P, paper §6.1]** Si `G` es abeliano, el Teorema 5.2 colapsa (ver `02` §6) porque la
conjugación en `G` es la identidad: `Z_G(H)=G` para todo `H≤G`, así que `Y` recorre **todos**
los subgrupos entre `H` y `G` sin ningún cociente, y cada clase de conjugación `[H,Y]` es un
singulete (no hay nada que identificar). Queda

    BC_n(G) = ⊕_{H'⊆G} ⊕_{H''⊆H'} B_n(H'')                        (6.1)

suma directa sobre **todos** los pares de subgrupos `H''⊆H'⊆G` (no sobre clases: aquí cada par
ya es su propia clase). Nótese que la variable de sumación externa del paper, escrita `H'` en
(6.1), hace el papel de `Y` en la notación del Teorema 5.2, y la interna, `H''`, el de `H`.

**[D, verificado con el código]** Para `G=𝔽_p^r`, tomamos `H'=H''=G` (la pieza "de arriba del
todo", donde vive la información más rica): esa pieza es simplemente `B_n(G)` sin cociente
alguno. Es el sumando que se estudia en el resto de esta guía.

---

## 2. `Aut(G)` actúa sobre `H^∨`: generalizando `01` §2

Recordemos `01` §2: para `H≤G` abeliano, cada `g∈N_G(H)` induce `φ_g∈Aut(H)`
(`φ_g(h)=g h g⁻¹`), y la acción inducida sobre caracteres es

    (b^{φ_g})(h) = b(φ_g⁻¹(h)).

La demostración de que esta acción **preserva las relaciones (V), (B), (B2′)** (clave para que
la conjugación baje a un cociente bien definido, Lema 5.1 del paper) **nunca usa que `φ_g` sea
interior**. Solo usa que `φ_g` es un automorfismo de `H` (lineal, biyectivo). Por tanto:

**Lema (generalización trivial de `01` §2) [D].** Para **cualquier** `φ∈Aut(H)` (no solo los
inducidos por conjugación desde `G`), la fórmula `(b^φ)(h):=b(φ⁻¹(h))` define una acción de
`Aut(H)` sobre `H^∨` que preserva (V), (B), (B2′). *Prueba*: idéntica a la de `01` §2,
sustituyendo `φ_g` por `φ` en cada paso, la linealidad y biyectividad de `φ_g` (las únicas
propiedades usadas) las tiene cualquier automorfismo. ∎

**Coordenadas.** Fijando una base de `H≅𝔽_p^r`, `Aut(H)=GL_r(𝔽_p)`, y una base dual de
`H^∨≅𝔽_p^r`. Si `φ` es la multiplicación por una matriz `M` (vectores columna), la acción
inducida sobre `H^∨` (también vectores columna, en la base dual) es por la matriz
**contragrediente** `M^{-T}` (inversa transpuesta): es la fórmula estándar de cómo actúa un
grupo sobre el dual de una representación. Esto es exactamente la convención que ya exige
`char_perm` en el código (`04` §…, y `BurnsideC.jl`): la función espera recibir `M^{-T}`, no
`M`. Aquí es donde eso viene de.

---

## 3. `Aut(G)` actúa sobre **todo** `BC_n(G)`, no sumando por sumando

**Proposición [D].** Sea `G=𝔽_p^r`. `Γ:=Aut(G)=GL_r(𝔽_p)` actúa sobre `BC_n(G)` completo (la
suma directa entera de (6.1)), permutando los sumandos `B_n(H'')` según la acción de `Γ` sobre
subgrupos, y actuando dentro de cada sumando por la acción de §2 restringida al estabilizador
de `H''`.

*Prueba.* Un generador de `SC_n(G)` antes de tomar el cociente de Möbius es un símbolo
`(H',H'',β)` con `H''⊆H'⊆G` y `β` una tupla de caracteres de `H''` que generan `(H'')^∨`. Para
`φ∈Γ`, definimos `φ·(H',H'',β) := (φ(H'), φ(H''), β∘φ⁻¹)`. Esto:
1. Preserva "`H''⊆H'`" y "`β` genera `(H'')^∨`" (`φ` es biyectiva, `β∘φ⁻¹` genera sii `β`
   genera, por la misma cuenta que en el Lema de §2).
2. Preserva las relaciones que definen `B_n(H'')` (V), (B), (B2′), por el Lema de §2 aplicado
   a `H=H''`.
3. No hay relación de conjugación (C) que preservar aquí: para `G` abeliano (C) ya es vacía
   (es la relación que en el caso general identifica `β` con `β^g` para `g∈N_G(H)∩N_G(Y)`, y en
   `G` abeliano todo elemento centraliza a `H`, así que esa acción ya es trivial *antes* de
   introducir `Aut(G)`. Es una simetría **distinta**, no capturada por (C)).

Como `φ` respeta el conjunto de generadores y todas las relaciones definitorias, desciende a
un automorfismo del grupo abeliano `BC_n(G)`, y `φ↦(esa acción)` es un homomorfismo `Γ→Aut(BC_n(G))`
(la composición de símbolos se preserva porque `(φψ)(H')=φ(ψ(H'))` etc.). ∎

**Por qué importa.** Formula (6.1) es una suma sobre pares `(H',H'')` *individuales*, no sobre
clases, a diferencia del caso general, donde `G` mismo ya identificaba clases de conjugación.
`Γ=GL_r(𝔽_p)` es exactamente la simetría adicional que (6.1), tal como está escrita, no ve: dos
pares `(H'_1,H''_1)` y `(H'_2,H''_2)` con `H'_1≇H'_2` (como subespacios abstractos, ignorando
cuál es cuál dentro de `G`) dan sumandos *isomorfos* pero (6.1) los trata como sumandos
distintos de la suma directa. `Γ` es la simetría que los identifica.

---

## 4. La pieza de dimensión `m` es un módulo inducido

Fijemos la dimensión `m = dim(H'') sobre 𝔽_p` (con `H'=H''=G`, o sea la pieza de arriba de
(6.1) en el caso `H''=G`, o más generalmente la suma con **una sola copia** de `B_n(H'')` por cada
`H''` de dimensión `m` fija).

> **Corrección (11 nov 2026, hallazgo M2 de la auditoría de Codex; pendiente de revisión del estudiante).**
> Lo que sigue (§4.1–§4.3) vale para `⊕_{H''} B_n(H'')` con una copia por `H''`. **No** vale tal cual para la
> pieza de (6.1), que suma sobre los **pares** `(H', H'')` con `H''≤H'≤G`: el bloque `E` del parabólico fija `H''`
> punto a punto pero **permuta** los `H'⊇H''`. Ver la nota al final de §4.3 para la fórmula correcta.

### 4.1 El subgrupo parabólico

**Definición [D, estándar].** Fijado un subespacio `W≤𝔽_p^r` de dimensión `m`, el
**parabólico** `P_m := Stab_Γ(W) = {g∈Γ : gW=W}` (estabiliza `W` como conjunto, no
necesariamente punto a punto). En una base que empieza con una base de `W`, `P_m` es el grupo
de matrices en bloques

    P_m = { [[A, B], [0, E]] : A∈GL_m(𝔽_p), E∈GL_{r-m}(𝔽_p), B∈𝔽_p^{m×(r-m)} }.

(Bloque `(2,1)` cero: para que `g` mande `W`, las primeras `m` coordenadas, dentro de sí
misma.) Su orden es `|GL_m(𝔽_p)|·|GL_{r-m}(𝔽_p)|·p^{m(r-m)}`.

**Transitividad [D, estándar de álgebra lineal].** `Γ=GL_r(𝔽_p)` actúa **transitivamente**
sobre los subespacios de dimensión `m` fija (todo subespacio de dimensión `m` se completa a
una base, y hay una matriz invertible que manda una base fija a cualquier otra). El
estabilizador de un `W` concreto es (conjugado a) `P_m`. Por el teorema órbita-estabilizador,
el número de tales subespacios es `[Γ:P_m]`.

### 4.2 El radical unipotente fija `W` punto a punto

**Definición.** El **radical unipotente** de `P_m` es `U_m := {[[I_m, B],[0, I_{r-m}]] : B∈𝔽_p^{m×(r-m)}}`
(los elementos de `P_m` con bloques diagonales iguales a la identidad). `|U_m|=p^{m(r-m)}`.

**Lema [D, cálculo directo].** `U_m` fija `W` **punto a punto** (no solo como conjunto).

*Prueba.* Un vector de `W` es `w=(x,0)ᵀ` con `x∈𝔽_p^m`. Para `g=[[I,B],[0,I]]∈U_m`:
`g·w = (I·x + B·0,  0·x + I·0) = (x,0) = w`. ∎

Esto es exactamente el cálculo en bloques que se hizo a mano antes de escribir cualquier
código (`gl_module_notes.md` §3).

### 4.3 Inflación y módulo inducido

Como `U_m` actúa trivialmente sobre `H''=W≅𝔽_p^m`, la acción de `P_m` sobre `B_n(W)` (via §2,
restringida a `P_m`) se **factoriza** por el cociente `P_m/U_m ≅ GL_m(𝔽_p)×GL_{r-m}(𝔽_p)`
(los bloques diagonales). Si además solo nos importa la acción de `GL_m(𝔽_p)` (el bloque `A`,
el bloque `E` actúa trivialmente sobre `W` también, ya que ni siquiera toca las primeras `m`
coordenadas), `B_n(W)` es un `P_m`-módulo **inflado** desde un `GL_m(𝔽_p)`-módulo, la
terminología estándar para "un módulo de un cociente `P_m/U_m` visto como módulo de `P_m` vía
la proyección".

**Proposición [D].** La suma `⊕_{H'' de dim m} B_n(H'')` (con `Γ` actuando por §3, permutando
los `H''` transitivamente por §4.1) es, como `Γ`-módulo,

    Ind_{P_m}^{Γ}( infl_{P_m/U_m}^{P_m} B_n(𝔽_p^m) )

donde `Ind` es la representación **inducida**: dado un `P`-módulo `M` (`P≤Γ`), `Ind_P^Γ(M)` es
el `Γ`-módulo `{f:Γ→M tales que f(pg)=p·f(g) para todo p∈P}` con `Γ` actuando por traslación a
la derecha, `(γ·f)(g):=f(gγ)`, y tiene dimensión `[Γ:P]·dim(M)`. *Justificación*: esto es
exactamente la construcción estándar de "inducir desde el estabilizador de un punto de una
acción transitiva", la misma idea que un módulo de permutación `Γ/P` es `Ind_P^Γ(trivial)`,
solo que aquí, en vez de "trivial", inducimos el `P_m`-módulo genuino (no trivial) `B_n(𝔽_p^m)`.

**Advertencia importante [D]** (la que casi se me escapa al escribir `gl_module_notes.md`):
`dim(Ind_P^Γ(M)) = [Γ:P]·dim(M)` **siempre**, para cualquier `P`-módulo `M` de esa
dimensión, es una identidad automática de conteo, no depende de *cuál* módulo `M` es. Así que
verificar que las dimensiones de (6.1) cuadran (lo cual siempre es cierto, trivialmente, contando
subespacios) **no prueba nada** sobre la Proposición de arriba: solo la estructura del módulo
en sí (no su dimensión) la distingue de cualquier otra cosa de la misma dimensión. Por eso hace
falta calcular matrices explícitas (§6, §7), no solo contar.

**Corrección: la fibra de los `H'` (11 nov 2026, M2; pendiente de revisión del estudiante).** Para la pieza completa
de (6.1) con `dim H''=m`, la fibra sobre un `H''=W` fijo no es `B_n(W)` sino
`B_n(W) ⊗ ℤ[{H' : W≤H'≤G}] = B_n(W) ⊗ ℤ[Sub(G/W)]`, y `P_m` actúa en el segundo factor a través del bloque
`E∈GL_{r-m}(𝔽_p)` (que permuta los subespacios de `G/W ≅ 𝔽_p^{r-m}`); `U_m` sigue actuando trivialmente en los dos
factores. La fórmula correcta es

    ⊕_{dim H''=m, H''≤H'≤G} B_n(H'')  ≅  Ind_{P_m}^{Γ}( B_n(𝔽_p^m) ⊗ ℤ[Sub(𝔽_p^{r-m})] ),

inflado desde el Levi `GL_m×GL_{r-m}`. *Por qué la versión sin la fibra es falsa:* `G=𝔽_2^3`, `n=1`, `m=1`: hay 7
rectas `H''` y 5 subespacios `H'` que contienen a cada una (ella misma, 3 planos, `G`), y `B_1(𝔽_2)=ℤ`, así que la
pieza tiene rango `35`; `Ind_{P_1}^Γ(B_1(𝔽_2))` tiene rango `7`. Y la acción en la fibra no es trivial: la matriz que
intercambia `e_2` y `e_3` fija `⟨e_1⟩` e intercambia los planos `⟨e_1,e_2⟩` y `⟨e_1,e_3⟩`, así que tampoco sirve
«multiplicar por 5». Los cálculos de §6–§7 son del bloque de arriba (`H''=H'=G`) y no dependen de esto.

---

## 5. Repaso mínimo de teoría de caracteres no abeliana

Necesario a partir de aquí porque `GL_2(𝔽_3)` (§7) no es abeliano. Todo lo de `01` §1 solo
cubre grupos abelianos. **[D, estándar, ver p.ej. Serre, *Linear Representations of Finite
Groups*, o Fulton–Harris, *Representation Theory*, cap. 1–2. No se reprueba aquí, igual que el
paper cita `[7]`,`[8]` sin reprobarlos]**.

* Una **representación** (compleja o racional) de un grupo finito `Γ` es un homomorfismo
  `ρ:Γ→GL(V)`, `V` un espacio vectorial de dimensión finita. Es **irreducible** si `V` no tiene
  subespacio propio no nulo invariante.
* El **carácter** de `ρ` es `χ_ρ(g):=tr(ρ(g))`. Es una **función de clase**
  (constante en clases de conjugación): `χ_ρ(hgh⁻¹)=χ_ρ(g)`.
* **Relaciones de ortogonalidad**: si `χ,χ'` son los caracteres de dos irreducibles no
  isomorfos, `⟨χ,χ'⟩:=(1/|Γ|)·Σ_{g∈Γ} χ(g)·conj(χ'(g)) = 0`, y `⟨χ,χ⟩=1` para `χ`
  irreducible. Sumando por clases de conjugación (`χ` es constante en cada una):
  `⟨χ,χ'⟩=(1/|Γ|)·Σ_{clases C} |C|·χ(g_C)·conj(χ'(g_C))` (`g_C` un
  representante de `C`).
* **Consecuencia práctica** (la que se usa en §7): dado un carácter `χ` de una representación
  *cualquiera* (no necesariamente irreducible) y la tabla de caracteres irreducibles
  `χ_1,…,χ_k` de `Γ`, la multiplicidad de `χ_i` en `χ` es exactamente `⟨χ,χ_i⟩`, y
  `χ = Σᵢ ⟨χ,χᵢ⟩·χᵢ`. Esto es lo que hace `gl_classify_p3.jl`: calcula `χ` de nuestro
  módulo de rango 7 (las trazas de las matrices de acción en cada clase), calcula la tabla de
  caracteres de `GL_2(𝔽_3)` directamente (no la busca en una librería), y aplica esta fórmula.
* Para una representación **real o racional** (caso de todo lo que aparece aquí: todas
  nuestras matrices son enteras), `χ(g)` es siempre real, y se cumple `χ(g)=χ(g⁻¹)` para todo
  `g` (hecho estándar: los valores propios de `ρ(g)` son raíces de la unidad, los de `ρ(g⁻¹)`
  son sus inversos = sus conjugados, así que `χ(g⁻¹)=conj(χ(g))=χ(g)` si `χ(g)` es real).
  **Esto se usa en §7 para resolver una sutileza de convención**, ver ahí.

---

## 6. El caso `p=2`: verificación a mano, dos veces

### 6.1 La pieza `B_2(𝔽_2^2)=(ℤ/2)^2`, ya calculada en `03` §1.4

Esto **ya está en la guía** (`03` §1.4, con otro propósito: ahí se calculan cocientes por
subgrupos de `Aut`). Recordemos el cálculo: `H^∨={0,a,b,c}` (`a+b=c`), generadores de
`B_2(H)` antes de cociente: `p=(a,b)`, `q=(a,c)`, `r=(b,c)` (pares de caracteres no nulos
distintos que generan). Relación (B) da `p=r+q`, `q=r+p`, `r=q+p`. Sumando dos de ellas,
`2r=0` (análogo para `p,q`). Resultado: `B_2(H)≅(ℤ/2)^2`, generado por `p,q` (con `r=p+q`).
**Esta vez no cocientamos por ningún subgrupo de `Aut(H)`**: queremos la acción de
`Γ=Aut(H)=GL_2(𝔽_2)` **completa** sobre esta pieza, no un cociente por ella.

### 6.2 La acción explícita de los generadores de `Γ≅𝔖_3`

`Γ` permuta `{a,b,c}` como `𝔖_3` (es el isomorfismo clásico `GL_2(𝔽_2)≅𝔖_3`, viendo `Γ` actuar
sobre los 3 vectores no nulos de `𝔽_2^2`). Tomamos generadores estándar
`T=[[1,1],[0,1]]`, `S=[[0,1],[1,0]]`
(ambos de orden 2, junto con `D=I` para `p=2`, ya que la única matriz diagonal invertible sobre
`𝔽_2` es la identidad. Por eso hace falta agregar `S`, ver `REPORT.md` "corrección al conjunto
generador"). Por §2, la acción sobre `H^∨` es por la matriz contragrediente `M^{-T}`. Como `T,S`
son involuciones, `M^{-T}=M^{T}` para ambas (`M^{-1}=M`).

Un cálculo directo (que el código hace, y que aquí se puede repetir a mano en 2 líneas dado que
el grupo tiene 6 elementos) da la permutación de `{a,b,c}` inducida por cada generador, y por
tanto de `{p,q,r}` (cada uno es un par no ordenado de dos de `a,b,c`, así que la permutación
de `{p,q,r}` es la **misma** permutación de `𝔖_3` que la de `{a,b,c}`, solo que actuando
sobre "el elemento que falta" (`p` corresponde al par `{a,b}`, o sea "falta `c`"). Resultado
(coincide con `gl_action_output.txt`): en la base `(p,q)` de `(ℤ/2)^2` (recordando `r=p+q`),

    R_T = [[0,1],[1,0]],   R_D = I,   R_S = [[1,0],[1,1]].

### 6.3 Es el módulo natural, y por unicidad, también su contragrediente

**Afirmación [C, verificada dos veces].** `(R_T,R_D,R_S)` es (conjugada a) la representación
**natural** de `GL_2(𝔽_2)` sobre `𝔽_2^2` (es decir, `g↦g` mismo, la acción tautológica por
multiplicación de matrices), con el intertwiner `W=[[1,1],[1,0]]`:
`R_g = W·g·W^{-1}` para `g=T,D,S` (chequeo directo: `R_T=WTW^{-1}`, etc., verificado en
`gl_action_output.txt` y reproducido con matrices `2×2` a mano aquí).

Por otro lado, `REPORT.md` y `gl_module_codex_report.md` afirman que el módulo es (isomorfo a)
la **contragrediente** del módulo natural (`g↦g^{-T}`), no el módulo natural mismo. **Las dos
afirmaciones son compatibles, no contradictorias**: el módulo natural de `GL_2(𝔽_2)` es
**autodual**. Razón corta **[D]**: sobre `𝔽_2`, `GL_2(𝔽_2)≅𝔖_3` tiene exactamente dos clases de
elementos "`2`-regulares" (de orden coprimo con `2`): la identidad y los dos elementos de
orden `3`. Por la teoría de representaciones modulares (número de irreducibles sobre la
clausura algebraica de `𝔽_2` = número de clases `2`-regulares), hay exactamente **dos**
representaciones sobre la clausura algebraica de `𝔽_2` irreducibles: la trivial (dimensión 1) y otra de dimensión 2,
que debe ser (la extensión de escalares de) nuestro módulo natural, ya irreducible sobre
`𝔽_2` mismo (confirmado por computadora: `MTX.CompositionFactors` da un único factor,
irreducible, dimensión 2 (ver `REPORT.md` "On tooling"). La dual de un irreducible es
irreducible de la misma dimensión, así que la dual de nuestro (único) irreducible de
dimensión 2 tiene que ser **él mismo**. De ahí que "es el módulo natural" y "es la
contragrediente del módulo natural" sean la misma afirmación aquí.

### 6.4 Una sutileza de convención (composición de matrices), resuelta

Al re-verificar esto con más cuidado (ver `CODEX_LOG.md`, local) surgió una pregunta: ¿la
asignación `g↦R_g` de arriba es un homomorfismo genuino (`R_{gh}=R_gR_h`) o un
**anti-homomorfismo** (`R_{gh}=R_hR_g`, que aparece de forma natural con convenciones de
vector fila/columna cruzadas)? Para `p=2` (§6.2), **ambas convenciones resultan consistentes**
sobre las 6 matrices del grupo completo (verificado por cerradura, cero contradicciones en
ambos sentidos). La razón **[D]** es un hecho general sobre presentaciones con solo
generadores de orden 2: si `T,S` son ambos involuciones y `A:=R_TR_S`, entonces
`R_SR_T = R_T^{-1}AR_T` (conjugado de `A` por la involución `R_T`, usando `R_T^{-1}=R_T`), y
conjugados tienen el mismo orden, así que el relator `(TS)^3=1` se satisface para
`R_TR_S` si y solo si se satisface para `R_SR_T`, y las dos convenciones no se pueden
distinguir con esta presentación. **Para `p=3` esto deja de ser cierto** (uno de los tres
generadores, `T`, tiene orden 3, no 2), y de hecho ahí las dos convenciones sí difieren, ver
§7.2. Ninguna de las dos cosas afecta la clasificación final (§6.3, §7.3–§7.4), por la propiedad de
caracteres reales de §5.

---

## 7. El caso `p=3`: de "no identificado" a clasificado

### 7.1 Qué se sabía antes de esta guía

`gl_module_codex_report.md` (Prioridad 2) calculó, para `p=3,r=2,n=2`, que la pieza superior
`B_2(𝔽_3^2)≅ℤ^7` (rango 7, sin torsión: a diferencia de `p=2`, aquí no hay cociente finito de
por medio, es un `ℤ`-módulo libre) y las matrices `7×7` explícitas de la acción de `T,D,S`
(generadores de `GL_2(𝔽_3)`, orden 48), con un certificado de forma normal de Smith. Pero no
identificó el módulo con ninguna representación con nombre, resultado honesto, no forzado.

### 7.2 Reconstrucción de todo el grupo por cerradura

**[C, hecho en esta guía, `gl_classify_p3.jl`].** Partiendo únicamente de las tres matrices
`RT,RD,RS` (enteras, `7×7`) y los generadores abstractos `T,D,S` de `GL_2(𝔽_3)`, se reconstruye
el grupo completo (orden 48) por cerradura (BFS): empezando en la identidad, se van
multiplicando por los 6 generadores/inversos, llevando en paralelo el producto de matrices `R`
correspondiente, y se comprueba que **cada elemento del grupo recibe la misma matriz `R` sin
importar por qué camino se llegó a él**. Resultado: **cero contradicciones en los 48
elementos**, con la convención `R_{gh}=R_hR_g` (anti-homomorfismo). Con la convención
`R_{gh}=R_gR_h` se obtienen **40 contradicciones**. Esto:
1. Confirma (de forma más fuerte que cualquier chequeo de relatores sueltos) que las matrices
   sí definen una representación genuina (aunque con la convención "opuesta" a la que describe
   la prosa del reporte original: ver `REPORT.md`, "Una corrección de orden de composición").
2. No afecta la clasificación de abajo, por la propiedad `χ(g)=χ(g^{-1})` de caracteres reales
   (§5): el carácter de un anti-homomorfismo `ρ` coincide con el de la representación genuina
   `g↦ρ(g^{-1})`.

### 7.3 Clasificación por caracteres ordinarios

Con la representación confirmada, se calculan las trazas `χ(g)` en un representante de cada
una de las 8 clases de conjugación de `GL_2(𝔽_3)` (órdenes de elemento `1,6,2,3,4,8,8,2`), y
se calcula la tabla de caracteres de `GL_2(𝔽_3)` **directamente** (no se busca en una
librería). Aplicando la fórmula de §5:

**Resultado [C].** `χ` se parte como `1·χ_6 + 1·χ_8` (multiplicidad 1 cada uno), con `χ_6` de
grado 3 y `χ_8` de grado 4 (`3+4=7`, cuadra). Es decir: **el módulo de rango 7 es la suma
directa de exactamente dos irreducibles**, uno de dimensión 3 y otro de dimensión 4, no es
irreducible él mismo (`⟨χ,χ⟩=2`, no 1).

### 7.4 Identificando los dos irreducibles: clasificación de `GL_2(𝔽_q)`

**[D, estándar, ver p.ej. Bonnafé, *Representations of `SL_2(𝔽_q)`*, o Digne–Michel,
*Representations of Finite Groups of Lie Type*, cap. 15, citado sin reprobar, como el resto de
la representación de grupos de tipo Lie en esta guía]**. Los irreducibles ordinarios de
`GL_2(𝔽_q)` (`|GL_2(𝔽_q)|=q(q-1)^2(q+1)`, aquí `q=3`, orden 48) se parten en 4 familias, según
el subgrupo de Borel `B` (triangular superior) y el toro `𝕋≅𝔽_q^××𝔽_q^×` (uso `𝕋`, no `T`,
para no chocar con el generador `T` de §6–§7):

| familia | cuántas | dimensión | construcción |
|---|---|---|---|
| lineales | `q-1` | `1` | `χ∘det`, `χ` carácter de `𝔽_q^×` |
| Steinberg-torcidos | `q-1` | `q` | `Ind_B^{GL_2}(χ,χ)` (reducible) `= (χ∘det) ⊕ St⊗(χ∘det)` |
| serie principal | `C(q-1,2)` | `q+1` | `Ind_B^{GL_2}(χ_1,χ_2)`, `χ_1≠χ_2` (irreducible), módulo el intercambio de Weyl `χ_1↔χ_2` |
| cuspidales | `q(q-1)/2` | `q-1` | asociadas a caracteres del toro no partido `𝔽_{q^2}^×`, no fijos por Frobenius, **no se construyen aquí** (necesitan Deligne–Lusztig, se citan, no se derivan) |

Para `q=3`: `q-1=2` lineales (grado 1), `2` Steinberg-torcidos (grado `q=3`), `C(2,2)=1`
serie principal (grado `q+1=4`), `(9-3)/2=3` cuspidales (grado `q-1=2`). Grados totales:
`1,1,3,3,4,2,2,2`, **coincide exactamente** con lo que da la tabla de caracteres calculada por
computadora (`1,1,2,2,2,3,3,4`, mismo multiconjunto). Como solo hay **una** representación de
grado 4 (`GL_2(𝔽_3)` tiene una sola serie principal, ya que solo hay una pareja
`{χ_1,χ_2}` con `χ_1≠χ_2` en un grupo de dos caracteres), el constituyente de grado 4 de
nuestro módulo **tiene que ser** esa serie principal `Ind_B^{GL_2}(1,χ)`
(`χ` el carácter no trivial de `𝔽_3^×≅ℤ/2`). El constituyente de grado 3 es **uno de los dos**
Steinberg-torcidos, cuál exactamente no se determinó más allá de sus valores de carácter
concretos (`gl_classify_p3_output.txt`). Ambos actúan trivialmente sobre el centro
`{±I}`, así que esa comprobación no los distingue (sí los distingue su valor en las clases de
orden 8 y en la clase de orden 2 no central).

**Comprobación cruzada con el centro [D+C].** `Ind_B^{GL_2}(χ_1,χ_2)` actúa sobre un
escalar central `λI` por el escalar `χ_1(λ)χ_2(λ)`. Para nuestra serie principal
(`χ_1=1,χ_2=χ`), en `λ=-1`: escalar `=χ(-1)=-1`. El carácter calculado da, en la clase
central `{-I}`, el valor `-4` para el constituyente de grado 4, es decir, `-4/4=-1`,
exactamente el escalar esperado. Coincide.

### 7.5 Resumen del caso `p=3`

    B_2(𝔽_3^2) ≅ ℤ^7  ≅ (Steinberg-torcido, dim 3)  ⊕  (serie principal única, dim 4)

como `GL_2(𝔽_3)`-módulo (representación ordinaria, característica 0. **No** es una pregunta
de característica `p` definitoria, a diferencia de "`Sym^k`/`Λ^k` del módulo natural" que sí lo
son, y por eso el barrido de dimensiones de Prioridad 3, que comparaba con esas construcciones de
característica `p`, no había encontrado nada: estaba buscando en el lugar equivocado de teoría
de representaciones para este módulo en concreto, que resulta ser de tipo característica-0).

---

## 8. El caso `p=5`: torsión, y un módulo que no se parte

**Contexto (2026-09-28).** `gl_action.jl`'s `run_action(p, cert)` ya estaba escrita de forma
genérica en `p` (§7 solo la corrió para `p=2,3`). Correrla con `p=5` es directa: `GL_2(𝔽_5)`
tiene orden 480, y el cómputo completo (generadores, certificado de Smith, `1440/1440`
chequeos de composición) termina en menos de 5 segundos.

### 8.1 Aquí el módulo tiene torsión, y no se parte

A diferencia de `p=2,3`, aquí `B_2(𝔽_5^2)=(ℤ/5)^2×ℤ^{46}`. Comprobación directa sobre las
matrices de acción: las coordenadas de torsión **nunca** reciben aportes de las coordenadas
libres (para las tres matrices `R_T,R_D,R_S`), pero las coordenadas libres **sí** pueden
recibir aportes de las de torsión. Es decir: `(ℤ/5)^2` es un **submódulo** invariante, pero la
extensión no se parte como suma directa, así que `ℤ^{46}=B_2(𝔽_5^2)/(ℤ/5)^2` es un **cociente**
bien definido, no un submódulo. Cada pieza se clasifica por separado abajo (esto no determina
la clase de extensión que las pega, esa pregunta queda abierta).

### 8.2 El submódulo de torsión `(ℤ/5)^2`, módulo 5

Verificado sobre los 480 elementos del grupo (no solo los generadores), cero contradicciones.
**No** es el módulo natural ni su dual: dos de los tres generadores (`T` y `S`) actúan como la
identidad. Probé directamente la hipótesis de que la acción factoriza por el carácter
cuadrático del determinante (identidad cuando `det(g)` es residuo cuadrático módulo 5, un
mismo involutivo fijo cuando no lo es), y se confirmó exactamente, verificado sobre el grupo
completo. Es un tipo de respuesta distinto a `p=2,3`: no es fiel ni irreducible, la imagen de
toda la representación tiene orden 2.

### 8.3 El cociente libre `ℤ^{46}`, caracteres ordinarios

Mismo método que §7.3 (cerradura completa, trazas, tabla de caracteres de `GL_2(𝔽_5)` calculada
directamente). Descompone como **dos series Steinberg-torcidas distintas** (multiplicidad 1
cada una, dimensión 5) **más cinco series principales distintas** (una con multiplicidad 2,
cuatro con multiplicidad 1, dimensión 6 cada una):
`2·5 + 1·2·6 + 4·1·6 = 10+12+24 = 46` ✓, con `⟨χ,χ⟩=10` (suma de multiplicidades al cuadrado),
consistente. La clasificación general de irreducibles de `GL_2(𝔽_q)` de §7.4 generaliza bien a
`q=5`: `4` lineales, `4` Steinberg-torcidos (grado 5), `6` series principales (grado 6), `10`
cuspidales (grado 4), suma de cuadrados `4+100+216+160=480=|GL_2(𝔽_5)|` ✓. Ninguna de las 10
cuspidales, ni ninguna lineal, aparece en este módulo.

### 8.4 Dos errores reales, encontrados y corregidos en el camino

En GAP, `Z(5)^2` **no** significa "el elemento 2 de `𝔽_5`": significa el generador `Z(5)`
elevado a la segunda potencia (que da 4, si `Z(5)=2`). Esto produjo silenciosamente un
subgrupo de orden 240 en vez de 480, detectado por el mismo chequeo de cerradura completa que
ya había atrapado la sutileza de composición de `p=3` (§7.2). Corregido a `2*Z(5)^0` (el
elemento literal 2). Por separado: la tabla de caracteres ordinaria de `GL_2(𝔽_5)` **no** es
toda racional (a diferencia de la de `GL_2(𝔽_3)`, que lo fue por suerte, no por patrón
general), así que el cómputo de multiplicidades necesitó un paso explícito de reducción a
entero racional antes de que el resultado pudiera salir de GAP. Los dos están documentados en
`gl_classify_p5.jl`.

### 8.5 Resumen

Con tres primos ya no hay ningún patrón visible: `p=2` da un módulo irreducible autodual,
`p=3` da suma directa de dos irreducibles, `p=5` da un submódulo no fiel más un cociente que
se parte en siete constituyentes con una extensión no trivial entre ambos. Archivos:
`gl_action_p5.jl` (acción certificada), `gl_classify_p5.jl` (clasificación de ambas piezas),
y sus salidas. Ver también `REPORT.md`.

---

## 9. Qué falta para el Problema 6.1 en general

Lo hecho aquí son **tres puntos calculados** (`p=2,3,5`, todos con `r=m=2,n=2`) más **una
reducción estructural probada en general** (§3–§4: inducción parabólica). Falta, en orden de
lo más al alcance a lo más difícil:

1. ~~Repetir §7 para más primos~~ **hecho para `p=5`, §8**. Seguir con `p=7,11,…`: la
   maquinaria (cerradura + tabla de caracteres) es la misma, solo cambia el tamaño de
   `GL_2(𝔽_p)` (`p(p-1)^2(p+1)`, crece rápido pero sigue siendo manejable para `p` pequeño).
   Para primos donde el módulo tenga torsión (como `p=5`), hace falta además el chequeo de
   bloque-diagonalidad de §8.1 antes de clasificar por separado.
2. **`r=3`, piezas con `m<r`**: la Proposición de §4 predice que son inducidas desde `P_1` o
   `P_2`, nunca se calculó una matriz explícita para verificarlo en un caso concreto.
3. **Ver si hay un patrón entre los `p`** (¿siempre Steinberg-torcido más algo?, ¿cuál
   Steinberg-torcido exactamente?, ¿depende de `n`?): con tres datos (`p=2,3,5`) todavía no
   hay ninguno visible (ver §8.5). Esto es lo primero que haría falta para no quedarse en
   "casos calculados sueltos" y pasar a "un patrón".
4. **La estructura de anillo** de `BC_*(𝔽_p^r)` (mencionada en el enunciado del Problema 6.1
   del paper): no se ha planteado siquiera computacionalmente.

Nada de esto está hecho (más allá de lo del punto 1 para `p=5`). Se documenta aquí para que
quede claro dónde continuar si se retoma.

---

## 10. La conjetura de Steinberg para `p=2`

**Contexto (2026-10-07).** Al mirar los resultados de `p=2` con ojos nuevos aparece un patrón de
dimensiones: la pieza superior `B_n(𝔽_2^n)` es `(ℤ/2)^{2^{n(n-1)/2}}`, es decir, de dimensión
`2, 8, 64` para `n=2,3,4`. Esa es exactamente la dimensión del **módulo de Steinberg** de
`GL_n(𝔽_2)`, `p^{n(n-1)/2}`. Para `n=1` sale `ℤ` (no `𝔽_2`), así que el patrón empieza en `n=2`.
Una coincidencia de dimensión por sí sola no prueba nada (§4.3, "advertencia importante"), así que
se probó la estructura del módulo.

**Qué es el módulo de Steinberg, en una línea.** Es el irreducible de dimensión `p^{n(n-1)/2}` de
`GL_n(𝔽_p)` en característica `p`. Es proyectivo, y su carácter de Brauer sobre un elemento
semisimple `s` (orden coprimo con `p`) vale `±` la parte `p` de `|C_G(s)|`. Para `GL_2(𝔽_2)≅𝔖_3`
es el módulo natural de dimensión 2 (§6), lo que ya vimos a mano.

**Resultados `[C]`** (verificados dos veces, por la ruta de Codex y por la mía):
* `n=3`: `GL_3(𝔽_2)` (orden 168) actúa sobre `(ℤ/2)^8`. MeatAxe: irreducible, absolutamente
  irreducible, un solo factor de dimensión 8, grupo imagen de orden 168. Carácter de Brauer
  `8, -1, 1` en órdenes `1, 3, 7`. Como los irreducibles 2-modulares de `GL_3(𝔽_2)` tienen
  dimensiones `1, 3, 3, 8`, el de dimensión 8 es el de Steinberg.
* `n=4`: `GL_4(𝔽_2)` (orden 20160) sobre `(ℤ/2)^64`. Irreducible, absolutamente irreducible,
  dimensión 64, imagen de orden 20160, y en cada clase de orden impar `|Brauer| = parte 2 de |C_G(g)|`.
  La identificación descansa en irreducibilidad más esos valores absolutos (los signos no se
  compararon aparte).

**La ruta independiente (vale la pena entenderla).** Como `B_n(𝔽_2^n)` es un 2-grupo elemental,
`B = 𝔽_2^N / (relaciones mod 2)` con `N` el número de tuplas generadoras. `GL_n(𝔽_2)` permuta las
tuplas (con `char_perm` sobre las matrices contragredientes), se comprueba que el subespacio de
relaciones es invariante, y se le pasa el cociente al MeatAxe. No usa eliminación con
seguimiento ni forma de Smith de la acción. Además, irreducibilidad y dimensión dependen solo del
grupo de matrices generado, así que no importa si la asignación `g↦R_g` es homomorfismo o
anti-homomorfismo (§6.4, §7.2). La comparación con la ruta de Codex coincidió en todo.

**Una lección de convención más fina (de Codex).** Para estos generadores ambos conteos de BFS
dan cero contradicciones, y aun así la acción **sí** es anti-homomorfismo. Lo detectó comparando la
asignación real elemento por elemento contra las dos asignaciones de la cerradura (140 contra 0
discrepancias). La explicación es que `g ↦ S g^T S` invierte productos y fija los tres generadores,
así que los generadores solos no distinguen las convenciones. Moraleja: el chequeo de relatores o
de BFS sobre generadores no basta, hay que comparar la acción real en todo el grupo.

**Qué no funcionó.** El certificado completo para `n=4` agotó 240 s (transformada de Smith de
5040×5040). La eliminación y la Smith residual sí terminaron y dieron `(ℤ/2)^64`.
`n=5` (376 992 tuplas candidatas) no se intentó.

**Estado.** Verificado para `n=2,3,4`, conjetura para `n` general. Para `p` impar la pieza superior
no es Steinberg (es libre y más grande, p.ej. `ℤ^7` para `p=3`), aunque aparecen Steinberg-torcidos
entre sus constituyentes para `p=3,5`. No se ha establecido ninguna relación entre ambos
comportamientos.

---

## 11. Más primos: `p=7,11,13,17`, la torsión y los Steinberg-torcidos

**Contexto (2026-10-07).** Se corrió `p=7` (Codex, con verificación independiente mía) y luego una
versión genérica en `p` (`gl_verify.jl`) hasta `p=17`. Esta sección resume qué se vio y qué no.

**1. La torsión sigue una fórmula `[C]`, empírica.** Para `p ≥ 5` el grupo de torsión de la pieza
superior `B_2(𝔽_p^2)` es `(ℤ/p)^{(p-1)/2} × (ℤ/((p²-1)/24))^{(p-1)/2}`. Se leyó de `p=5,7,11,13` y
acertó `p=17,19,23`, calculados después (para `p=17`: `(ℤ/12)^8 × (ℤ/17)^8`). No tiene demostración.
`p=3` es la excepción (no hay torsión, `24` no divide a `p²-1`). Qué entender: `(p²-1)/24` es entero
para todo `p ≥ 5` porque `p² ≡ 1 (mod 24)`.

**2. La torsión como módulo `[C]`.** Para `p=5,7,11,13`, comprobado en **todos** los elementos de
`GL_2(𝔽_p)`, la acción sobre la torsión depende solo de `det g`, y la parte `p`-primaria es
`⊕ det^{2j}` (`j=0,…,(p-3)/2`), o sea las potencias **pares** de `det`, cada una una vez. Es la
representación regular del grupo `𝔽_p^×/{±1}` sobre `𝔽_p`. Para `p=7` la parte 2-primaria es la
representación regular de `ℤ/3` sobre `𝔽_2` (un factor trivial más uno irreducible de dimensión 2).

**3. La extensión no se parte `[C]`.** Para decidir si una extensión de módulos se parte hay que
buscar una sección equivariante, que es un sistema lineal sobre `𝔽_ℓ`. Que el bloque "filas libres,
columnas de torsión" de la matriz sea no nulo **no** basta: solo dice que los levantamientos elegidos
no son invariantes, no que no exista otra elección que lo sea. Eso fue un error de justificación en
la versión anterior para `p=5` (la afirmación era cierta pero el argumento no la probaba, lo señaló
Codex). Con el sistema lineal: `p=5` tiene 276 ecuaciones, 92 incógnitas, rango 92 contra rango
aumentado 93 (sin solución, no se parte). Para `p=7` pasa lo mismo en `ℓ=2` y `ℓ=7`
(1431 ecuaciones, 477 incógnitas, rangos 477 y 478).

**4. Los constituyentes de la parte libre `[C]`.** Se calcula el carácter **por definición** (traza de
la acción de un representante de cada clase), sin cerradura BFS, y se descompone contra la tabla de
caracteres de `GL_2(𝔽_p)`. Los Steinberg-torcidos son `St ⊗ (χ∘det)`, y la paridad de `χ` se lee en su
valor sobre `diag(-1,1)`, que es `χ(-1)`. Resultado: para `p=3,5,7,13` aparecen solo los de `χ`
**impar**, una vez cada uno, y para `p=11,17` aparecen **todos**, los de `χ` par una vez y los de `χ`
impar dos veces. En `p=17` además hay 64 cuspidales (48 una vez, 16 dos veces).

**5. Una predicción que falló, y una pista.** Antes de correr `p=11` extrapolé "hay `(p-1)/2`
Steinberg-torcidos distintos" a partir de `p=3,5,7`. Falló (en `p=11` son 10). Lo que sí se ve es que
los primos `2,3,5,7,13` son exactamente los de género 0 para la curva modular `X_0(p)`, y `p=11,17`
tienen género 1. La predicción de que `p=17` se desviaría se hizo antes de calcularlo y se cumplió.
Es evidencia débil (un solo test). Una descripción alternativa que ajusta igual los mismos seis
primos es "`p ≡ 2 (mod 3)` y `p > 5`". Las dos se distinguen en `p=19`, que no se pudo calcular (con
este método `p=17` ya usa 11.6 GB y 8 minutos, `p=19` necesitaría unos 28 GB). Lo interesante para
hablar con Tschinkel: el género de `X_1(p)` aparece también en su propia fórmula diedral (§6.2 del
paper), así que una conexión con formas modulares no sería ajena a su trabajo. Pero hoy es una
coincidencia observada, no un resultado.
