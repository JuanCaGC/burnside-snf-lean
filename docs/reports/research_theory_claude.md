# Investigación teórica (Claude): ¿qué se puede demostrar sobre los grupos de Burnside combinatorios?

Rama `claude/research-theory-e0ad6f`. Informe en español para Juan Camilo. **Solo teoría**: no se implementó nada en Lean ni en Julia;
las únicas cuentas son comprobaciones cortas en una carpeta temporal (marcadas **NUMÉRICO**, scripts pegados en el Apéndice A).
Fecha: 2026-11-06.

Etiquetas: **PROBADO** = prueba completa escrita y revisada por mí (puede apoyarse en hechos estándar que cito); **ESBOZO** = idea con huecos nombrados;
**CONJETURA**; **NUMÉRICO** = comprobación finita (la corrí yo); **LEÍDO** = de una fuente, citada; **NO VERIFICADO**.
"Teorema 5.2 / Lema 5.1 del paper" se usan como en el paper (no los reprobé).

---------------------------------------------------------------------------------------------------------------------------------

## 1. Resumen

1. **Hallazgo principal (PROBADO, §3).** Para todo primo `p ≥ 5`,
   `BC₂(D_p) ≅ B₂(ℤ/p)/(−1) ≅ ℤ^{(p−5)(p−7)/24} ⊕ (ℤ/2)^{(p−3)/2} ⊕ ℤ/((p²−1)/12)`,
   es decir **la fórmula que el paper (§6.2) solo enuncia como "computer experiments suggest"** y que R5 dejó reducida a cinco enunciados S1–S5 sin demostrar.
   De la prueba salen explícitamente S1 (rango `= g(X₁(p))`) y S4 (`ord x₁ = (p²−1)/12`) y `x_a = x₁ ∀a`; S2, S3, S5 no hacen falta para el enunciado final y **no las probé por separado**.
2. **La idea** (nueva, que yo sepa; §3.2): escribir la relación de bloques como `x_h = x_{Jσh} + x_{Jσ⁻¹h}` sobre las clases `h` de vectores no nulos de `𝔽_p²` módulo `±1`,
   con `σ` (orden 3) y `J` (orden 2) libres. En cada triángulo `x_h + x_{Jh} = Y_t`, y la conexidad del grafo trivalente fuerza **un elemento global `Y`**;
   el grupo queda `ℤ^{E−F+1} ⊕ ℤ/(E−2F)·Y` (`E−2F = −χ_orb`, aquí `(p²−1)/12`). Es un argumento de teoría de grafos + saturación, de una página.
3. **Teorema A** (válido para cualquier subgrupo de congruencia sin elípticos): el módulo de símbolos `ℤ[P/±]/(x = λx+μx)` es `ℤ^{n/6+1} ⊕ ℤ/(n/6)`, `n = [PSL₂(ℤ):Γ̄]`.
4. **Teorema C** (§3.6; mismo método + cohomología de Tate de `C₂` sobre el grafo con la reflexión `z ↦ −z̄`): **cerrado y completo para todo `N ≥ 4`**:
   rango y torsión de `B₂(ℤ/N)/(−1)`. El rango coincide con la **Conjetura B2q de R3** para todo `N = 5..130` (NUMÉRICO aritmético) y todo el grupo coincide con el Smith exacto para `N = 4..31` (NUMÉRICO).
   También para `X_Δ` (Conjetura XD de R3) cuando `Δ ∋ −1` no tiene elementos de orden 3 ni 4 (Teorema B).
5. **Segundo resultado menor (PROBADO, §5):** reducción del Problema 6.1 (anillo): `BC′_*(𝔽_p^r)_{>0} ≅ ⊕_{0≠H≤Y≤G} R_H`, `R_H = ⊕_n B_n(H)` con el producto por concatenación; para `p = 2` el producto
   es **idénticamente cero** (ideal de cuadrado cero); para `r = 1` hay presentación explícita `ℤ[X_a]/(…)`.
6. **Candidatos abiertos con plan** (§2): parte impar de `B₂(ℤ/N)` y torsión impar (T-odd de R3); `B_n(𝔽₂ⁿ) ≅ St mod 2` (vía Church–Putman + Miller–Patzt–Putman);
   ¿es (4.3) consecuencia de (V)+(B)? (numéricamente cierto, sin prueba); lado ordinario de `GL_r(𝔽_p)` vía cohomología de `Γ_n(p)`.
7. **Qué se puede verificar en Lean** (§4): instancias del Teorema A/1 para `p = 5,7,11,13` con el pipeline de Smith que ya existe (matrices de `(p²−1)/2` filas); y el lema combinatorio abstracto del Teorema A.
   Todo el resto de la prueba (Tate/Reiner) es matemática estándar pero cara de formalizar.
8. **Recomendación:** (corto plazo) escribir y *entender* el Teorema 1 (es tuyo si lo explicas) + correr las comprobaciones; (largo plazo) parte (−) de `B₂` y E2.
9. **Honestidad:** no pude leer la versión de Springer (paywall); comparé con la versión de la web de Yang, idéntica al arXiv. La búsqueda de "ya demostrado" fue amplia pero no exhaustiva (ver §2.1 y §5).

---------------------------------------------------------------------------------------------------------------------------------

## 2. Candidatos de problema

### 2.0 Qué miré para decidir si algo es nuevo
* Texto del paper (`~/Groups/bc/paper.txt`, que es el arXiv v1; el PDF de la web de Yang `kaiqi-yang1994.github.io/files/bcn/bcn.pdf` tiene las mismas frases en los puntos que miré —fórmula de `D_p`, Problema 6.1, Conj. 4.2—, no comparé el resto): la fórmula de `BC₂(D_p)` aparece como *"Computer experiments suggest that…"*; Problema 6.1 abierto; Conj. 4.2 sin prueba.
* KPT (arXiv:1902.09894, leído el PDF): `B₂(ℤ/p)` rango `(p²+23)/24` (1.2), **Remark 2: para `p = 37` hay torsión de orden 3 y 19** (consecuencia de nuestro Teorema, ver §3.8) ,
  *"G = ℤ/27 o ℤ/43, el ℚ-rango de `B₄` es 1"* (⇒ el dato `B₄(ℤ/43)=ℤ` de R5 **no es nuevo**), Prop. 20–21 (Steinberg), Conjeturas 6–9 (`B → M` iso mod torsión).
* Kresch–Tschinkel, *Birational types of algebraic orbifolds* (arXiv:1910.07922, leído): Prop. 4.3 calcula `B₂^{[p]}/(C ∩ B₂^{[p]}) ≅ ℤ^g (⊕ ℤ/2)` con símbolos de Manin y `H₁(X₀(p)^{orb})` — **mismo espíritu, cociente distinto** (para `p ≡ 11 (12)` coincide con nuestro `B₂(ℤ/p)/𝔽_p^×` módulo la clase `Y`, §3.7).
* Búsquedas web (extendidas y estándar): "dihedral BC₂ formula proof", "torsion of B₂(ℤ/N) Farey/Euler characteristic", "KPT conjecture proved": **ninguna** demostración de la fórmula ni de la torsión de `B₂(ℤ/N)`. Limitación: motor de búsqueda genérico; Springer no accesible; no revisé tesis (la tesis UBC 2025 que aparece no es accesible).
* Repo: `open_questions.md` §B, R3, R5, R6, R8, Julia `REPORT.md`, `gl_module_notes.md`, `CODEX_LOG.md` (solo hojeado): nadie tiene una prueba de OQ-B1; R5 §3.5 dice explícitamente "I could not prove S1,S3,S4,S5".

### C1 — Fórmula de `B₂(ℤ/N)/(−1)` y de `BC₂(D_p)` — **DESARROLLADO, PROBADO** (§3)
* **Enunciado.** Teorema 1 (arriba) y Teorema C. **Nuevo:** ver 2.0. **Accesible:** sí (se hizo). **Evidencia:** Smith exacto `p ≤ 23`, `N ≤ 31`; 28 primos de R3 hasta 113.
* **Prueba/certificado:** §3; los pasos finitos (matriz `1−L−M` mod `±`) son certificables en el kernel.
* **Riesgo:** bajo (ver lista de dependencias §3.9). **Esfuerzo hecho:** este informe.

### C2 — Parte impar de `B₂(ℤ/N)` (Conjetura B2 de R3) y torsión impar T-odd — **ESBOZO / NUMÉRICO**
* **Enunciado.** (i) `rank B₂(ℤ/N) = rank B₂(ℤ/N)/(−1) + c(N)/2 + ⋯` (la fórmula B2 de R3); (ii) la parte impar de `tors B₂(ℤ/p)` es cíclica de orden la parte impar de `(p²−1)/24` (R3: `p ≤ 211`).
  (KPT Remark 2 ya observa `p=37`: `37²−1 = 24·57`, `57 = 3·19`.)
* **Reducción PROBADA (§3.8):** `B₂(ℤ/p)[1/2] = Q[1/2] ⊕ B₂^-[1/2]`, y `Q[1/2]` tiene torsión `ℤ/odd(m)` (Teorema 1). **T-odd ⇔ `B₂^-[1/2]` sin torsión**, y `rank B₂^- = (p−1)/2`.
* **Por qué accesible:** la parte `(−)` es un cokernel del mismo tipo con bloques 3×3 *antisimétricos* (§3.8): `x = A′y`, `A′ = [[0,1,1],[−1,0,1],[−1,−1,0]]`, `ker A′ = ⟨(1,−1,1)⟩`.
  Heurística: la parte `(−)` está generada por las clases de frontera `x_{(0,a)}, x_{(a,0)}` (`p−1` clases, igual que el rango).
* **Dato nuevo (NUMÉRICO, `N = 5..25`, `mord.py`):** el módulo completo `M_ord(N)=ℤ[P_N]/(x−λx−μx)` es `ℤ^{n/6+1+c(N)} ⊕ ℤ/(n/12)` con `c(N)` = nº de cúspides de `X₁(N)`
  (`c = ½Σ_{d|N}φ(d)φ(N/d)`), i.e. la parte `(−)` tiene rango **exactamente `c(N)`** y la torsión de `M_ord` es **cíclica de orden `m/2`** (la mitad de la de `M′`). Esto es una **CONJETURA con 21 casos** (R5 vio lo mismo para `p ≤ 31`).
  Por la estructura de `Z`, daría el rango `c(N)/2` de `B₂(ℤ/N)^-` (la fórmula B2 de R3). Interpretación: `P ≅ Γ₁(N)\SL₂(ℤ)` es el fibrado unitario tangente (estructura spin), y `(−)` es la parte de peso impar; el rango `c(N)` sugiere una aplicación "borde" a `ℤ[cúspides]^-`.
* **Riesgo:** medio. **Esfuerzo:** 1–2 semanas (mío), prueba nueva de la forma "global + local" pero con signos.

### C3 — `B_n(𝔽₂ⁿ) ≅ Steinberg mod 2` ⇒ `BC_n((ℤ/2)^r)` en forma cerrada y `cd((ℤ/2)^r)=r` — **ESBOZO (apoyado en LEÍDO)** (§6)
* **Enunciado.** `B_n(𝔽₂ⁿ) ≅ (ℤ/2)^{2^{n(n−1)/2}}` para todo `n` (R3 Conjetura E2; verificado `n ≤ 4`). Con R5 Teo. 2 (`B_n(𝔽₂^m)=0` para `n>m`) da
  `BC_n((ℤ/2)^r) = (ℤ/2)^{2^{n(n−1)/2}·[r choose n]₂·S₂(r−n)}` y `cd = r`.
* **Argumento:** KPT Prop. 21 + Church–Putman (presentación del Steinberg por bases con la relación de tres términos) identifican `B_n(𝔽₂ⁿ)` con coinvariantes
  `St_n(ℚ)_{Γ_n(2)}` módulo 2 y **Miller–Patzt–Putman** (Geom. Topol. 25, 2021: `H^{n(n−1)/2}(Γ_n(p)) → H̃_{n−2}(T_n(ℚ)/Γ_n(p))` es iso para `p ≤ 5`; con `T_n(ℚ)/Γ_n(2)=T_n(𝔽₂)`) da `St_n(𝔽₂)/2`.
  **Huecos:** (a) no leí el enunciado exacto de MPP (solo el resumen de búsqueda), (b) paso `GL_n(ℤ)` vs `SL_n(ℤ)`/orientación, (c) la cota inferior "B ↠ St⊗𝔽₂" sí es directa (apartamentos, §6.1).
* **Riesgo:** medio (depende de citar bien). **Verificación posterior:** `n = 5` (83 328 bases, álgebra lineal sobre 𝔽₂) como control; en Lean solo instancias.

### C4 — Problema 6.1 (estructura de anillo de `BC_*(𝔽_p^r)`) — **reducción PROBADA, casos `p=2`, `r=1`** (§5)
* **Enunciado.** `BC′_*(G)_{>0} ≅ ⊕_{(H,Y)} R_H` como anillos (producto de la Prop. 6.2 + idempotentes de Möbius), `R_H = ⊕_n B_n(H)` con concatenación. `p=2`: `R_H² = 0`. `r=1`: `R_{𝔽_p} = ℤ[X_a]/(X_aX_{−a}, X_aX_b−X_{a−b}X_b−X_aX_{b−a}, X_b²X_c−X_bX_c²)`.
* **Nuevo:** no lo vi escrito (el paper plantea el problema sin reducirlo). **Abierto:** estructura de `R_H` para `H=𝔽_p^m`, `m ≥ 2`, `p` impar (acción de `GL_m`, productos `B_m × B_m → B_{2m}`).
* **Esfuerzo:** días para tablas pequeñas ((p,m) = (3,1),(5,1),(3,2)).

### C5 — ¿(4.3) se deduce de (V)+(B)? — **NUMÉRICO, sin prueba**
* **Enunciado.** En `B_n(H)` (relaciones (O),(D),(V),(B)): si una sub-multiconjunto no vacío de entradas *no nulas* suma 0, el símbolo es 0 (el paper cita [KT, Prop 4.7]).
  Es lo que usa la Prop. 4.1 (`BC_n=0` para `n ≫ 0`). R4 lo comprobó en 25 casos sin cambiar el retículo; yo: `B₃(ℤ/N)` para `N = 5,7,8,9,11,12,13,15` (añadir todos los símbolos de suma cero no cambia el grupo, **NUMÉRICO**).
* **Obstáculo:** el argumento de R5 (inducción sobre el tamaño del subconjunto) funciona en característica 2 pero no en impar (los dos nuevos símbolos tienen sumas `Σ−2b_j`). No encontré prueba ni contraejemplo.
* **Por qué importa:** si fuera falso en el modelo, la Prop. 4.1 del paper (y `ℓ+a−1`) no estaría cubierta; si es cierto con prueba corta, es **ideal para Lean** (enunciado finito, `n` y `H` arbitrarios).
* **Esfuerzo:** abierto (desde 1 día hasta "no se sabe"). **Riesgo:** alto.

### C6 — Multiplicidades en `B_n(𝔽_p^n)⊗ℂ` (Problema 6.1, módulo `GL`) — **cota inferior PROBADA, resto CONJETURA** (§6.2)
* **PROBADO (esbozo corto):** para todo carácter `χ` de `𝔽_p^×` con `χ(−1)=−1` existe epimorfismo `GL_n(𝔽_p)`-equivariante `B_n(𝔽_p^n) ↠ St_n(𝔽_p)⊗(χ∘det)`
  (símbolo ↦ `χ(det)·[apartamento]`), así que `rank B_n(𝔽_p^n) ≥ ((p−1)/2)·p^{n(n−1)/2}` y **cada** `St⊗χ` con `χ` impar aparece al menos una vez (los `St⊗χ∘det` son irreducibles no isomorfos entre sí). Explica por qué en R5 (`n=r=2`) la multiplicidad
  es `≥1` para `χ` impar (`g(X₀(p))+[χ impar]`, el "+1") y el dato `B₃(𝔽₃³)⊗ℂ ⊃ St⊗sgn` de R5/R8. (No explica Q1 de R6, que es otro `n`.)
* **CONJETURA/dirección:** la parte "extra" (`g(X₀(p))` copias) es la parte excepcional de MPP ("para `p ≥ 7` las clases exóticas vienen de `H₁` de la curva modular compactificada").
* **Esfuerzo:** semanas; **riesgo:** alto.

### C7 — Extensiones del método: puntos elípticos, `D_n` compuesto, `BC₂(AGL(1,p))`, `S_n` — **parcial**
* Con `Δ` que contiene elementos de orden 3, 4 o 6 hay que cambiar el grafo por un orbigrafo (triángulos degenerados); la Conj. XD de R3 predice el rango. **No desarrollé.**
* `BC₂(D_n)` para `n` compuesto = suma de `B₂(ℤ/d)/(−1)` con multiplicidad `τ(n/d)` (R3 §6, NUMÉRICO) y ahora **cada sumando está en forma cerrada (Teorema C)**. Clasificación (hecha a mano): subgrupos abelianos de `D_n` = cíclicos `C_d ⊂ ⟨r⟩`, reflexiones, y (n par) cuatro-grupos de Klein;
  para `d ≥ 3` `Z(C_d)=C_n`, los `Y` son `C_e` con `d|e|n`, y `N_G(H)∩N_G(Y)=G` actúa por `±1` ⇒ sumando `B₂(ℤ/d)/(−1)` por cada `e` (hay `τ(n/d)`); `B₂(ℤ/2)=0` mata `C₂` y las reflexiones. **Falta** (ESBOZO, solo COMPUTADO por R3) la contribución `(ℤ/2)²` de los Klein (`n` par).
  Con eso: `BC₂(D_n) = (ℤ/2)^{2[n par]} ⊕ ⊕_{d|n,d≥3} (B₂(ℤ/d)/(−1))^{τ(n/d)}` con cada sumando dado por el Teorema C.
* `BC₂(AGL(1,p))`: `Σ_{d|p−1} τ(...)·rank B₂(ℤ/d) + g(X₀(p))`; el rango de `B₂(ℤ/p)/F_p^×` solo está cubierto para `p ≡ 11 (12)` (Teorema B).

### C8 — `B₃(ℤ/p)` (rango `g(X₁(p))`, anomalía `p=43`) — **sin ataque**
* R3 (`rank B₃(ℤ/p) = g(X₁(p))`, excepto `p=43`) y KPT (Conj. `B→M`) sugieren un modelo de conos 3-dimensional; el truco de grafos de §3 no tiene análogo evidente (el complejo de Farey no existe en dimensión 3).
  Anotación: KPT ya dice que `B₄(ℤ/27)` y `B₄(ℤ/43)` tienen ℚ-rango 1. **No encontré dirección verificable.**

---------------------------------------------------------------------------------------------------------------------------------

## 3. Desarrollo completo de C1 (PROBADO)

### 3.0 Convenciones
`P_N = {a=(a₁,a₂)ᵗ ∈ (ℤ/N)² : mcd(a₁,a₂,N)=1}`. `G=SL₂(ℤ/N)` actúa a la izquierda. `λ = [[1,−1],[0,1]]`, `μ = [[1,0],[−1,1]]`:
`λa = (a₁−a₂, a₂)`, `μa = (a₁, a₂−a₁)` (son las operaciones de la relación de bloques). `τ(a₁,a₂)=(a₂,a₁)`. `φ=φ(N)`.
`B₂(ℤ/N)` es el definido por KPT Ej. 1 (generadores `[a₁,a₂]` no ambos 0, simétricos; `[a₁,a₂]=[a₁,a₂−a₁]+[a₁−a₂,a₂]` si `a₁≠a₂`; `[a,a]=[a,0]` para `a` unidad); equivale a la definición *operativa* de R5 §1
((D),(V),(B)): la relación (V) `[−b,b]=0` sale de la de bloques con `a₁=0` (KPT Ej. 1, `[0,b]=[0,b]+[−b,b]`). **NUMÉRICO:** mi modelo "interior" reproduce `B₂(ℤ/p)/(−1)` de R5 para `p=5..13` y la fórmula del paper.

### 3.1 Reducción (R5 Teo. 1, LEÍDO/PROBADO allí)
Dado Teorema 5.2/Lema 5.1: `BC_n(D_p) ≅ B_n(ℤ/p)/(−1)` para `n ≥ 2` y `p` impar (la clase de las reflexiones da `B_n(ℤ/2)=0`). Por tanto
`BC₂(D_p) = Q_p := B₂(ℤ/p)/(−1)`. Modelo interior: `Q_N` = grupo abeliano generado por `y_{a,b}` (`a,b≠0`, `mcd(a,b,N)=1`), con `y_{a,b}=y_{b,a}=y_{−a,−b}`,
(V) `y_{a,−a}=0` y (B) `y_{a,b}=y_{a−b,b}+y_{a,b−a}` para `a≠b` (¡también para `b=−a`!; olvidarlo da otro grupo — error mío que cacé con los datos).

### 3.2 El modelo de conos `M` y el empuje `Z ⊃ Q`
Sea `M_N = ℤ[P_N]/⟨x_a − x_{λa} − x_{μa} : a ∈ P_N⟩` (el módulo de R5 §6.5b), `ι=−1`, `M′ = M/(ι)=ℤ[P_N/±]/(…)`. Sea `Z = M′/(τ) = M_sw/(−1)`.
**Lema 3.1 (R5 Prop. 6.7, re-probado).** `Z ≅ (Q_N ⊕ ⊕_{a∈(ℤ/N)^×/±} ℤe_a)/⟨y_{a,a} − 2e_a⟩`. En consecuencia `Q_N ↪ Z` y `Z/Q_N ≅ (ℤ/2)^{φ/2}` (`e_a ↦ δ_a`); sea `π: Z → (ℤ/2)^{φ/2}`, `Q_N = ker π`.
*Prueba.* En `Z` los símbolos con una coordenada 0 son `(0,a)~(a,0)~(0,−a)`: `e_a` (con `a` unidad, por primitividad). La relación en `a=(0,b)` da `x_{(−b,b)}=0` (V); en `a=(a,a)` da `x_{(a,a)}=2e_a`; en el resto de `a` (ambas coordenadas ≠0 y distintas) todos los términos son interiores
y es (B). Los `e_a` aparecen solo en `x_{(a,a)}=2e_a`. El núcleo de `Q⊕ℤ^k → Z` es `⟨(y_{aa},−2ε_a)⟩`, que corta a `Q⊕0` en 0. ∎

### 3.3 Teorema A (estructura de `M′`) — PROBADO
**Lema 3.2.** Sea `H=P_N/±` (con `n=|H|`) y `σ = λ⁻¹μ = [[0,1],[−1,1]]`, `J = λμ⁻¹λ = [[0,−1],[1,0]]`. Entonces, como permutaciones de `H`: `λ=Jσ`, `μ=Jσ⁻¹`; `J²=1`, `σ³=1`;
`σ` y `J` actúan **sin puntos fijos** para `N ≥ 4`; `⟨σ,J⟩` es transitivo. (Cuentas: `Jσ=λ`; `Jσ⁻¹ = −μ`; `σ²−σ+1=0`, `σ³=−1`, `J²=−1`. Libre: `σa=a` ⇒ `(σ−1)a=0`, `det(σ−1)=1` ⇒ `a=0`; `σa=−a` ⇒ `(σ+1)a=0` ⇒ `3a=0` porque `(σ+1)(σ²−2σ+3)=3`, y un vector primitivo con `3a=0` solo existe si `N=3`; `Ja=±a` ⇒ `−a=J²a=a` ⇒ `2a=0`, primitivo solo si `N=2`. Transitividad: `λ,μ` generan `SL₂(ℤ)`, que es transitivo sobre vectores primitivos.) NUMÉRICO: comprobado por fuerza bruta para `N=4..60` (script A.3).

**Teorema A.** Sea `H` un conjunto finito con permutaciones `σ` (orden 3), `J` (orden 2) libres y `⟨σ,J⟩` transitivo, `n=|H|`. Entonces `M′=ℤ[H]/⟨x_h − x_{Jσh} − x_{Jσ⁻¹h}⟩ ≅ ℤ^{n/6+1} ⊕ ℤ/(n/6)`, y el torsor lo genera `Y := x_h + x_{Jh}` (independiente de `h`). 
*Prueba.* Sea `y_h = x_{Jh}`. Para un triángulo `t` (órbita de `σ`) y `h∈t`: `x_h = y_{σh}+y_{σ²h} = Y_t − y_h`, `Y_t := Σ_{g∈t} y_g`. Luego la relación equivale a `x_h + x_{Jh} = Y_{t(h)}` para todo `h`.
El lado izquierdo es simétrico en `h ↔ Jh`: `Y_{t(h)}=Y_{t(Jh)}`; por transitividad, `Y_t=Y` es constante. Reescribiendo (usando `x_{Jh}=Y−x_h`): `M′=(ℤ[H]⊕ℤY)/⟨x_h+x_{Jh}−Y,\ Σ_{h∈t}x_h − 2Y⟩`.
Sea `Γ*` el grafo con vértices los triángulos (`F=n/3`) y aristas las órbitas de `J` (`E=n/2`), trivalente (admite lazos), conexo. Eligiendo una orientación `h_ε` por arista, las relaciones de arista eliminan `x_{Jh_ε}=Y−x_{h_ε}` y
`M′ ≅ (ℤ^E ⊕ ℤY)/ρ(ℤ^F)`, `ρ(1_t) = (δ1_t, k_t − 2)` con `δ` el cobordo de `Γ*` y `k_t=#\{h∈t: h≠h_ε\}`; como `Σ_t k_t = E`, `ρ(Σ_t 1_t) = (0, E−2F) = (0, −n/6)`.
`ker δ=ℤ·\mathbf 1` y `coker δ = H¹(Γ*;ℤ)` es libre; entonces la saturación de `Λ=ρ(ℤ^F)` contiene `(0,1)=ρ(−\mathbf 1/m)`, `m=n/6`, con índice exactamente `m`. Así `tors(M′)=⟨Y⟩≅ℤ/m` y `M′/⟨Y⟩=H¹(Γ*;ℤ)` libre de rango `E−F+1=n/6+1`. ∎
**NUMÉRICO:** `M′_p`: p=5..23 y `M′_N`: N=4..31 (A.1): coincide con `ℤ^{n/6+1}⊕ℤ/(n/6)` en todos los casos.
(Observación: `m = −χ_orb(Γ̄)`, confirma la heurística de R5 §6.5b sobre la característica de Euler.)

### 3.4 La reflexión `τ` actúa sobre el grafo (conteo)
`τ` conmuta con `ι`, normaliza la relación (`τλτ=μ`), y `τστ=σ⁻¹`, `τJτ=J` en `H` (cuentas: `μλ⁻¹μ=−J`). Luego `τ` es un automorfismo de `Γ*` que **invierte** el orden cíclico en cada vértice, y `M′` es un `C₂`-módulo con `⟨Y⟩` trivial.
**Lema 3.3 (conteo).** Para `N ≥ 4`:
(i) medias-aristas `h` con `τh=h`: `[(u,u)],[(u,−u)]`, `u ∈ (ℤ/N)^×/±`: `φ` en total (`J` los empareja: `J(u,u)=(−u,u)~(u,−u)`);
(ii) un triángulo `τ`-fijo contiene **exactamente una** media-arista fija (porque `τ` actúa en `t={h,σh,σ²h}` como `σ^i h ↦ σ^{j−i}h`, una reflexión): hay `φ` vértices fijos;
(iii) aristas fijas "de tipo α" (ambas medias-aristas fijas): `φ/2`, con extremos dos vértices fijos *distintos*; aristas "de tipo β" (`τh=Jh`, `τ` invierte la arista): `β_N = φ/2` (`N` impar), `φ` (`4|N`), `3φ/2` (`N≡2 (4)`);
(iv) toda arista fija es α o β; el resto de aristas y vértices se emparejan libremente.
*Prueba de (iii) β.* `Jh=±τh` con `h=(a₁,a₂)`: `(−a₂,a₁)=±(a₂,a₁)` ⇔ `2a₂=0` o `2a₁=0`. Contar vectores primitivos con `a₁` o `a₂ ∈ \{0,N/2\}` (`N` par) o `=0` (`N` impar), módulo `±`, dividir por 2. ∎ NUMÉRICO: todo el Lema 3.3 por fuerza bruta `N=4..60` (A.3).
Los `β` con `N=p`: aristas (lazos en el vértice fijo `t_b`) `{(0,b),(b,0)}`; en ellas `2x_{(0,b)}=Y` (porque `x_h+x_{Jh}=Y` y `Jh=τh`).

### 3.5 `H₁(Γ*)` como `ℤ[C₂]`-módulo y coinvariantes de `M′`
**Lema 3.4.** `H₁(Γ*;ℤ) ≅ ℤ₋^{b} ⊕ ℤ[C₂]^{c}` con `b = φ/2 − 1 + β_N`, `c = (n/6+1−b)/2`; en particular **no hay sumandos `ℤ₊`**.
*Prueba.* Reiner: todo `ℤ[C₂]`-retículo es `ℤ₊^a⊕ℤ₋^b⊕ℤ[C₂]^c`, con `a=dim Ĥ⁰`, `b=dim Ĥ¹` (Tate, `𝔽₂`-dimensiones). Sean `C₁` (módulo con signos: α→`ℤ₊`, β→`ℤ₋`, libres→`ℤ[C₂]`), `C₀` (permutación), `B₀=ker(C₀→ℤ)`.
De `0→B₀→C₀→ℤ→0`: `Ĥ⁰(C₀)=𝔽₂^{φ}→Ĥ⁰(ℤ)=𝔽₂` es sobre (un vértice fijo ↦ 1) ⇒ `Ĥ¹(B₀)=0`, `Ĥ⁰(B₀)=𝔽₂^{φ−1}`. De `0→H₁→C₁→B₀→0`:
`0→Ĥ⁰(H₁)→Ĥ⁰(C₁)=𝔽₂^{φ/2}→Ĥ⁰(B₀)→Ĥ¹(H₁)→Ĥ¹(C₁)=𝔽₂^{β}→0`. El segundo morfismo envía cada α-arista a `[v]+[v′]` (sus dos extremos fijos distintos): los soportes son disjuntos ⇒ inyectivo ⇒ `a=0` y `b=(φ−1−φ/2)+β`. Rango: `E−F+1=n/6+1=b+2c`. ∎
**Proposición 3.5.** `Z=M′_{τ}` es extensión `0→⟨Y⟩→Z→L_τ→0`, `L=H¹(Γ*)=H₁^*≅ℤ₋^b⊕ℤ[C₂]^c`, `L_τ ≅ 𝔽₂^b⊕ℤ^c`. Así `rank Z=c`, `T:=tors Z` es extensión de `𝔽₂^b` por `ℤ/m` (`|T|=m·2^{b}`),
y como existe `e=x_{[(0,1)]}` con `2e=Y` (de `x_h+x_{Jh}=Y` y `Jh=τh`), `ord e=2m=` exponente, luego **`T ≅ ℤ/2m ⊕ (ℤ/2)^{b−1}`**.
*Prueba.* La sucesión larga de homología de `C₂` para `0→⟨Y⟩→M′→L→0` da `H₁(C₂;L)→⟨Y⟩→Z→L_τ→0`; `H₁(C₂;ℤ₋)=H₁(C₂;ℤ[C₂])=0`. `M′/⟨Y⟩=L` (Teorema A, `τ` actúa por permutaciones con signo ⇒ módulo dual a `H₁`). El resto es contar. ∎
**NUMÉRICO:** `Z_p` (p=5..23) y `Z/⟨Y⟩ = ℤ^{g}⊕𝔽₂^{p−2}` (A.1) coinciden.

### 3.6 De `Z` a `Q`: Teoremas 1, C
`tors Q = ker(π|_T)`. `π|_T` es sobre (`e_a ∈ T`, `π(e_a)=δ_a`), luego `|tors Q| = |T|/2^{φ/2}`, `rank Q = c`, y `tors Q/⟨Y⟩ ⊂ T/⟨Y⟩` es elemental. Dicotomía:

* **¿Es `Y ∈ 2Q`?** Entonces `tors Q ≅ ℤ/2m ⊕ (ℤ/2)^{b−1−φ/2}`; si no, `tors Q ≅ ℤ/m ⊕ (ℤ/2)^{b−φ/2}` (un subgrupo cíclico `⟨Y⟩` de una 2-parte con cociente elemental es sumando directo ⇔ `Y ∉ 2T₂`).
* **`N` impar:** el homomorfismo `f: Q_N → 𝔽₂`, `f(y_{a,b}) = 1` si `a,b` tienen el mismo signo (representantes en `(−N/2,N/2)`) y `0` si no, está bien definido y cumple (V) y (B)
  (análisis por signos: si `0<b<a`, `a−b>0`, `b−a<0` ⇒ `1=1+0`; si `a>0>b=−c` y `a+c ≤ (N−1)/2` ⇒ `0=0+0`; si `a+c>(N−1)/2` los dos términos valen 1 ⇒ `0=1+1`; `a+c=N` imposible porque `a≠b`). NUMÉRICO `N<200`.
  `f(Y)=f(y_{aa})=1`, luego `Y ∉ 2Q`.
* **`N` par:** `y_{1,N/2} ∈ Q` (coordenadas ≠0, primitivo) tiene `J h = τ h` (pues `−N/2=N/2`), luego `2y_{1,N/2}=Y`: `Y ∈ 2Q`.

**Teorema 1 (p primo ≥5).** `Q_p ≅ ℤ^g ⊕ (ℤ/2)^{(p−3)/2} ⊕ ℤ/m`, `m=(p²−1)/12`, `g=(p−5)(p−7)/24`. Prueba: `N=p`: `φ=p−1`, `β=(p−1)/2`, `b=p−2`, `c=g`, `N` impar. ∎
**Teorema C (N ≥ 4).** Con `n=|P_N|/2`, `m=n/6`, `φ=φ(N)`, `β_N` como en 3.4 (Lema 3.3):
`B₂(ℤ/N)/(−1) ≅ ℤ^{r_N} ⊕ [ℤ/m ⊕ (ℤ/2)^{β_N−1}]` (`N` impar), `ℤ^{r_N} ⊕ [ℤ/2m ⊕ (ℤ/2)^{β_N−2}]` (`N` par), `r_N=(n/6+2−φ/2−β_N)/2`.
**NUMÉRICO:** igualdad con el Smith exacto de la presentación interior para `N=4..31` (A.2). **NUMÉRICO (aritmético):** `r_N = g(X₁(N)) + (c−φ)/2 − δ(N)` para todo `N=5..130`, i.e. **la Conjetura B2q de R3 queda demostrada para esos `N` modulo la fórmula de género (RECORDADA)**.

### 3.7 Teorema B (cocientes `X_Δ`) y relación con Kresch–Tschinkel
Para `Δ ⊂ 𝔽_p^×` con `−1∈Δ`, `4∤|Δ|`, `3∤|Δ|` (sin puntos elípticos), `d=|Δ|`, `n=(p²−1)/d`: el mismo argumento (con `P/Δ`) da `M′_Δ ≅ ℤ^{n/6+1}⊕ℤ/(n/6)`; fijos de `τ`: `2(p−1)/d`;
`b=2(p−1)/d−1`; `rank(B₂/Δ) = (p²−12p+11+12d)/(12d) = g(X_Δ(p))` (**Conjetura XD de R3 en el caso sin elípticos**); `tors(B₂/Δ) ≅ ℤ/m_Δ ⊕ (ℤ/2)^{(p−1)/d−1}`, con `m_Δ=(p²−1)/(6d)`
(el funcional `f` se reemplaza por un promedio sobre `Δ/±`, de orden impar, por Maschke: hay un `f` invariante con `f(Y)=1`). **NUMÉRICO:** `(p,d) = (11,10),(23,22),(29,14),(31,10)` (A.4): rango, orden y tipo coinciden.
**Cruce con KT Prop. 4.3:** para `p ≡ 11 (12)` y `Δ=𝔽_p^×`, `Q_Δ = ℤ^g ⊕ ℤ/((p+1)/6)` y `Q_Δ/⟨Y⟩ = ℤ^g`, que es lo que KT obtienen (`B₂^{[p]}/(C∩B₂^{[p]}) ≅ ℤ^g`, `p≡3 (4)`). Consistencia **LEÍDO+PROBADO**.
Sin grafo no funciona si hay elípticos (Conjetura XD completa queda abierta, C7).

### 3.8 Qué falta para `B₂(ℤ/p)` sin cociente (C2)
`B₂(ℤ/p)` se obtiene igual que `Z` pero desde `M_{sw}` (sin `/ι`). Sobre `R=ℤ[1/2]`, `M_ord=M⁺⊕M⁻`, `M⁺=M′`. Resultado inmediato: la parte impar de `tors B₂(ℤ/p)` ⊇ `ℤ/odd(m)` y
**es igual** si `M⁻` no tiene torsión impar. En `P` (sin `/±`) las relaciones son `x_h = y_{σ̃h}+y_{σ̃²h}` (`σ̃³=−1`, `μ=−Jσ̃⁻¹`), y en la parte `(−)` queda `x=A′y` por triángulo con `A′` antisimétrica 3×3 (rango 2, núcleo `(1,−1,1)`);
el truco de "suma sobre el triángulo" no se transporta (el análogo da `s=A_ε s` con `A_ε` antisimétrica y eso daría rango 0: **incorrecto**, porque `μ=−Jσ̃⁻¹`; lo descarté). Estado: ESBOZO.
Dato: rango `(−)` = `p−1`= número de clases de frontera `(0,a)`, `(a,0)` con signo. Los funcionales `φ_h(a₁,a₂)=h(a₁)+h(a₂)` (`h` impar; R5 Lema 3.3) cumplen la relación de bloques en todo `P` ⇒ cota inferior `(p−1)/2`.

### 3.8b Ejemplo guiado `p = 5` (para reconstruir la prueba con lápiz)
`P` tiene 24 vectores, `H=P/±` tiene `n=12` medias-aristas, `F=4` triángulos (`σ`-órbitas), `E=6` aristas (`J`-órbitas), `m=n/6=2`. Teorema A: `M′ = ℤ^{3} ⊕ ℤ/2` (NUMÉRICO: coincide).
`τ`: medias-aristas fijas `[(1,1)],[(2,2)],[(1,−1)],[(2,−2)]` (`φ=4`), 4 triángulos fijos (todos), aristas α: `{(1,1),(1,−1)}`, `{(2,2),(2,−2)}` (2), aristas β (lazos): `{(0,1),(1,0)}`, `{(0,2),(2,0)}` (2); total 4 de las 6 aristas; las otras 2 forman un par libre.
`b=φ/2−1+β=1+2=3`, `c=(n/6+1−b)/2=(3−3)/2=0=g`. `Z_5 = T = ℤ/4 ⊕ (ℤ/2)²` (`ℤ/2m ⊕ (ℤ/2)^{b−1}`; NUMÉRICO: coincide). `Q_5 = ker π` tiene orden `|T|/2^{φ/2}=16/4=4`, y como `N` es impar, `Q_5 = ℤ/2 ⊕ (ℤ/2)^{β−1} = (ℤ/2)²` = `BC₂(D₅)` del paper ✓.

### 3.9 Dependencias del Teorema 1 (lo que hay que creer)
1. Teorema 5.2/Lema 5.1 del paper (⇒ `BC₂(D_p)=B₂(ℤ/p)/(−1)`), tal como lo usa R5. En el repo hay valores concretos certificados (S₃, S₄, C₂×S₃, A₅; matrices de D₅, D₇ del Teorema 5.2) y `theorem52` (R7) para el modelo abstracto, pero no un puente general para `D_p`.
2. La definición operativa de `B₂` (el (B) del paper impreso es ambiguo, ver `REPORT.md` de Julia y R4 E1).
3. Hechos estándar: clasificación de Reiner de `ℤ[C₂]`-retículos; sucesiones largas de Tate; `SL₂(ℤ/N)` generado por `λ,μ`; Maschke (Teorema B). Ninguno verificado en Lean.
4. Todo lo demás es álgebra finita; las comprobaciones NUMÉRICAS del Apéndice A pasan.

---------------------------------------------------------------------------------------------------------------------------------

## 4. Qué se puede verificar en Lean y recomendación

| qué | esfuerzo (estimación mía) | comentario |
|---|---|---|
| `coker(1−L−M)` en `ℤ[P_p/±]` = `ℤ^{(p²+11)/12}⊕ℤ/m` para `p=5,7,11,13` (certificado Smith, `decide +kernel`) | 1–2 días con el pipeline `#snf_cert` que ya existe | instancias del Teorema A; matrices `12×12 … 84×84` |
| `Z_p`, `Q_p` ídem y por tanto `Q_p ≅ BC₂(D_p)` ya cubierto por `certs/d5_n2.txt`, `d7_n2.txt` (matriz del Teorema 5.2) | 0.5 día | cruce: los certificados existentes de `D₅`, `D₇` dan `(ℤ/2)²` y `(ℤ/2)²×ℤ/4` = Teorema 1 |
| Teorema A abstracto (`σ`,`J` libres, transitivo ⇒ `coker ≅ ℤ^{n/6+1}⊕ℤ/(n/6)`) | 2–3 semanas (mi estimación; formalizar grafos/`H¹` libre/saturación) | no recomendable en 4 semanas |
| el funcional `f` (`N` impar) | 1 día para `p` fija con `decide`; general: lema por casos de signos | pequeño y limpio |
| Lema 3.3 (conteos) por fuerza bruta para `N` fijo | trivial con `decide` | no sustituye la prueba general |

**Recomendación (≈4 semanas, hasta 9 dic):**
1. (semana 1) **Leer y reconstruir el Teorema 1** (§3.2–§3.6) con papel y lápiz sobre `p=5` (12 medias-aristas, 4 triángulos, 6 aristas): es lo que da "entender" y lo único que cuesta una tarde.
2. (semana 1–2) Instancias en Lean (filas 1–2 de la tabla) y un párrafo en el write-up: "el modelo ejecutable calcula `BC₂(D_p)`; el Teorema 1 explica la fórmula".
3. (semana 2–3) Julia/Python: verificar el Teorema C para `N` hasta 60 y `BC₂(D_n)` compuesto (cerrar C7), y probar C5 en más casos (p. ej. `B₄(ℤ/16)`, `B₃(ℤ/17)`).
4. (semanas 3–4) Escribir; no abrir frentes nuevos. **Largo plazo:** C2 (parte `−`), C3 (E2), C6.
**Qué verificar en Lean después (largo plazo):** C5 si se prueba (es un enunciado finito ideal), el Teorema A abstracto, la reducción del anillo (C4) como lema sobre anillos de semirretículos.

---------------------------------------------------------------------------------------------------------------------------------

## 5. Problema 6.1: reducción del anillo (C4)

**Proposición 5.1 (PROBADO a partir de la Prop. 6.2 del paper).** Sea `G=𝔽_p^r`. Para `0≠H≤G` sea `R_H=⊕_{n≥1}B_n(H)` con el producto de concatenación `(β)·(β′)=(β∪β′)` (bien definido: (B) y (V) son compatibles con concatenar).
Entonces `BC′_*(G)_{>0} ≅ ⊕_{0≠H≤G} ℤ[\mathrm{Sub}_{≥H}(G),∩] ⊗ R_H`, y como `ℤ[\mathrm{Sub}_{≥H},∩]` es el álgebra de un semirretículo con unidad `G`, por Solomon es `≅ ∏_{Y≥H}ℤ` (idempotentes `e_Y=Σ_{H≤Y′≤Y}μ(Y′,Y)[Y′]`, es decir `[Y]=Σ_{H≤Y′≤Y}e_{Y′}`; **corregido el 11 nov 2026**: la fórmula anterior, `Σ_{Y′≥Y}μ(Y,Y′)[Y′]`, no da idempotentes para el producto `∩`: en la cadena `H<G` daba `e_H=[H]−[G]` con `e_H²=−e_H`; la correcta da `e_H=[H]`, `e_G=[G]−[H]`):
`BC′_*(G)_{>0} ≅ ⊕_{(H,Y):0≠H≤Y≤G} R_H` (suma directa de anillos). *Prueba:* fórmula de la Prop. 6.2 (`(H,Y,β)×(H′,Y′,β′)=0` si `H≠H′`, si no `(H,Y∩Y′,β∪β′)`) + (C) vacío para `G` abeliano + (O). ∎
**Corolarios.** (a) `p=2`: `B_n(𝔽₂^m)=0` para `n>m` (R5 Teo. 2, PROBADO) ⇒ productos `B_a×B_b→B_{a+b}` con `a,b≥m` caen en grado `≥2m>m`: **`BC_{>0}((ℤ/2)^r)` tiene producto cero** (anillo `ℤ ⊕ I`, `I²=0`).
(b) `r=1`: `R_{𝔽_p}=ℤ[X_a : a∈𝔽_p^×]/(X_aX_{−a},\ X_aX_b−X_{a−b}X_b−X_aX_{b−a}\ (a≠b),\ X_b²X_c−X_bX_c²)`; la última (cúbica) viene de (D): `(0,b,c)=(b,b,c)=(c,b,c)`. Ejemplo: `p=3`: `ℤ[x,y]/(xy,x²+y²)` con serie de Hilbert `1+2t+t²` (concuerda con `B₁=ℤ²`, `B₂=ℤ`, `B₃=0`).
(c) **cd como nilpotencia:** para `G=C_p`, `cd(C_p)+1` = índice de nilpotencia del ideal de aumentación de `BC_*(C_p)`. 
**Abierto:** `R_{𝔽_p^m}` para `m ≥ 2`, `p` impar (los productos `B_m×B_m→B_{2m}` y la acción de `GL_m`).

---------------------------------------------------------------------------------------------------------------------------------

## 6. C3 y C6 con más detalle

### 6.1 Cota inferior "B_n(𝔽_p^n) ↠ St⊗χ∘det" (χ impar) — ESBOZO
Para una base ordenada `v=(v₁..v_n)` de `𝔽_p^n` sea `[A(v)]∈St_n(𝔽_p)=H̃_{n−2}(\text{Tits})` la clase del apartamento (con la orientación dada por el orden). Es estándar (Solomon–Tits; relación de tres términos entre apartamentos, cf. Church–Putman Thm B para `ℚ`)
que `[A(v_σ)]=sgn(σ)[A(v)]` y `[A(v₁,v₂,…)]=[A(v₁−v₂,v₂,…)]+[A(v₁,v₂−v₁,…)]`. Entonces `v ↦ χ(det v)·[A(v)]` respeta (O) (porque `χ(sgn σ)=sgn σ` si `χ(−1)=−1`) y (B) (los tres símbolos tienen el mismo `det`).
Es sobreyectiva (los apartamentos generan `St`). Para `p=2` no hay twist y se obtiene `B_n(𝔽₂ⁿ) ↠ St_n(𝔽₂)⊗𝔽₂`. **Huecos:** no comprobé la relación de tres términos en el edificio de `𝔽_q` línea por línea (solo la cito para `ℚ`); la cota inferior numérica `n≤4` coincide.
### 6.2 Cota superior (E2) 
Hace falta `dim B_n(𝔽₂ⁿ) ≤ 2^{n(n−1)/2}`. Vía KPT-Prop. 21/Church–Putman: `B_n(𝔽₂ⁿ)=H₀(Γ_n^±(2);St_n⊗or)` y MPP dan `St_n(𝔽₂)` módulo 2 (porque el elemento `diag(−1,1,…)∈Γ_n^±(2)` actúa trivialmente en `T_n(ℚ)/Γ_n(2)=T_n(𝔽₂)`); por eso la torsión es 2-elemental.
Una prueba autocontenida por reducción tipo Euclides sobre la base unitriangular (los `2^{n(n−1)/2}` símbolos `u·e`, `u` unitriangular) no la tengo (el problema es la terminación sobre 𝔽₂). **NO VERIFICADO** el enunciado exacto de MPP (solo lo leí en un resumen).
### 6.3 Lo que NO se cierra
La multiplicidad excepcional `g(X₀(p))` de `St⊗χ` (R5) debe venir de la parte "exótica" de MPP (clases de `H₁` de la curva modular); no conseguí un enunciado preciso.

---------------------------------------------------------------------------------------------------------------------------------

## 7. Lo que no logré, callejones sin salida y discrepancias con las fuentes

* **Parte `(−)` de `B₂` (C2):** sin prueba. Intenté el truco de la suma sobre triángulos con signos y obtuve una matriz de adyacencia antisimétrica que daría rango 0 — contradice los datos; el error era el signo `μ=−Jσ̃⁻¹` en `P` (el truco funciona solo en `P/±`). Corregido arriba; no seguí.
* **(4.3) desde (V)+(B) (C5):** ni prueba ni contraejemplo; la inducción de R5 falla en característica impar.
* **Puntos elípticos / XD completa (C7):** no cubiertos.
* **`B₃(ℤ/p)`, `p=43` (C8):** sin ataque.
* **Discrepancias con el repo/fuentes:**
  1. `open_questions.md` OQ-B1 dice "sin pruebas de S1, S3–S5": **ya no es cierto** (Teorema 1).
  2. R5 §5.2b presenta `B₄(ℤ/43)=ℤ` como dato nuevo: **KPT (§1) ya lo dice** (ℚ-rango 1 para `ℤ/27` y `ℤ/43`).
  3. R3/R5 dicen "el paper no se pudo leer (403)": yo sí lo leí (texto en `~/Groups/bc/paper.txt`); las citas "READ de las notas" de R3/R5 coinciden con el texto salvo lo ya señalado por R4 sobre (B).
  4. El texto impreso del paper de (B) y (V): sigo la definición operativa (Lema 5.1).
* **No verifiqué** la fórmula de género de `X₁(N)` ni los conteos de cúspides (RECORDADO; solo se usan en la comparación aritmética con B2q).
* **Alcance de los NUMÉRICOS:** son exactos (enteros) pero para primos/`N` acotados; el Teorema 1 es general por la prueba, no por los datos.

---------------------------------------------------------------------------------------------------------------------------------

## Apéndice A — comprobaciones (scratchpad; reproducibles)

El código completo está en la carpeta temporal de la sesión (`…/scratchpad/w/{snf,models,delta,cyc,cyc2,counts,bn}.py`); aquí el núcleo.

**A.0 SNF entero** (`snf.py`): eliminación con pivote de menor valor absoluto y paso de divisibilidad; devuelve la diagonal. (≈70 líneas; no se usa como certificado, es una comprobación.)

**A.1** `M′`, `Z`, `Q` para `p=5,7,11,13,17,19,23` (`models.py`, `check1.py`): construye `P`, las clases mod `±` y/o `τ`, las filas `x_a−x_{λa}−x_{μa}`, y para `Q` el modelo interior (con (B) también en `b=−a`). Resultados: `M′_p ≅ ℤ^{(p²+11)/12}⊕ℤ/m`; `Z_p ≅ ℤ^g⊕(ℤ/2)^{p−3}⊕ℤ/2m`; `Z_p/⟨Y⟩=ℤ^g⊕𝔽₂^{p−2}`; `Q_p` igual a la fórmula del paper (p=5,7,11,13 impresos, 17..23 vía `Z`).
**A.2** `cyc2.py`: `N=4..31`: rango y torsión primaria de `Q_N` frente a la predicción del Teorema C: 0 discrepancias. Aritmética de rango `N=5..130` contra B2q: igualdad.
**A.3** `counts.py`: `N=4..60`: `σ`, `J` libres, relaciones con `τ`, conexidad, nº de medias-aristas fijas `=φ`, vértices fijos `=φ`, α `=φ/2`, β `=` fórmula, una media-arista fija por triángulo fijo. 0 problemas.
**A.4** `delta.py`: `(p,Δ)=(11,F_p^×),(23,F_p^×),(29,|Δ|=14),(31,|Δ|=10)`: coincide con el Teorema B.
**A.5** `bn.py`: `B_3(ℤ/N)` desde las relaciones (O),(D),(V),(B); `N=5,7,8,9,11,12,13,15`; con y sin añadir los símbolos de suma cero: mismo grupo (C5). Valores: `B₃(ℤ/7)=ℤ/2`, `B₃(ℤ/11)=ℤ⊕ℤ/5`, `B₃(ℤ/13)=ℤ²⊕ℤ/7` (coinciden con R5).
**A.6** Funcional `f` (Teorema 1/C): relaciones (V),(B) comprobadas para todo `N` impar `<200`.
