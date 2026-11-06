# Arbitraje adversarial del informe teórico de GPT/Codex (`research_theory_gpt.md`)

> Árbitro: Claude (Sonnet 5.5), 6 nov 2026. Encargo: `/private/tmp/claude-501/research/referee_common.md` (copia de las reglas: reconstruir paso a paso, veredicto COMPLETO / HUECO / ERROR / NO PUDE VERIFICAR, recalcular casos pequeños con SNF exacta, buscar prior art, decir qué sobrevive).
> No leí la salida del otro árbitro. Del informe de Claude solo leí lo necesario para la comparación de la sección 5 (su §C3/§6), y no dependo de él para ninguna corrección.
> **Qué es esto:** una revisión hecha por una IA de la obra de otra IA. Nada de lo que sigue ha sido revisado por una persona ni formalizado en Lean. Los cálculos son verificación (scripts cortos en una carpeta temporal), no implementación.

## 0. Veredicto global

**El resultado central SOBREVIVE.** Reconstruí cada paso de la prueba de §3.2–3.5 (`B_r(C_2^r) ≅ St_{F_2}((C_2^r)^∨)`, base de `2^{C(r,2)}` elementos) y es correcta; no encontré ningún ERROR. Los cálculos exactos independientes (Smith desde las relaciones) coinciden con el enunciado para `r=2,3,4`, y las comprobaciones del mecanismo de la prueba (rango 1024 de la familia triangular en `F_2[Flags]` y reducción de bases aleatorias a esa familia) también para `r=5`.
Sobreviven también, sin cambios de fondo: las fórmulas de todos los `BC_n(C_2^r)` (recalculadas desde la **definición directa** del repo, con el término `Θ₂`, para `r ≤ 4` y todo `n`), el certificado de no escisión de `B_2(C_5^2)` (lo reproduje **desde las relaciones**, sin usar los datos de Julia) y el lema de semisimplicidad (§3.9).
**Sobrevive con arreglos menores** la parte de anillo (§3.7: `I_r² = 0`): la álgebra de Möbius de la Proposición 6.2 de la v1 la reconstruí y es correcta, pero depende de la fórmula de producto *en coordenadas BC* (restricción a la diagonal), que no pude re-derivar, y que la versión posterior del artículo ya no enuncia.
Las afirmaciones de novedad están bien calibradas (no reclama prioridad); mi búsqueda tampoco encontró el enunciado publicado, pero hay un camino conceptual conocido (ver §6) por el que los expertos podrían considerarlo un corolario.

### Tabla resumen (23 pasos)

| Veredicto | Nº |
|---|---|
| COMPLETO | **20** |
| HUECO (menor, cerrado abajo) | **2** |
| ERROR | **0** |
| NO PUDE VERIFICAR | **1** |

### Tabla paso → veredicto → motivo

| # | Paso del informe | Veredicto | Motivo (detalle en §2–§6) |
|---|---|---|---|
| 1 | §3.1 Presentación (O),(D),(V),(B) = definición | COMPLETO | coincide con HKT (2.3)/Prop. 2.1; (V) se deriva de (B) con `a₁=0`; misma respuesta con la convención del repo |
| 2 | §3.2 `B_n(E_r)=0` si `n≠r` | COMPLETO | reconstruida (= R5 Thm. 2); redacción mejorable |
| 3 | §3.3 `2B_r(E_r)=0` | COMPLETO | tres aplicaciones de (1); equivalencia (1)⇔(2)+exponente 2 comprobada |
| 4 | §3.4 identidad de apartamentos (3) | COMPLETO | argumento por alturas correcto; verificado en 3/84/5040 relaciones |
| 5 | §3.4 `St_apt` = Steinberg homológico, equivariante | HUECO (menor) | se cita MPP; Solomon–Tits + sumando directo lo cierra (§2) |
| 6 | §3.5 reducción por hiperplanos, sobreyección (5) | COMPLETO | bien definida y sobre |
| 7 | §3.5 `π_v`, (6), inyectividad, dimensión | COMPLETO | reconstruido, (6) probado por ordenador `r≤4` |
| 8 | §3.5 base triangular y `U` regular | COMPLETO | rangos 2/8/64/1024; base del cociente `r=3,4` |
| 9 | §3.5 NUMÉRICO (conteos y rangos) | COMPLETO | reproducido exactamente |
| 10 | §3.6 fórmulas de `BC_n(C_2^r)` | COMPLETO | condicionado a (6.1)/Thm. 5.2; recalculado desde la definición directa, `r≤4`, todo `n` |
| 11 | §3.6 `cd`, `cd_Q`, tres ejemplos numéricos | COMPLETO | aritmética y definición del artículo comprobadas |
| 12 | §3.6 (7) descripción equivariante | COMPLETO | transitividad; solo dimensiones contrastadas |
| 13 | §3.7 álgebra de Möbius ⇒ Prop. 6.2 (v1) | COMPLETO | reconstruida; vale con `H''≠1` |
| 14 | §3.7 fórmula de producto en BC (restricción a la diagonal) | NO PUDE VERIFICAR | no re-derivada de Kresch–Tschinkel; ausente en la versión de mayo 2022 |
| 15 | §3.7 conclusión `I_r²=0` | HUECO (condicional) | correcta si 14 vale; falta fijar versión/definición del anillo reducido |
| 16 | §3.8 contraejemplo «bloques no diagonales ⇏ no escisión» | COMPLETO | `g(e+t)=e+t` comprobado |
| 17 | §3.8 testigo de 5 filas y no escisión de `⟨T⟩` | COMPLETO | SHA y (8) reproducidos; sistema sobre `F_5` sin solución |
| 18 | §3.8 conexión con las relaciones (sin Julia) | COMPLETO | reproducido desde las relaciones; controles `D`,`S` escinden |
| 19 | §3.9 semisimplicidad (`p≥5`) | COMPLETO | perfecto + resoluble ⇒ trivial; `X^{p−1}−1` separable |
| 20 | §3.9 aplicación a R8 | COMPLETO | condicional a la conjetura, bien etiquetada |
| 21 | §5.1–5.3 citas (KT Thm 1.2, 2.1; Zhang; KPT) | COMPLETO | leídas en los textos |
| 22 | §1/§5.6 novedad (no reclama prioridad) | COMPLETO | mi búsqueda no halla el enunciado; hay vía conceptual conocida |
| 23 | §2/§5.5 «`D_p` integral no probada», límites | COMPLETO | autoinforme exacto |

## 1. Convenciones y diferencias que cambian (o no) el enunciado

* **Presentación de `B_n(H)`.** El informe usa símbolos de `n` caracteres con ceros, (O) simetría, (D) `[a,a,γ]=[0,a,γ]`, (V) `[a,−a,γ]=0`, (B) blow-up binario. Esto coincide con Hassett–Kresch–Tschinkel (arXiv:2010.08902, eq. (2.3) y Prop. 2.1, que dice que todas las relaciones `(B_r)` se siguen de `(B_2)`; lo leí del PDF). En HKT no hay (V) separada: sale de (B) con `a₁=0`, `a₂=a≠0`: `[0,a,γ]=[0,a,γ]+[−a,a,γ]`. Comprobé numéricamente que imponer (B) también con `a=0` o solo con `a,b≠0`+(V) da los mismos grupos (`B_2(F_2^2)`, `B_3(F_2^3)`).
* **Convención del repo** (`docs/spec/bc_definition.md`): símbolos `(H,Y,β)` con `H≠1`, `β` de longitud `1 ≤ r ≤ n` de caracteres **no nulos**, y (4.1) «borrar una copia» en lugar de «poner un 0». Es la presentación del informe con los ceros borrados; no es un cambio de enunciado. Lo confirmé calculando `BC_n(C_2^r)` con la definición **del repo** (no con la del informe): coincide con las fórmulas de §3.6 (tabla en §3.6 abajo).
* **`H=1`.** La v1 del artículo (23 dic 2021) y la versión de mayo 2022 difieren: la segunda introduce `BC_n(G)_triv` (símbolos `(1,Y,())`) y `BC_n(G)_nontriv`, y quita la Proposición 6.2 y el `BC_0=Z`. El informe lo advierte (§3.1, §5.4) y sus fórmulas son para el cociente `nontriv`, que es lo que el repo llama `BC_n`. Correcto.
* **Acción.** Sobre caracteres, `g^{-T}`: es la acción natural de `Aut(E)` en `E^∨`; no cambia nada para el enunciado de módulo (`St` de `GL_r(F_2)` no distingue `g` de `g^{-T}` salvo por un automorfismo exterior).
* Sin diferencias de convención que alteren los enunciados. Casos frontera: `r=1` (`B_1(C_2)=Z`, `B_n(C_2)=0` para `n≥2`; el informe lo trata aparte), `r=2` (base de la inducción, comprobado), `p` impar (la prueba usa `a+b=a−b` y `V/W≅F_2`: no se transfiere, y el informe lo dice en el Candidato 6).

## 2. Paso a paso: `B_r(C_2^r) ≅ St_{F_2}`

Notación del informe: `V=E_r^∨ ≅ F_2^r`; `P(V)` = `F_2`-espacio sobre bases no ordenadas módulo `[a,b,γ]+[a+b,b,γ]+[a,a+b,γ]` (2).

**§3.2 Concentración en un grado — COMPLETO.**
* `n<r`: no hay `n` vectores que generen `F_2^r`. ✓.
* `n>r`: (i) si un símbolo tiene un 0, hay otro entrada `a≠0`; `[0,a,γ]=[a,a,γ]` (D) `=[a,−a,γ]=0` (V) porque `a=−a`. ✓ (ii) sin ceros, `n>r` vectores no nulos de `F_2^r` son dependientes: existe una subcolección (de posiciones) no vacía de suma cero; tómese una de tamaño mínimo `s`. `s=2` es `[a,a,γ]=0`. `s≥3`: las entradas son distintas (si no, habría un par de suma cero), `a≠b`, `a+b≠0` y (B) da `[a,b,γ]=[a+b,b,γ]+[a,a+b,γ]`; en cada sumando, la subcolección `{a+b, c₃,…,c_s}` (se omite `b`, resp. `a`) tiene tamaño `s−1` y suma `a+b+Σc = 0`. La inducción (sobre el tamaño mínimo de una subcolección de suma cero) cierra. ✓ (Es el Teorema 2 de R5 con otra redacción; el informe lo dice.) *Observación de redacción:* «suponer mínima» debería leerse «inducción fuerte sobre el tamaño mínimo `s` de una subcolección de suma cero del símbolo»; y la frase «`B_n(E_r)=0` si `n≠r`, salvo `B_1(E_1)=Z`» es confusa (ese caso es `n=r`).
* `n=r`: los generadores son bases (sin ceros ni repeticiones), luego (D) y (V) no se aplican y solo queda simetría + (1) (que además mantiene el span). ✓
* Recalculado: `B_3(F_2^2)=0`, `B_2(F_2^3)=B_3(F_2^4)=0` (n<r), `B_4(F_2^3)=0`, `B_5(F_2^4)=0`.

**§3.3 Exponente 2 — COMPLETO.** Las tres aplicaciones de (1) a las bases `(a,b,γ)`, `(a+b,b,γ)`, `(a,a+b,γ)` dan `x=y+z`, `y=x+z`, `z=x+y` (comprobé que (1) aplicada a `(a+b,b,γ)` da `[a,b,γ]+[a+b,a,γ]=x+z` y a `(a,a+b,γ)` da `[b,a+b,γ]+[a,b,γ]=y+x`). Suma de las dos últimas: `2x=0`. Paso implícito que el informe no escribe pero es cierto: el subgrupo de relaciones generado por `{x−y−z, y−x−z, z−x−y}` coincide con el generado por `{x+y+z, 2x, 2y, 2z}`, así que el `Z`-módulo coincide con `P(V)`. Cierra T7 de R6 de forma uniforme (para `r≥2`).

**§3.4 Identidad (3) — COMPLETO.** Reconstruí el argumento por coeficientes: una base contribuye a una bandera `F` sii las alturas `h(v)=min{i : v∈F_i}` de sus vectores son todas distintas (y entonces exactamente una vez, con el orden por altura). Para `a,b,a+b`: dos de las alturas coinciden y son el máximo `m`, la tercera es `ℓ<m` (si `h(a)≠h(b)`, `h(a+b)=max`; si `h(a)=h(b)=j`, `a+b∈F_{j−1}` porque `F_j/F_{j−1}≅F_2`). De los tres pares `(a,b),(a+b,b),(a,a+b)` exactamente dos tienen alturas distintas y ocupan **el mismo** par `{ℓ,m}`; su contribución conjunta, con `γ` fijo, es 0 ó 2. ✓ (Verificado también por ordenador: la identidad se cumple en las 3, 84 y 5040 relaciones para `r=2,3,4`.)

**§3.4 `St_apt ≅` módulo de Steinberg homológico (y equivariancia) — HUECO (menor, cerrado).** El informe define `St_apt` como el subespacio de `F_2[Flags]` generado por los apartamentos y dice que es «el modelo usual» (cita MPP §2.4). Para *nombrarlo* `St_{F_2}` hace falta: (a) `St_Z=H_{r−2}(T;Z)=ker(∂)⊂C_{r−2}=Z[Flags]` es sumando directo (el cociente `C_{r−2}/ker∂ ≅ im∂ ⊂ C_{r−3}` es libre), luego `St_Z⊗F_2 ↪ F_2[Flags]`; (b) por Solomon–Tits los apartamentos signados generan `St_Z`, y módulo 2 los signos desaparecen; (c) `H_{r−3}(T;Z)=0`, así que `H_{r−2}(T;F_2)=St_Z⊗F_2` (UCT). Con esto la imagen es exactamente `St_apt`. No es un error (es estándar), pero el informe lo pasa por cita; para el trabajo del curso conviene escribir estas tres líneas. La *prueba* del isomorfismo `P(V)≅St_apt` no depende de esto.

**§3.5 Reducción por hiperplanos (5) — COMPLETO.** Una base de `V` tiene ≥1 vector fuera de `W`; si tiene dos, `a,b∉W` ⇒ `a+b∈W`, y (2) la reescribe como suma de dos bases con un vector exterior menos; terminan bases `[v,c]`, `v∉W`, `c` base de `W` (los otros `r−1` vectores son independientes en `W`). La aplicación `⊕_{v∉W}P(W)→P(V)` está bien definida: una relación (2) de `W` se manda a la relación (2) de `V` con `γ'=(v,γ)`. Para `r=2` (`W` recta, `P(W)=F_2`) también. ✓

**§3.5 Proyección `π_v`, fórmula (6), inyectividad, dimensión — COMPLETO.** (6): los primeros vectores de un apartamento `A(v',c)` son los `r` vectores de la base; una recta de `F_2^r` tiene un solo vector no nulo, así que `⟨x⟩=⟨v⟩ ⇔ x=v`; los `c_i∈W` no son `v`; solo contribuyen los órdenes que empiezan por `v` (si `v'=v`), y el cociente por `⟨v⟩` identificado con `W` da exactamente `A(c)`. Por inducción `α_W` inyectiva ⇒ cada `z_v=0` ⇒ `F` inyectiva ⇒ (con `F` sobre) `F` iso y `α_V` inyectiva. `dim P(V)=2^{r−1}·2^{C(r−1,2)}=2^{C(r,2)}`. ✓ Probé (6) por ordenador para todas las bases con un vector exterior (`r=2,3,4`), con los dos casos `v'=v` y `v'≠v`.

**Base explícita y representación regular de `U` — COMPLETO.** Las bases triangulares son las salidas de iterar (5) con `W=⟨e₁..e_{r−1}⟩`; el grupo unitriangular actúa simple y transitivamente sobre ellas (matrices unitriangulares por multiplicación por la izquierda). Comprobado: la familia triangular tiene rango `2,8,64,1024` en `F_2[Flags]` (`r=2..5`) y, para `r=3,4`, es base del cociente (rango de las relaciones restringido a las columnas no triangulares = máximo). Para `r=5` reduje 40 bases aleatorias a la familia triangular usando solo (2): las 40 caen en la familia triangular y el vector de apartamento se conserva.

**NUMÉRICO de §3.5 (28/21/84, 840/315/5040) — COMPLETO** (reproducidos exactamente: 28 bases, 21 banderas, 84 identidades; 840, 315, 5040; rangos 8 y 64; 3, 3, 3 y rango 2 para `r=2`).

### Cálculos exactos independientes (SNF desde las relaciones)
Script propio (`snf.py`, `bfs.py`): construye todos los multiconjuntos de `n` vectores de `F_p^r` que generan, impone (D), (V), (B) y calcula los factores invariantes (pivotes unitarios dispersos + Smith denso sobre el residuo). Resultados:

| grupo | gens | rels | resultado |
|---|---|---|---|
| `B_2(F_2^2)` | 3 | 3 | `(Z/2)^2` |
| `B_3(F_2^3)` | 28 | 84 | `(Z/2)^8` |
| `B_4(F_2^4)` | 840 | 5040 | `(Z/2)^64` |
| `B_1(F_2)`, `B_2(F_2)` | 1, 2 | | `Z`, `0` |
| `B_3(F_2^2)`, `B_4(F_2^3)`, `B_5(F_2^4)` | 10, 147, 6888 | | `0` (vanishing `n>r`) |
| `B_2(F_5^2)` | 240 | 240 | `Z^46 × (Z/5)^2` (192 unos, 2 cincos, 46 ceros) |

(`B_5(F_2^5)`: el cálculo de Smith completo (83 328 generadores) no terminó en Python; lo sustituyo por el chequeo de la prueba descrito arriba, que no es SNF.)

## 3. Consecuencias para `BC_n(C_2^r)` y el anillo

**§3.6 Fórmulas — COMPLETO (condicionado a la descomposición (6.1) del artículo, i.e. al Teorema 5.2).** Para abeliano `G`, `BC_n(G)=⊕_{H≤Y≤G, H≠1}B_n(Ĥ)` y `B_n(Ĥ)≠0` solo para `n=dim H`. El conteo de pares `(H,Y)` con `dim H=n`: `[r n]_2 · S_2(r−n)`. Para `n≥2` cada bloque es `(Z/2)^{2^{C(n,2)}}`; para `n=1`, `Z` por par. **Recalculé `BC_n(C_2^r)` desde la definición directa del repo** (`docs/spec/bc_definition.md`: (V), (B2) con `Θ₂`, (C) trivial por ser abeliano; símbolos no nulos de longitud ≤ n; `Y` entre `H` y `G`), no desde el Teorema 5.2:

| `r` | `n=1` | `n=2` | `n=3` | `n=4` | `n=5` |
|---|---|---|---|---|---|
| 2 | `Z^6` | `(Z/2)^2` | 0 | | |
| 3 | `Z^35` | `(Z/2)^28` | `(Z/2)^8` | 0 | |
| 4 | `Z^240` (= nº de pares `(H,Y)`; no corrido, sin relaciones para `n=1`) | `(Z/2)^350` | `(Z/2)^240` | `(Z/2)^64` | 0 |

Las fórmulas del informe dan exactamente `6, 2 | 35, 28, 8 | 240, 350, 240, 64` y los tres números de ejemplo (`BC_5(E_5)=2^{10}`, `BC_5(E_6)=2^{10}·63·2=129024`, `BC_6(E_6)=2^{15}`) son aritméticamente correctos. Esto valida de paso la identificación bloque a bloque con `B_n(Ĥ)` (incluye `Θ₂`), no solo los órdenes.
`cd(E_r)=r`, `cd_Q(E_r)=1` (con `cd` = el `min{n : BC_m^{nontriv}=0 ∀m>n}` del artículo): COMPLETO.
**(7) descripción equivariante — COMPLETO** a nivel de argumento (transitividad de `GL_r(F_2)` sobre pares `(H,Y)` de dimensiones dadas; hay que conservar `d=dim Y`, como dice el informe). Usa que `Φ,Ψ` son equivariantes para `Aut(G)` (evidente de las definiciones, no escrito). No lo contrasté numéricamente como módulo (solo las dimensiones).

**§3.7 `I_r²=0`.** Tres piezas:
* *Álgebra de Möbius de la Prop. 6.2 — COMPLETO (reconstruida).* Con la fórmula de producto en BC `(H̃,Y,β|)·(H̃',Y',β'|)=(H̃∩H̃',Y∩Y',(β∪β')|)`, el coeficiente de `(H'',…)` en `Φ(x)Φ(x')` es `Σ_{H̃∩H̃'=H''}μ(H̃,H)μ(H̃',H')`. Con `g(K)=Σ_{H̃∩H̃'⊇K}μμ=(Σ_{K⊆H̃⊆H}μ(H̃,H))(Σ_{K⊆H̃'⊆H'}μ(H̃',H'))=δ_{K,H}δ_{K,H'}`, la inversión de Möbius da `μ(H'',H)` si `H=H'` y `0` si `H≠H'`. Funciona igual restringiéndose a `H''≠1` (el cociente `nontriv`).
* *La fórmula de producto en BC (restricción a la diagonal) — NO PUDE VERIFICAR.* El artículo la da como «`BC_n×BC_{n'}→BC_{n+n'}(G×G)` seguida de restricción a la diagonal»; que la restricción de `(H×H',Y×Y',β∪β')` sea el símbolo con `H̃∩H̃'`, `Y∩Y'` y caracteres restringidos (sin términos `Θ`-correctores) no la re-derivé de Kresch–Tschinkel. La versión de mayo 2022 conserva la definición del producto pero **elimina el enunciado explícito** (Prop. 6.2) y el anillo con unidad `BC_0=Z`; no sé si por simplificación o por una corrección.
* *Conclusión — HUECO (condicional).* Dada la fórmula, el producto de bloques `(H,Y)·(H,Y')` cae en `B_{2h}(Ĥ)=0` (`2h>h≥1`); los de `H≠H'` son 0. Es lo que dice el informe y es correcto *bajo esa hipótesis*. Faltaría (i) fijar la versión del artículo/definir el anillo reducido sin depender de la v1 y (ii) justificar la fórmula de producto en BC. Test de cordura: para `r=1` es trivial (`BC_2(C_2)=0`); para `C_3` el argumento de concentración no aplica (`BC_2(C_3)=Z≠0` según el artículo), así que no se puede concluir lo mismo sin calcular: la nulidad depende de la concentración en un grado, propia del caso binario.

## 4. No escisión de `B_2(C_5^2)` (§3.8)

* **Contraejemplo lógico — COMPLETO.** `M=Ze⊕(Z/5)t`, `g(e)=e+2t`, `g(t)=−t`: `g²=1`, `g(e+t)=e+2t−t=e+t`, así que `Z(e+t)` es complemento estable pese a la matriz no diagonal. El criterio «bloque `B≠0` ⇒ no escinde» (de `gl_classify_p5_output`) es inválido, como dice el informe.
* **Testigo — COMPLETO.** El SHA-256 de `~/Groups/bc/gl_action_p5_output.txt` coincide (`393cfe9a…7820`). Extraje `final_row_matrix` de `GEN T` (48×48): bloque `A=I₂`, bloque superior derecho 0; con `λ=e₁+e₁₃−e₂₇−e₂₉+e₃₈`: `λC=λ` sobre `Z` y `λB=(−4,0)`. Entonces `m=f₁+f₁₃−f₂₇−f₂₉+f₃₈` cumple `T(m)−m=−4t₁=t₁` y, como `A=I`, cualquier otro levantamiento da lo mismo ⇒ ningún levantamiento fijo ⇒ no hay sección `⟨T⟩`-equivariante. La lógica es correcta.
* **Reproducción independiente desde las relaciones — COMPLETO.** Sin usar los datos de Julia: construí `B_2(F_5^2)` (240 generadores, 240 relaciones), SNF con transformación (Oscar): `Z^46⊕(Z/5)^2`; la transvección `u(c₁,c₂)=(c₁,c₂+c₁)` actúa por permutación de símbolos y preserva el retículo de relaciones; en coordenadas `(t,f)` la acción es `[[A,0],[B,C]]` con `A=I`. Una sección equivariante `f↦(fΣ,f)` existe sii `CΣ−ΣA=B` mod 5 (sistema lineal de 92×92 sobre `F_5`): **sin solución para la transvección** (no escinde). Controles: para `D=diag(2,1)` (orden 4, `A=[[0,4],[4,0]]`, autovalores 1 y 4 = `det^0,det^2`) y para el intercambio `S` (orden 2) **sí** hay sección, como exige el teorema de Maschke para órdenes coprimos con 5. El informe tiene razón en todo lo que afirma.
* *Límite que el informe reconoce y yo comparto:* el «puente» con el `B_2(C_5^2)` abstracto de Lean no está hecho; yo trabajo con la presentación operativa (HKT), que es la definición.

## 5. Lema de semisimplicidad (§3.9) — COMPLETO

Composición por caracteres `χ∘det` ⇒ en una base adaptada, `SL_2(F_p)` actúa por unitriangulares (resoluble). `SL_2(F_p)` es perfecto para `p≥5`: `[diag(a,a^{-1}),u(x)]=u((a²−1)x)` con `a²≠1` da todas las transvecciones superiores (y análogamente las inferiores), que generan. Perfecto + resoluble ⇒ imagen trivial. Luego la acción factoriza por `GL_2/SL_2≅F_p^×` (orden `p−1`, primo con `p`), un generador satisface `X^{p−1}=1` (separable sobre `F_p`) ⇒ diagonalizable ⇒ semisimple. Observaciones: (a) falla para `p=3` (`SL_2(F_3)` no es perfecto), el informe restringe a `p≥5`; (b) la hipótesis útil es «todos los factores son de la forma `χ∘det`» —no hace falta que sean `det^{2i}`—; (c) coherente con mis datos para `p=5` (autovalores 1 y 4 de `D` sobre la torsión); (d) la «aplicación» a R8 es condicional a la conjetura (exponente `p` y factores), que el informe etiqueta CONJETURA correctamente.

## 6. Novedad: qué busqué y qué encontré

Búsquedas (web + lectura de los PDFs): combinaciones de «combinatorial Burnside groups / B_n(G)», «elementary abelian 2-group», «Steinberg module», «(Z/2)^r»; textos completos (grep) de TYZ v1 y v mayo-2022, Kontsevich–Pestun–Tschinkel (1902.09894), Kresch–Tschinkel (2012.04146), Hassett–Kresch–Tschinkel (2010.08902), Zhang (2407.11430), Kresch–Tschinkel (2302.02296), Cavenaghi–Katzarkov–Kontsevich «Atoms meet symbols» (2509.15831).
* **No encontré** el enunciado `B_r(C_2^r)≅St_{F_2}` ni la base de `2^{C(r,2)}` elementos publicados. KPT discuten `B_n(Z/N)⊗F_2` solo para `G` cíclico y mencionan una relación entre el módulo de Steinberg y `F_2` (Prop. 20) en otro contexto.
* **Contexto que sí existe:** Kresch–Tschinkel (2012.04146, Teorema 1.2 y diagrama de la introducción) identifican `B_n(G)⊗Q` y `B_n^-(G)⊗Q` con `H_0(Γ(G,n),F_n)` y `H_0(Γ(G,n),St_n⊗or_n)`, donde `St_n` es el Steinberg de `GL_n(Z)`. Para `G=(Z/2)^n`, `Γ(G,n)` es la congruencia de nivel 2, y los coinvariantes del Steinberg bajo `Γ(2)` están relacionados con el Steinberg de `F_2` (Lee–Szczarba; Miller–Patzt–Putman para `p≤5`; esta parte la leo *solo* del informe de Claude y del resumen de la búsqueda, no del texto). Por tanto un experto podría ver el resultado como una consecuencia *racional/conceptual*; lo que el informe de GPT aporta es una prueba **directa, entera y elemental** del isomorfismo con el módulo sobre `F_2` y la base explícita. La afirmación del informe («no establezco prioridad») es la correcta.
* Citas del §5 del informe: Kresch–Tschinkel Teorema 1.2 (`B_n⊗Q≅M_n⊗Q`) y Teorema 2.1 (anulador `(p²−1)/24`, `p≥7`): **leídos en el texto, correctos**. Zhang demuestra las dos identidades `dim M_2(C_p×C_p)_Q=(p−1)(p³+6p²−p+6)/24` y la de `M_2^-` (las enuncia como conjeturales en la introducción y las prueba al final): correcto. KPT: `(p²+23)/24` (línea de la Prop. 29) y «`B_4(Z/27)`, `B_4(Z/43)` de rango 1» en la introducción: correcto. Las tres refutan que R5 los llame «conjeturas nuevas».
* «`BC_2(D_p)` integral no probada»: es una afirmación sobre el propio trabajo del informe; es exacta tal cual (el informe de Claude, que no arbitro aquí, afirma una prueba; su revisión es del otro árbitro).

## 7. Comparación con el esbozo de Claude (§C3/§6)

El esbozo de Claude: cota inferior `B_n(F_2^n)↠St⊗F_2` por apartamentos (con la relación de tres términos citada para `Q`, «no comprobada línea por línea») y cota superior `dim ≤ 2^{n(n−1)/2}` vía KPT Prop. 21 + Church–Putman + Miller–Patzt–Putman; huecos nombrados: (a) no leyó el enunciado exacto de MPP, (b) `GL_n(Z)` vs `SL_n(Z)`/orientación, (c) la relación de tres términos en el edificio de `F_q`.
* **La prueba directa de GPT es completa** (ver §2): da la relación de tres términos *en el edificio de `F_2`* con prueba por coeficientes (el hueco (c)), la cota superior por reducción a hiperplanos con familia generadora de tamaño `2^{C(r,2)}`, y la inyectividad por `π_v`. Con eso **cierra los huecos (a) y (b) por evitación**: no usa ni KPT Prop. 21, ni Church–Putman, ni MPP, ni ninguna información sobre congruencias. El isomorfismo es además *entero* (el grupo es elementalmente 2-abeliano por §3.3, sin pasar por coinvariantes racionales).
* Lo que la ruta de Claude tiene y la de GPT no: una explicación conceptual de *por qué* aparece Steinberg (coinvariantes de `St_n(Z)` bajo `Γ(2)`), que la prueba directa vuelve innecesaria pero que sería el vínculo para generalizar a `p` impar (donde la prueba de GPT no se transfiere: sumar dos vectores exteriores a un hiperplano no da uno interior).

## 8. Arreglos propuestos y qué haría falta en Lean (d)

1. Escribir el enunciado y la prueba de que `St_apt` es el Steinberg homológico (tres líneas de §2) y cambiar «por cita» por «por Solomon–Tits».
2. Redacción de §3.2: inducción fuerte sobre `s=min` tamaño de subcolección de suma cero; separar el caso `n=r=1`.
3. Para el anillo: declarar «condicional a la fórmula de producto de la v1» o buscar la fórmula en Kresch–Tschinkel 2105.02929 (restricciones y productos) y probarla para abelianos. Dejar claro que la v. mayo-2022 no tiene Prop. 6.2.
4. **Qué es genuinamente nuevo** (a falta de revisión humana y búsqueda con expertos): la identificación uniforme y la base triangular; la reproducción del criterio de no escisión del paso 4 (con el testigo de 5 filas) como información que la SNF no contiene.
5. **Lean (viable, ordenado por coste):**
   * (barato) `2·x=0` en el cociente de `Z[bases]` por (1) —son 6 líneas—; `n>r ⇒ B_n(F_2^r)=0` (R5 Teorema 2 ya está en prosa);
   * (medio) definir `P(V)` como `ZMod 2`-espacio libre sobre bases módulo (2); familia generadora triangular por inducción en `r` (reducción a hiperplanos) ⇒ `dim ≤ 2^{C(r,2)}`; lo más fiel: demostrar (3) por coeficientes y la inyectividad de `α_V` evitando `π_v` (basta evaluar el coeficiente de las banderas con primera recta `⟨v⟩`);
   * (caro) el puente `BCModel n E` ↔ bloques `B_n(Ĥ)` para `E=C_2^r` general: `bridge_general` + descomposición por clases para abeliano. No verifiqué el estado de esta pieza en Lean.
   * Alternativa corta: formalizar solo el criterio de no escisión (testigo de 5 filas) sobre las matrices de Julia, con la aclaración de que no toca el puente.

## 9. Lo que NO pude comprobar

* La fórmula de producto en `BC` (restricción a la diagonal), ni el estado exacto de Prop. 6.2 en las versiones posteriores.
* Que `Φ,Ψ` sean `Aut(G)`-equivariantes y por tanto la descripción (7) como módulo (solo dimensiones).
* Lee–Szczarba / Church–Putman / MPP: no leí los artículos.
* `B_5(F_2^5)` por SNF completa (solo el chequeo de rango de la familia triangular y de la reducción).
* La prioridad bibliográfica (búsqueda web limitada; no hay forma de excluir manuscritos o tesis no indexados). Preguntarlo a Tschinkel es la vía correcta, como propone el informe.
* La conjetura del Candidato 4 (`p≥5`) y la del Candidato 6 (`p=3`): son conjeturas del informe, no las arbitré más allá de §3.9.

## 10. Cómo reproducir (scripts, en la carpeta temporal de esta sesión y copiados a la carpeta de notas)

* `snf.py` (SNF dispersa + Smith denso), `bfs.py p r n` (B_n(F_p^r) desde (O),(D),(V),(B); opción `z` = (B) también con 0),
* `apt.py r` (identidad (3), rango de apartamentos, familia triangular, fórmula (6) para `r=2,3,4`), `red.py r k` (reducción por hiperplano a la familia triangular, `r=3,4,5`),
* `bcdirect.py r n` (BC_n(C_2^r) desde la definición del repo),
* `dump5.py {T|D|S}` + `split5.jl {T|D|S}` (Oscar; `B_2(F_5^2)`, acción de una transvección, sistema de sección sobre `F_5`).
Tiempos: todos < 1 min salvo `bcdirect.py 4 4` y `4 5` (≈ minutos).

Ruta: `/private/tmp/claude-501/-Users-juancagc-Final-CAFM-Lean--claude-worktrees-referee-gpt-report-9d414e/8e66ca08-feb6-4957-948f-e9156a7c2e9b/scratchpad/`; copia en `~/Library/Application Support/Claude/side-session-notes/local_f9e097a2-2ef9-41ed-be22-2e81785273fb/referee-gpt-scripts/`.
