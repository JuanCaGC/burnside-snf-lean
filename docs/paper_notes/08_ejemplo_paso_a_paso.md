# 8. Un ejemplo completo, paso a paso: `BC_2(𝔖_3)` a mano

Este archivo no introduce teoría nueva (todo está en `02` y `04`). Es un solo ejemplo,
`G=𝔖_3`, `n=2`, seguido de principio a fin **organizado exactamente como las 4 etapas del
algoritmo** que describe `bc_note.tex` §Method y que implementa el código (`04` §3–4): con
matrices concretas en la Etapa 3, no solo sustituciones. El resultado final (`BC₂(𝔖_3)=ℤ/2`)
ya está en `03` §1.2, calculado de forma más directa (por sustitución de identidades). Aquí
se llega al mismo número pero se muestra el mecanismo tal como lo hace el código, para poder
seguirlo con lápiz y papel. Convenciones de etiquetado: **[P]** paper, **[C]** calculado por
código, **[D]** deducción propia, igual que el resto de la guía.

Por qué `𝔖_3`: es el ejemplo más pequeño del paper con `n=2` (Paper §4), y ya se resolvió en
`03`, así que aquí solo hay que verificar que las dos rutas dan el mismo número.

---

## Etapa 1: las clases `[H,Y]` (función `BCStructure`, `bc_structure.g`)

`𝔖_3={e,(12),(13),(23),(123),(132)}`, orden 6. Subgrupos abelianos no triviales, salvo
conjugación:

* Los tres subgrupos de orden 2, `⟨(12)⟩,⟨(13)⟩,⟨(23)⟩`, son **conjugados entre sí** (una
  clase). Representante: `H=⟨(12)⟩={e,(12)}`.
* El subgrupo de orden 3, `⟨(123)⟩={e,(123),(132)}`, es normal (una clase él solo).
  Representante: `H=⟨(123)⟩`.

**Para `H=⟨(12)⟩`:** `Z_G(H)` son los elementos que conmutan con `(12)`. Ni `(13)` ni `(23)`
ni los de orden 3 conmutan con `(12)` (se puede verificar multiplicando), así que
`Z_G(H)=H` mismo. Como `H⊆Y⊆Z_G(H)=H`, la única opción es `Y=H`. Una sola clase
`[H,Y]=[⟨(12)⟩,⟨(12)⟩]`. El estabilizador `N_G(H)∩N_G(Y)=N_G(H)`: los elementos que mandan
`{e,(12)}` a sí mismo por conjugación son los que conmutan con `(12)` (conjugar `(12)` da
otra trasposición o `(12)` mismo, y para quedarse en `H` tiene que ser `(12)` mismo), o sea
otra vez `N_G(H)=H`, orden 2.

**Para `H=⟨(123)⟩`:** `Z_G(H)`: los elementos de orden 3 conmutan entre sí, pero
`(12)(123)(12)^{-1}=(132)≠(123)`, así que las trasposiciones no centralizan. `Z_G(H)=H`.
Otra vez `Y=H` es la única opción, una clase `[⟨(123)⟩,⟨(123)⟩]`. Pero aquí el
**normalizador** es todo `𝔖_3` (`H` es normal): `N_G(H)=𝔖_3`, orden 6.

Resultado de la Etapa 1, dos clases:

| `[H,Y]` | `|H|` | `|Y|` | estabilizador `N_G(H)∩N_G(Y)` | acción en `Aut(H)` |
|---|---|---|---|---|
| `[⟨(12)⟩,⟨(12)⟩]` | 2 | 2 | `⟨(12)⟩`, orden 2 | trivial (`Aut(ℤ/2)=1`) |
| `[⟨(123)⟩,⟨(123)⟩]` | 3 | 3 | `𝔖_3`, orden 6 | **todo** `Aut(ℤ/3)=ℤ/2` (la inversión `b↦−b`, realizada por cualquier trasposición) |

(Esta tabla es exactamente lo que imprime `bc_structure(symmetric_group(3))` en el código,
columnas `Hdesc,Ydesc,autsize`, ver `04` §9.)

---

## Etapa 2: generadores y relaciones de `B_2(H)` (función `bn_quotient`, antes del cociente)

### `H=⟨(12)⟩≅ℤ/2`

`Ĥ={0,1}` (aditivo). Multiconjuntos de tamaño 2 que generan `Ĥ` (de los `C(2+1,2)=3`
posibles): `(0,0)` no genera (descartado), `(0,1)` genera, `(1,1)` genera. Dos generadores:

    x₁ = (0,1)          x₂ = (1,1)

Relaciones, para el único par de posiciones `(a,b)=(1,1)`:

* Caso `a=b≠0` (identidad de Lema 5.1): `(1,1)=(0,1)`, o sea `x₂=x₁`.
* (V): `a+b=1+1=0` en `ℤ/2`, y ambos son no nulos. Se aplica **independientemente** de la
  regla anterior (no son excluyentes, ver `04` §7 "Historial de errores"): `x₂=0`.

Las dos relaciones juntas dan `x₁=x₂=0`. **Ningún generador sobrevive**: `B_2(⟨(12)⟩)=0`.

### `H=⟨(123)⟩≅ℤ/3`

`Ĥ={0,1,2}`. De los `C(3+1,2)=6` multiconjuntos posibles, 5 generan (todos salvo `(0,0)`):

    x₁=(0,1)   x₂=(0,2)   x₃=(1,1)   x₄=(1,2)   x₅=(2,2)

Relaciones, revisando cada par de posiciones con entradas `a,b`:

* `x₃=(1,1)`: `a=b=1≠0` ⇒ `(1,1)=(0,1)`, o sea **`x₃=x₁`**.
* `x₅=(2,2)`: `a=b=2≠0` ⇒ `(2,2)=(0,2)`, o sea **`x₅=x₂`**.
* `x₄=(1,2)`: `a=1,b=2`, distintos y no nulos ⇒ (B): `x₄=β₁+β₂` con
  `β₁=(1−2,2)=(2,2)=x₅` y `β₂=(1,2−1)=(1,1)=x₃`. Entonces **`x₄=x₃+x₅`**.
  Además `a+b=1+2=0` en `ℤ/3` ⇒ (V) se aplica también, independientemente: **`x₄=0`**.
* `x₁,x₂` (una sola entrada no nula cada uno): ninguna relación de (B)/(V) los toca
  directamente (hacen falta *dos* entradas no nulas).

---

## Etapa 3: la matriz de relaciones y su reducción (Smith, `cokernel_group`)

Aquí es donde el ejemplo de `03` §1.2 sustituye variable por variable a mano. El código en
cambio arma una **matriz entera** con una fila por relación y una columna por generador, y la
reduce mecánicamente. Se reproduce ese proceso aquí.

### `H=⟨(12)⟩`: matriz `2×2`

Generadores `(x₁,x₂)`. Relaciones `R1: x₂−x₁=0` y `R2: x₂=0`:

               x₁   x₂
    R1:       −1    1
    R2:        0    1

`R2` ya es un pivote unitario en `x₂`: sustituyendo `x₂=0` en `R1` da `−x₁=0`, o sea `x₁=0`.
No queda ningún generador libre: el cokernel es el **grupo trivial**, `B_2(⟨(12)⟩)=0`.
(Coincide con la Etapa 2.)

### `H=⟨(123)⟩`: matriz `4×5`

Generadores `(x₁,x₂,x₃,x₄,x₅)`. Las 4 relaciones de la Etapa 2, escritas como filas
(coeficiente de cada generador, suma `=0`):

               x₁   x₂   x₃   x₄   x₅
    R1:       −1    0    1    0    0     (x₃=x₁)
    R2:        0   −1    0    0    1     (x₅=x₂)
    R3:        0    0   −1    1   −1     (x₄=x₃+x₅)
    R4:        0    0    0    1    0     (x₄=0)

**Eliminación** (exactamente el paso "eliminate generators using relations with a
coefficient `±1`" de `bc_note.tex` §Method, Paso 3): cada fila tiene un `±1` que sirve de
pivote.

1. `R4` fija `x₄=0` directamente.
2. `R1` fija `x₃=x₁`.
3. `R2` fija `x₅=x₂`.
4. Sustituyendo `x₃=x₁`, `x₅=x₂`, `x₄=0` en `R3`: `0=x₁+x₂`. Esta es la única relación que
   sobrevive entre los generadores no eliminados `(x₁,x₂)`.

Matriz residual, `1×2`: `[1, 1]` (relación `x₁+x₂=0`). Forma normal de Smith de `[1,1]`:
como `mcd(1,1)=1`, es `[1,0]` tras operaciones de columna, lo que dice que el cokernel de
esta matriz residual es libre de rango 1 (un generador se pinta como combinación del otro
y desaparece, el otro queda libre, sin torsión). Concretamente: de `x₁+x₂=0` despejamos
`x₂=−x₁`, y `x₁` queda **libre**, sin ninguna relación adicional que lo mate.

Resultado, **antes de cociente por conjugación**: `B_2(⟨(123)⟩)=ℤ`, generado por `x₁`. Ya
sabemos también `x₂=−x₁`, `x₃=x₁`, `x₅=−x₁`, `x₄=0` en términos de ese único generador.

### El cociente por conjugación `(C_{(H,Y)})`

De la Etapa 1: el estabilizador de `[⟨(123)⟩,⟨(123)⟩]` es todo `𝔖_3`, y su imagen en
`Aut(ℤ/3)` es la inversión completa `b↦−b`. Esta acción manda el carácter `1↦2=−1`, así que
manda el generador `x₁=(0,1)` a `(0,2)=x₂`. La relación de conjugación exige
`x₁ = x₁^g = x₂`. Pero ya sabíamos `x₂=−x₁` (de la Etapa 3). Juntando ambas:

    x₁ = x₂ = −x₁     ⟹     2x₁ = 0.

Esto es una relación más, que se puede ver como agregar una fila `[2]` a la matriz residual
de `1` columna (`x₁` solo, ya que `x₂` se sustituyó). Forma normal de Smith de `[2]`: ya está
diagonal, factor invariante `2`. Cokernel: **`ℤ/2`**.

    B_2([⟨(123)⟩,⟨(123)⟩]) = ℤ/2.

(Aquí se ve concretamente por qué el orden importa: la Etapa 3 sin el cociente da `ℤ`, y el
cociente por conjugación es una relación **adicional**, no algo mezclado con las relaciones
`(B)`, `(B2')`, `(V)` de la Etapa 2. En el código las dos cosas se calculan en la misma
llamada a `bn_quotient`, pasándole de una vez la lista de permutaciones de la conjugación
junto con las relaciones internas, pero conceptualmente son dos pasos distintos, como aquí.)

---

## Etapa 4: ensamblar (suma directa, función `bc`)

    BC_2(𝔖_3) = B_2([⟨(12)⟩,⟨(12)⟩]) ⊕ B_2([⟨(123)⟩,⟨(123)⟩]) = 0 ⊕ ℤ/2 = ℤ/2.

Coincide con el valor publicado en el paper (§4) y con `03` §1.2, `validate.jl`, y
`bc_note.tex` Tabla 1. Las dos rutas (aquí, matricial paso a paso, y `03`, por sustitución
directa de identidades) son el mismo cálculo visto de dos formas, no dos verificaciones
independientes (esa verificación independiente, con un algoritmo genuinamente distinto, es
`bc_direct`, ver `04` §4.6).

---

## Para practicar

Repetir este mismo ejercicio (las 4 etapas, con matrices explícitas en la Etapa 3) para:

* `H=ℤ/2×ℤ/2` con la conjugación completa de `Aut(H)=𝔖_3` (el resultado ya está en `03`
  §1.4, sin matrices: es un buen segundo ejercicio, con generadores `p,q,r` en vez de
  `x₁,…,x₅`).
* `𝔇_5` (`03` §1.3): tiene una matriz residual `2×2` en vez de `1×2`, un paso más rico.
* Verificarlo contra el código: `bc(bc_structure(symmetric_group(3)), 2)` con
  `return_presentation=true` en `bn_quotient` imprime exactamente las matrices de la Etapa 3
  (ver `04` §4.4 y la Parte B de `07` para otro uso de esa misma opción).
