# Hoja de teoría modular con ejemplos: GL₂(𝔽₂) y GL₂(𝔽₃)

Escrita por Claude (IA) el 17 nov 2026 a petición del estudiante. Los números de las tablas (matrices de descomposición, de Cartan,
caracteres de Brauer, descomposiciones de módulos) **se calcularon con GAP** (scripts `modular_gl2_decomposition.g` y
`modular_gl2_modules.g` en esta carpeta; se corren con `julia --project=bc` desde el repositorio de Julia, ver abajo). Lo demás es teoría estándar.

## 0. Tres hechos que usarás todo el tiempo
1. Si `p | |G|`, Maschke falla: hay módulos indescomponibles no simples.
2. Los **simples** sobre 𝔽̄ₚ son tantos como clases de conjugación **p-regulares** (orden no divisible por p).
3. Un **proyectivo** es sumando directo de `kG`. Si `|G|ₚ = 1` para un carácter ordinario de grado `χ(1)`, o más generalmente si
   `|G|ₚ` divide `χ(1)`, su reducción es **simple y proyectiva** (bloque de defecto 0). Ejemplo canónico: **Steinberg**, dimensión `p` en GL₂(𝔽ₚ).

## 1. GL₂(𝔽₂) ≅ S₃ (orden 6, p = 2)

**Simples.** Clases 2-regulares: `1` y los 3-ciclos → 2 simples: el trivial `1` y el natural `V = 𝔽₂²` (dim 2 = Steinberg).

* `V` es simple: las 3 rectas `⟨e₁⟩, ⟨e₂⟩, ⟨e₁+e₂⟩` son permutadas transitivamente por el 3-ciclo, así que ninguna es invariante.
* `V* ≅ V` (porque `det = 1` sobre 𝔽₂; GAP: isomorfos). Por eso tu intertwiner `W` del informe existe.

| carácter ordinario | `1` | `sgn` | `ρ` (dim 2) |
|---|---|---|---|
| reducción mod 2 | `1` | `1` | `V` |

* Matriz de descomposición `D = [[1,0],[1,0],[0,1]]`, Cartan `C = DᵀD = [[2,0],[0,1]]`.
* Cubiertas proyectivas: `P(V) = V` (dim 2, simple y proyectivo), `P(1)` de dim 2 con factores `1,1`.
  Comprobación: `dim kG = 1·2 + 2·2 = 6`.
* **Brauer:** `φ_V` vale `2` en `1` y `−1` en el 3-ciclo (autovalores `ω, ω²` ∈ 𝔽₄ se levantan a `ω + ω² = −1`).

**Ejemplos concretos.**
* *Maschke falla:* el elemento `[[1,1],[0,1]]` (orden 2) sobre 𝔽₂²: la recta `⟨e₁⟩` es invariante y no tiene complemento invariante (indescomponible, no simple).
* *Módulo de permutación en 𝔽₂³ (3 puntos de ℙ¹(𝔽₂)):* `= 1 ⊕ V` (GAP: sumandos de dim 1 y 2). `V` se desprende porque es proyectivo.
* *Tu dato:* `B₂(𝔽₂²) = (ℤ/2)²` es, como `GL₂(𝔽₂)`-módulo, `V* ≅ V`: es el **módulo simple y proyectivo**, no hay extensiones posibles con otros.

## 2. GL₂(𝔽₃) (orden 48, p = 3)

Sale del centro `{±1}` y del cociente `PGL₂(𝔽₃) ≅ S₄`.

**Clases** (orden del representante): `1, −1 (2), diag(1,−1) (2), orden 3, orden 6, orden 4, orden 8, orden 8`. Las **3-regulares** son 6
(`1, −1, diag(1,−1), orden 4, dos de orden 8`) → **6 simples** sobre 𝔽̄₃.

**Simples** `L(a,b) = Symᵃ V ⊗ detᵇ`, `0 ≤ a ≤ 2`, `b ∈ {0,1}` (GAP da dimensiones `1,1,2,2,3,3`):

| simple | dim | cómo es |
|---|---|---|
| `1`, `det` | 1 | trivial y el carácter `det : G → {±1}` |
| `V`, `V⊗det` | 2 | natural `𝔽₃²` y su torcido; el centro `−1` actúa como `−1` |
| `St`, `St⊗det` | 3 | `St = Sym²V` (GAP: `V⊗V` tiene factores de dim 3 y 1, es decir `Sym²V ⊕ det`) |

**Ordinarios y su reducción** (grados `1,1,2,2,2,3,3,4`; matriz de descomposición de GAP):

| ordinario | grado | reducción mod 3 |
|---|---|---|
| trivial | 1 | `1` |
| `det` | 1 | `det` |
| cuspidal con centro trivial (viene de `S₄ → S₃`) | 2 | `1 + det` |
| dos cuspidales con centro `−1` | 2 | `V`, `V⊗det` (cada una simple) |
| Steinberg y Steinberg⊗det | 3 | `St`, `St⊗det` (simples **y** proyectivos) |
| serie principal `Ind_B^G(1 ⊗ sgn)` | 4 | `V + V⊗det` |

**Bloques** (GAP): hay 4. Dos de defecto 0 (`St`, `St⊗det`) y dos de defecto 1:
* `B₀ = {1, det}`, Cartan `[[2,1],[1,2]]`, cubiertas proyectivas de dim 3: `P(1) = 1 / det / 1` (uniserial).
* `B₁ = {V, V⊗det}`, Cartan `[[2,1],[1,2]]`, cubiertas de dim 6: `P(V) = V / (V⊗det) / V`.
* Comprobación: `dim kG = 3+3 + 2·6+2·6 + 3·3+3·3 = 48`.

**Caracteres de Brauer** (clases de orden `1, 2(central), 4, 8, 8, 2(diag(1,−1))`, `ζ = E(8)`):

| | `1` | `−1` | orden 4 | orden 8 | orden 8' | `diag(1,−1)` |
|---|---|---|---|---|---|---|
| `φ_V` | 2 | −2 | 0 | `−(ζ+ζ³)` | `ζ+ζ³` | 0 |
| `φ_St` | 3 | 3 | −1 | −1 | −1 | 1 |

(`ζ+ζ³ = √−2`. Los valores se levantan eigenvalores de 𝔽₉ a ℂ; por eso aparece `√−2`.)

**Ejemplos concretos.**
* *Módulo de permutación sobre ℙ¹(𝔽₃) (4 puntos):* `= 1 ⊕ St` (GAP: sumandos de dim 1 y 3). `St` se separa por ser proyectivo.
* *Módulo de permutación sobre `G/Sylow₂` (3 puntos):* es `P(1)`: dim 3, factores `1,1,1`, un único submódulo maximal y un único minimal → **uniserial**.
* *Maschke falla:* `[[1,1],[0,1]]` sobre 𝔽₃² es indescomponible y no simple.
* *Tu dato (p = 3):* `B₂(𝔽₃²)` tiene rango 7 y sobre ℚ se parte como `St-torcido (dim 3) ⊕ serie principal (dim 4)`. Mod 3 los **factores de composición** son `St` (simple y proyectivo) más `V` y `V⊗det` (dim 2 cada uno).
  Ojo: esto da los factores de la reducción de una red; **no** dice cómo se parte la reducción.
* *Tu dato (p = 5):* la torsión `(ℤ/5)²` es un submódulo invariante donde `g` actúa como la identidad si `det g` es cuadrado no nulo mod 5 y como una involución fija en caso contrario (la acción factoriza por el carácter cuadrático de `det`, no es fiel); la extensión con el cociente libre no escinde.

## 3. Qué hacer con esto (ejercicios, en orden de coste)
1. A mano: `V` simple en GL₂(𝔽₂) y en GL₂(𝔽₃) (basta ver que ninguna recta es invariante: 3 y 4 rectas, acción transitiva).
2. A mano: `1 ⊕ V` en 𝔽₂³, y `1 ⊕ St` en 𝔽₃⁴ (complemento del vector `(1,…,1)` ⊕ suma cero; en 𝔽₃⁴ funciona porque `4 ≢ 0 mod 3`).
3. Con GAP (`MTX.CompositionFactors`, `MTX.Indecomposition`): repetir con `GL₂(𝔽₅)` (orden 480): simples `L(a,b)`, `0≤a≤4`, `b∈ℤ/4`: 20 simples.
4. Preguntarte: ¿la reducción mod `p` de la red `ℤ^46` de `B₂(𝔽₅²)` contiene como submódulo la torsión `(ℤ/5)²`? (No es lo mismo que `ℤ^46` como cociente.)

## 4. Cómo reproducir los números
```bash
export PATH="$HOME/.juliaup/bin:$PATH"; export JULIA_PKG_OFFLINE=true
cd ~/Groups/bc
julia --project=. -e 'using Oscar; GAP.Globals.Read(GAP.Obj("RUTA/modular_gl2_decomposition.g"))'
julia --project=. -e 'using Oscar; GAP.Globals.Read(GAP.Obj("RUTA/modular_gl2_modules.g"))'
```
Necesita el paquete `ctbllib` de GAP (viene con OSCAR). Qué **no** se verificó con código: las descripciones de `P(V)` por factores concretos
(salen de la matriz de Cartan, no de MeatAxe), la afirmación de que cada ordinario es el que digo cuando dos tienen el mismo grado (las dos
cuspidales de centro `−1` se distinguen por columna, no por nombre), y que los factores `V, V⊗det` de la serie principal sean exactamente esas
dos columnas (se lee de la matriz; el nombre `V` viene de que `φ_V` coincide con esas columnas de Brauer).

## 5. Lecturas
Serre, *Linear Representations of Finite Groups*, Parte III (reducción modular y Brauer); Alperin, *Local Representation Theory* (bloques,
proyectivos); Humphreys, *Modular Representations of Finite Groups of Lie Type* (GL₂ y Steinberg en característica `p`).
