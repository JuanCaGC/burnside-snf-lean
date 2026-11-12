# Familia (e) — `Modular/*`: certificados de estructura modular de `B_n(𝔽_p^r)` (tarea R6, prototipo)

> Guía en español; código en inglés. `archivo:línea` leído en la rama `claude/fervent-edison-6xfg1x`. Mapa general: [README.md](README.md).
> Informe de origen: `docs/reports/R6_modular_certificates.md` (**leerlo antes de defender esta parte**).

**De qué va.** `B_n(𝔽_p^r)` es un `ℤ[GL_r(𝔽_p)]`-módulo (finitamente presentado: `Coker R`). R6 construye en Python (`scripts/modcert/`) certificados de que (A) la acción de
`GL_r(𝔽_p)` está bien definida sobre `Coker R`; (B) `M ⊗ 𝔽_ℓ` tiene una serie de composición con factores irreducibles (criterio de Norton). Lean aquí prueba la **solidez de los
formatos de certificado** y comprueba por kernel dos instancias pequeñas. **No** prueba que `R` sea la matriz de `B_n(𝔽_p^r)` — esa es la identificación `scripts/modcert/bn.py`.

Los archivos descritos, salvo `Modular/Data/P2R3N3L2.lean`, están importados por la raíz a través de `SNFCert/Modular/All.lean` (`SNFCert.lean` tiene `import SNFCert.Modular.All`). Dependencias:
`Action` ← `Perm`; `Core` ← `Action`, `Reduction`; `Chain` y `Norton` solo importan Mathlib.

## `SNFCert/Modular/Action.lean` (95 líneas) — Certificado A

* `vecMul_mem_rowSpan` (`Action.lean:27`): si `R * P = X * R`, `P` manda `rowSpan R` en sí mismo.
* **`actionMap R P X h`** (`:35`): el endomorfismo de `Coker R` inducido por `P` (con `Submodule.mapQ`); `actionMap_mk` (`:39`).
* `cert_mul` (`:44`), `actionMap_mul` (`:50`: `P*Q` actúa "primero `P`, luego `Q`"), `cert_one` (`:57`), `actionMap_one` (`:61`).
* **`actionEquiv`** (`:77`; docstring `REVIEW:` en `:68`): si `P`, `Q` preservan el retículo (`R*P = X*R`, `R*Q = Y*R`) y `P*Q = 1 = Q*P`, `P` induce un **automorfismo** `Coker R ≃ₗ[ℤ] Coker R`; `actionEquiv_mk` (`:90`).
* **Idea de la prueba:** `mapQ` + las ecuaciones matriciales; las dos composiciones son la identidad por `hPQ`, `hQP`.
* **`REVIEW:` para ti** (`Action.lean:68-74`): convención de filas (`v ↦ v ᵥ* P`), y la lectura "`R*P = X*R` = cada relación movida por `P` sigue siendo combinación de relaciones".

## `SNFCert/Modular/Perm.lean` (64 líneas) — Certificado A barato (permutaciones)

* `permMat σ` (`Perm.lean:19`): `e_r ᵥ* permMat σ = e_{σ r}`.
* `mul_permMat` (`:21`), `permMat_mul` (`:30`): `(A * permMat σ) r c = A r (τ c)` y `(permMat π * A) r c = A (π r) c`.
* **`certA_of_perm`** (`:40`): si `σ` biyectiva con inversa `τ` y `∀ r c, R r (τ c) = R (π r) c`, entonces `R * permMat σ = permMat π * R`. Es una verificación **entrada por entrada**, lineal en el tamaño de `R`, barata para el kernel.
* `permMat_mul_permMat` (`:46`), `permMat_map_mul` (`:55`).

## `SNFCert/Modular/Reduction.lean` (94 líneas) — `M ⊗ 𝔽_ℓ` como espacio explícito

Dado `Rk` (la reducción mod `ℓ` de `R`) y matrices `Q (n×d)`, `S (d×n)`, `Z (n×m)` sobre un cuerpo `K` con
`Rk*Q = 0`, `S*Q = 1`, `1 - Q*S = Z*Rk`:

* `rowSpanK` (`:26`), `reduction_ker` (`:28`: `rowSpanK Rk = ker (v ↦ v ᵥ* Q)`), `reduction_surj` (`:43`).
* **`reductionEquiv`** (`:53`; docstring `REVIEW:` en `:49`): `(Kⁿ ⧸ rowSpanK Rk) ≃ₗ[K] K^d`, `reductionEquiv_mk` (`:60`).
* `rowSpanK_stable` (`:68`), **`reductionEquiv_equivariant`** (`:77`): si `P*Q = Q*A`, la acción inducida corresponde a `u ↦ u ᵥ* A`.
* **No formalizado:** `M ⊗ 𝔽_ℓ = Kⁿ/rowSpan Rk` (exactitud derecha del producto tensorial); se trabaja directamente con el cociente (`Reduction.lean:6-8`).

## `SNFCert/Modular/Chain.lean` (108 líneas) — Certificado B (cadenas de submódulos)

* `colSpan` (`:28`), `colSpan_invariant` (`:30`): si `ρ*B = B*X`, el span de columnas de `B` es `ρ`-estable.
* **`chainSub T blk j`** (`:42`; docstring `REVIEW:` en `:38`): span de las columnas de `T` cuyo bloque es `< j`.
* `chainSub_mono` (`:45`), **`chainSub_invariant`** (`:52`): si `ρ*T = T*S` con `S` triangular superior por bloques, cada `chainSub T blk j` es `ρ`-estable.
* `finrank_chainSub` (`:79`), `finrank_chainSub_succ` (`:90`), `finrank_chainSub_top` (`:103`): `finrank = #{c | blk c < j}`; las dimensiones de los cocientes suman `d`.
* Convención de **columnas** (a diferencia del resto del repo, que usa filas). `Chain.lean` NO prueba irreductibilidad de los factores.

## `SNFCert/Modular/Norton.lean` (128 líneas) — criterio de Norton, sobre cualquier cuerpo

* `Stable ρ W` (`:30`), `stable_of_mem_adjoin` (`:35`).
* **`norton`** (`:50`; docstring `REVIEW:` en `:44`): `V` de dimensión finita sobre un cuerpo; `a` preserva todo subespacio estable; `ker a = K·v`, `ker aᵀ = K·w`; `v` genera `V` bajo `ρ`, `w` genera el dual ⇒ `V` es irreducible.
* **`norton_adjoin`** (`:120`): versión con `a ∈ Algebra.adjoin K (range ρ)`.
* **Idea:** `W` estable propio ≠ 0. Si `v ∈ W`, `W = V`. Si no, `a|_W` es inyectiva, luego biyectiva, así que `W ≤ range a ≠ V`; un funcional no nulo que anula `range a` está en `ker aᵀ = K·w`, `w` anula `W`; el anulador de `W` es `ρᵀ`-estable, contiene el spin de `w` = `V*`, luego `W = 0`. Contradicción.
* **Importante, qué NO incluye** (`Norton.lean:21-22`): la traducción de los datos matriciales (programa lineal para `a`, vectores `v`, `w`) a estas hipótesis. **El teorema de Norton no está conectado a ninguna instancia de matrices en Lean** (R6 §0 punto 7-8).

## `SNFCert/Modular/Data/*` (GENERADOS por `scripts/modcert/export_lean.py`) y `Audit.lean`

* `P2R2N2L2.lean` (123 líneas): `B_2(𝔽_2²)`, 3 símbolos, 3 relaciones `R = !![1,-1,-1; -1,1,-1; -1,-1,1]` (`:19`), `M⊗𝔽₂` de dimensión 2. Declaraciones: `certA0`, `certA0'`, `certA1`, `certA1'` (`:27-43`), `noncomputable def aut0`/`aut1 : Coker R ≃ₗ[ℤ] Coker R` (`:32`, `:46`; en `P3R2N2L3.lean` además `aut2`, `:60`), construidos con `actionEquiv`, `red_RQ/red_SQ/red_ker` (`:61-63`), `T_inv` (`:74`), `chain0/tri0/chain1/tri1` (`:92,93,108,109`), `dims` (`:112`), `invariant0/1`.
* `P3R2N2L3.lean` (157): `p=3, r=2, n=2, ℓ=3`, `R` 24×24 (`:19`), `M⊗𝔽₃` de dimensión 7 con `blk = [0,0,1,1,2,2,2]` (cadena de 3 bloques), `dims : finrank (chainSub T blk 3) = 7` (`:142`).
* `P2R3N3L2.lean` (115): `p=2, r=3, n=3`, `R` 84×28, `M⊗𝔽₂` de dimensión 8. **⚠ NO está importado por `Modular/All.lean` ni por la raíz** (comprobado en los imports de `Modular/All.lean` y `SNFCert.lean`), de modo que `lake build` **no lo compila**. `NO VERIFICADO` si compila.
* `Audit.lean` (19): `#print axioms` de `actionEquiv`, `certA_of_perm`, `chainSub_invariant`, `finrank_chainSub_top`, `reductionEquiv_equivariant`, de las instancias y de `norton`, `norton_adjoin`, `stable_of_mem_adjoin`.

## Qué revisar tú y qué NO creer
* Tú: los cuatro docstrings `REVIEW:` (`Action.lean:68`, `Chain.lean:38`, `Reduction.lean:49`, `Norton.lean:44`) — dicen qué hipótesis de matrices equivalen a qué enunciado de álgebra lineal.
* **No creer** que estos archivos hablen de `BC_n(G)`: tratan de `B_n(𝔽_p^r)` y de un módulo `ℤ[GL_r(𝔽_p)]` dado por una matriz `R` generada por `bn.py` (Python), "validado numéricamente contra Julia pero no probado igual a `B_n` del paper" (R6 §0 punto 8, §1 T1).
* **No creer** que `Chain.lean` pruebe que los factores sean simples: eso necesita Norton + la traducción (no hecha).
* El resultado de que `B_3(𝔽_3²)⊗𝔽₃ ≅ St⊗det` (R6 punto 5) es de Python (COMPUTED), no de Lean.
