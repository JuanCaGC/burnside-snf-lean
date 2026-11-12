# Familia (d) — `Roadmap/*`: Möbius, corolario cruzado del Teorema 5.2, `Ψ` para S₃

> Guía en español; código en inglés. `archivo:línea` leído en la rama `claude/fervent-edison-6xfg1x`. Mapa general: [README.md](README.md).
> Procede de la tarea **R4** (`docs/reports/R4_formal_roadmap.md`). Las piezas iniciales de R4 aquí descritas no introducían la definición abstracta. Los módulos posteriores `Roadmap/Thm52Sym.lean`, `Roadmap/Thm52Rel.lean` y `Roadmap/Thm52Conj.lean` sí contienen definiciones y enunciados `REVIEW:`.

El **Teorema 5.2 (BC ≅ BC′)** está formalizado como `theorem52` en `Roadmap/Thm52Conj.lean`. La identificación con los bloques que usa Julia requiere además el **Lema 5.1 y la forma fuerte de (5.2)**, aún no probados. `BCprime_decomp` (`Roadmap/Thm52Decomp.lean`) prueba la forma débil. `BCModel` es el modelo ejecutable; `bridge_general` lo relaciona con la definición abstracta. La convención es arXiv v1 (dic. 2021), `H ≠ 1`, `n ≥ 1`; se excluyen `n = 0` y el sector trivial de 2024.

---

## 1. `SNFCert/Roadmap/Mobius.lean` (254 líneas) — Möbius en posets finitos y Lema 2.1 del paper

Imports: Mathlib (`IncidenceAlgebra`, subgrupos) — no importa nada del proyecto.

| declaración | línea | enunciado |
|---|---|---|
| `psi`, `phi` | `Mobius.lean:47`, `:51` | `Ψ`, `Φ` en coordenadas sobre `P → ℤ`: `(psi c) h' = ∑_{h ≥ h'} c h`; `(phi c) h' = ∑_{h ≥ h'} μ(h',h) c h` (`P` poset finito) |
| `sum_swap_Ici`, `sum_Ici_delta` | `:56`, `:68` | lemas de intercambio de sumas |
| **`phi_psi`** | `:76` | `Φ ∘ Ψ = id` para **cualquier poset finito** (Mathlib solo tiene inversión con top o bottom) |
| **`psi_phi`** | `:88` | `Ψ ∘ Φ = id` |
| `psiPhiEquiv` | `:98` | `(P → ℤ) ≃ₗ[ℤ] (P → ℤ)` |
| `indicator_inf_eq` | `:116` | `[x ⊓ a = c] = ∑_{y∈[c,a], y ≤ x} μ(c,y)` |
| **`weisner_inf_le`** | `:132` | `∑_{x ≤ t, x ⊓ a = c} μ(x,t) = 0` si `¬ t ≤ a` |
| **`weisner_inf`** | `:164` | teorema de Weisner dual (retículo finito con top, `a ≠ ⊤`) |
| `subgroupLFO` | `:180` | los retículos de subgrupos finitos son localmente finitos |
| **`lemma_2_1`** | `:189` | **Lema 2.1 del paper**: `∑_{H ⊓ H' = H''} μ(H,⊤) = 0` para `H'' ≤ H' ≠ ⊤` (el paper lo toma abeliano; la prueba no lo usa) |
| **`lemma_2_1'`** | `:199` | forma usada en la prueba del Teorema 5.2: `∑_{K ≤ H, K ⊓ H' = H''} μ(K,H) = 0` si `¬ H ≤ H'` |
| **`mu_map`** | `:218` | `μ` solo depende del intervalo: si `e : α ↪o β` lleva cada `[a,b]` sobre `[e a, e b]`, `μ_β(e a, e b) = μ_α(a,b)` |

**Idea de la prueba.** `phi_psi`/`psi_phi`: intercambiar el orden de suma y usar `∑_{x∈[a,b]} μ(a,x) = [a=b]` (Mathlib `sum_Icc_mu_right/left`).
`weisner_inf_le`: `indicator_inf_eq` expresa el indicador como suma de `μ`, y `∑_{x∈[y,t]} μ(x,t) = [y=t]` es `0` porque `y ≤ a` y `¬ t ≤ a`. `mu_map`: inducción fuerte sobre `|Icc a b|`.
**Axiomas:** el propio archivo termina con `#print axioms` de `phi_psi`, `psi_phi`, `weisner_inf`, `lemma_2_1`, `weisner_inf_le`, `lemma_2_1'`, `mu_map` (`Mobius.lean:248-254`); cuando se compile deben listar solo los estándar — ver [trust_map.md](trust_map.md) para lo que pude confirmar.
**Revisar tú:** que `psi`/`phi` coinciden con `Ψ`/`Φ` del paper §2 (D1) *como mapas sobre un poset*; las versiones sobre símbolos están ahora en `Roadmap/Thm52Sym.lean` (`Psi`, `Phi`).
**No creer:** que esto pruebe el Teorema 5.2 ni la Proposición del paper que usa Möbius sobre `𝓗` (abelianos): solo son los lemas puramente combinatorios.

## 2. `SNFCert/Roadmap/Thm52Cross.lean` (65 líneas) — corolario cruzado (R4 paso 1)

Imports: `SparseInstances`, `BC.BC2S3`, `BC.BC2S4`, `BC.BC2C2S3` — para estos tres grupos; `SNFCert/Thm52CrossMore.lean` añade A₅, D₅ y D₇.

| teorema | línea | enunciado |
|---|---|---|
| `s3GroupEquiv` | `Thm52Cross.lean:34` | `(Π i : Fin [2].length, ZMod ([2].get i)) ≃+ ZMod 2` |
| **`thm52_S3_iso_BCModel`** | `:41` | `Nonempty (Coker (SparseMat.toMat 10 7 Data.Sparse.S3.A) ≃+ BCModel 2 s3E)` |
| **`thm52_S4_iso_BCModel`** | `:48` | `… 54 32 Data.Sparse.S4.A … BCModel 2 s4E` |
| **`thm52_C2S3_iso_BCModel`** | `:55` | `… 59 42 Data.Sparse.C2xS3.A … BCModel 2 c2s3E` |

**Idea.** Composición de términos existentes: `S3_sparse_group` (familia (b)) ∘ `BC2_S3` (familia (c))⁻¹; nada nuevo se calcula.
**Lo que SÍ dice:** los grupos presentados por la matriz de Julia y por el modelo directo son isomorfos *como grupos abstractos* para S₃, S₄ y C₂×S₃ (n=2).
**Lo que NO dice** (docstring `Thm52Cross.lean:21-27`): no dice que el isomorfismo sea el inducido por `Ψ`/`Φ` del paper; no prueba el Teorema 5.2; no dice nada para otros `G`, `n`. Son dos cálculos separados que dan el mismo grupo. Los teoremas `thm52_A5_iso_BCModel`, `thm52_D5_iso_BCModel` y `thm52_D7_iso_BCModel` amplían esta comparación; D₅/D₇ usan tablas de `data/crossmore/`, sin identificar formalmente esas tablas con los grupos de Mathlib.

## 3. `SNFCert/Roadmap/PresentedIso.lean` (70 líneas) — isomorfismo de grupos presentados por certificado

* `cokerMap A₁ A₂ Q P h` (`PresentedIso.lean:31`): el mapa de `Coker A₁ → Coker A₂` inducido por `x ↦ x * Q` cuando `A₁ * Q = P * A₂`.
* `cokerMap_mk` (`:39`): sobre generadores es `x ↦ x ᵥ* Q`.
* **`cokerEquivOfCert`** (`:46`): con seis matrices `Q R P₁ P₂ M N` y cuatro ecuaciones
  `A₁ Q = P₁ A₂`, `A₂ R = P₂ A₁`, `R Q = 1 + M A₂`, `Q R = 1 + N A₁`, se obtiene `Coker A₁ ≃+ Coker A₂`.
  **Idea:** `Q` y `R` inducen mapas bien definidos en los cocientes (primeras dos ecuaciones) y son mutuamente inversos módulo relaciones (últimas dos: la diferencia está en el span de filas, `x ᵥ* M` o `x ᵥ* N`).
  Imports: solo `SNFCert.Core`. Sin `REVIEW:`.

## 4. `SNFCert/Roadmap/PsiS3.lean` (75) y `PsiS3Data.lean` (94, GENERADO) — `Ψ` explícito para S₃, n=2

* `PsiS3Data.lean`: listas `Q R P1 P2 M N` (`PsiS3Data.lean:10,23,32,60,72,81`), generadas por `scripts/r4_psi_s3.py` (**productor no confiable**).
* `PsiS3.lean`: `A1 := toMat 26 11 Data.BCModelS3.A` (matriz del modelo), `A2 := SparseMat.toMat 10 7 Data.Sparse.S3.A` (matriz del Teorema 5.2 de Julia) (`:35-36`);
  `Q` (11×7) = el mapa inducido por `Ψ` seguido de "enviar un símbolo a la columna del representante de su clase de conjugación de pares `(H,Y)`" (para S₃, `Ψ` es la identidad sobre los 11 símbolos porque todo subgrupo abeliano tiene orden primo y `Θ₂ = 0`).
* `eq1 … eq4` (`PsiS3.lean:44-47`): las cuatro ecuaciones, `by decide +kernel`.
* `PsiS3.equiv` (`:50`), `equiv_mk` (`:53`): isomorfismo explícito cuyo mapa sobre generadores es `x ↦ x * Q`.
* **`thm52_S3_psi_iso`** (`:63`): `Nonempty (Coker (SparseMat.toMat 10 7 Data.Sparse.S3.A) ≃+ BCModel 2 s3E)`, ahora con un isomorfismo **explícito**.

**Lo que SÍ prueba:** existencia de un isomorfismo cuya fórmula sobre generadores es la matriz `Q`.
**Lo que NO prueba** (docstring `PsiS3.lean:22-30`): que `Q` sea de verdad `Ψ` + Lema 5.1 en general (esa identificación de las columnas de `A2` con símbolos se *lee* de la estructura de las matrices, no se prueba); nada para otros `G`, `n`.
Los datos (`Q`, `R`, …) no son confiables: si fueran incorrectos, `decide +kernel` fallaría.

## 5. Estado del camino (R4)

R4 §7 propuso 13 lemas L0–L12. Hoy `theorem52` prueba el Teorema 5.2 (BC ≅ BC′), y `theorem52_mk`/`theorem52_symm_mk` identifican los mapas inducidos por `Psi`/`Phi`. `bridge_general` y `abstract_of_model` transfieren los cálculos del modelo a la definición abstracta: S₃ (`BC2_S3_abstract_general`), S₄, C₂×S₃ y A₅ (`BC2_S4_abstract`, `BC2_C2S3_abstract`, `BC2_A5_abstract` en `SNFCert/AbstractExamples.lean`). Faltan el Lema 5.1 y la forma fuerte de (5.2): S₅ y S₆ siguen siendo solo **certificados de la matriz de Julia**.
Un esqueleto con tipos comprobados está en `experiments/R4/RoadmapSkeleton.lean` (**no** en el build) — `NO VERIFICADO` por mí.
Evidencia de R4 que **no** es prueba en Lean: `scripts/r4_psi_check.py` (Ψ∘Φ = Φ∘Ψ = Id y `Ψ(R_BC) ⊆ R_BC′`, 17 pares `(G,n)`), `scripts/r4_check_mobius.py`.
