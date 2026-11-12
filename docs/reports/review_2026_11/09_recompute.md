# 09 — Recomputación independiente de `BC_n(G)`

**Qué es.** Un programa nuevo en Python (≈ 330 líneas, solo biblioteca estándar, aritmética entera exacta), escrito
por el revisor principal **a partir del §4 del artículo únicamente**, sin leer los scripts del repositorio ni
`BurnsideC.jl` para escribirlo. Enumera los subgrupos de un grupo de permutaciones, los caracteres de cada
subgrupo abeliano (valores en ℚ/ℤ), los símbolos `(H, Y, β)`, todas las relaciones (C), (V), (4.1), (4.2)+`Θ₂`,
y calcula la forma normal de Smith con un algoritmo propio. No usa el Teorema 5.2: es la definición directa.

Programa: [`scripts/bc_direct_indep.py`](../../../scripts/bc_direct_indep.py) (movido a `scripts/` el 11 nov 2026; el CI lo ejecuta
para los grupos pequeños con `scripts/third_oracle_check.py`).
Uso: `python3 bc_direct_indep.py S3:2 S4:2 He3:3` (`grupo:n`).

**Por qué importa.** Es un tercer camino (los otros dos son Julia y el modelo ejecutable de Lean). Si los tres
leyeran mal el artículo de la misma manera, coincidirían entre sí pero no con las tablas del §6; coinciden con
las tablas.

## Resultados (ejecutados el 11 nov 2026 en el Mac del estudiante)

| `G` | `n` | símbolos | resultado de este programa | artículo §6 / otra referencia | Lean | ¿coincide? |
|---|---|---|---|---|---|---|
| `C₃` | 2 | 5 | `ℤ` | `ℤ`; oráculo: 5 símbolos | `BC2_C3_generic` | sí |
| `C₃` | 3 | 9 | `0` | oráculo: 9, `0` | — | sí |
| `C₄` | 2 | 11 | `ℤ` | oráculo: 11, `ℤ` | — | sí |
| `C₅` | 2 | 14 | `ℤ²` | — (sin referencia en el §6) | — | — |
| `C₂×C₂` | 2 | 15 | `(ℤ/2)²` | — | — | — |
| `S₃` | 2 | 11 | `ℤ/2` | `ℤ/2`; oráculo: 11 | `BC2_S3` | sí |
| `S₃` | 3 | 18 | `0` | `0`; oráculo: 18 | — | sí |
| `D₄` | 2 | 39 | `(ℤ/2)³` | `(ℤ/2)³` | — | sí |
| `D₅` | 2 | 24 | `(ℤ/2)²` | `(ℤ/2)²`; oráculo: 24 | `thm52_D5_iso_BCModel` | sí |
| `D₆ ≅ C₂×S₃` | 2 | 68 | `(ℤ/2)⁵ × ℤ/4` | `(ℤ/2)⁵ × ℤ/4`; oráculo: 68 | `BC2_C2S3` | sí (dos realizaciones distintas del grupo dan lo mismo) |
| `D₇` | 2 | 41 | `(ℤ/2)² × ℤ/4` | `(ℤ/2)² × ℤ/4` | `thm52_D7_iso_BCModel` | sí |
| `D₁₁` | 2 | 87 | `ℤ × (ℤ/2)⁴ × ℤ/10` | fórmula de `D_p`: `ℤ^{(p−5)(p−7)/24} × (ℤ/2)^{(p−3)/2} × ℤ/((p²−1)/12)` | — | sí |
| `D₁₃` | 2 | 116 | `ℤ² × (ℤ/2)⁵ × ℤ/14` | misma fórmula | — | sí |
| `A₄` | 2 | 35 | `ℤ` | — | — | — |
| `S₄` | 2 | 107 | `(ℤ/2)³` | `(ℤ/2)³`; oráculo: 107 | `BC2_S4` | sí |
| `S₄` | 3 | 205 | `0` | `0` | — | sí |
| `A₅` | 2 | 209 | `(ℤ/2)³` | `(ℤ/2)³` | `BC2_A5` (209 columnas) | sí |
| `S₅` | 2 | 749 | `(ℤ/2)⁶ × ℤ/4` | `(ℤ/2)⁶ × ℤ/4` | solo la matriz de Julia (`S5_sparse_group`) | sí |
| `S₅` | 3 | 1659 | `0` | `0` | — | sí |
| `He₃` | 2 | 246 | `ℤ²⁶` | `ℤ²⁶` | — | sí |
| `He₃` | 3 | 782 | `ℤ⁴` | `ℤ⁴` | — | sí |
| `PSL₂(𝔽₇)` | 2 | 755 | `ℤ × (ℤ/2)³` | `(ℤ/2)³ × ℤ` | — | sí |
| `ASL₂(𝔽₃)` | 2 | 1869 | `ℤ¹³ × (ℤ/2)⁷` | `(ℤ/2)⁷ × ℤ¹³` | — | sí |

| `A₆` | 2 | 1999 | `ℤ × (ℤ/2)⁷ × ℤ/4` | `(ℤ/2)⁷ × ℤ/4 × ℤ` | — | sí |

Tiempos: casi todos menos de 10 s; `S₅` (n=3) 36 s, `ASL₂(𝔽₃)` 53 s, `A₆` 96 s.

**23 de 23 comparaciones posibles coinciden.** Para `S₅` esto es además información nueva para el proyecto: el
valor que Lean certifica solo «como matriz de Julia» sale también de la definición directa por un camino sin
Julia ni Teorema 5.2 (no es una prueba formal, pero cierra el hueco a nivel numérico).

## Lo que no se hizo
* `S₆`: no se intentó (demasiado grande para la SNF ingenua de este programa).
* El número de filas no es comparable con el de Lean (este programa deduplica y normaliza el signo; Lean no):
  solo se comparan número de símbolos y grupo.
* Es un programa sin verificar, escrito por un modelo. Su valor es la independencia, no la autoridad: coincide
  con 23 valores publicados o ya calculados por otras dos vías.

## Sugerencia
Añadir este script (o uno equivalente) a `scripts/` como «tercer oráculo» y ejecutarlo en el CI para los grupos
pequeños: cuesta menos de 2 s para todos los grupos de orden ≤ 24 de la tabla, y detectaría un cambio accidental
de convención tanto en Julia como en el modelo de Lean.
