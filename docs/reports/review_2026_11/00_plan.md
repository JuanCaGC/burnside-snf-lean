# Revisión exhaustiva del proyecto (10 nov 2026) — plan

Pedido del estudiante: revisar **todo** lo que hay (Lean y Julia): corrección matemática, resultados, opciones de
mejora y optimización. Revisor principal: Claude (modelo `claude-fable-5-2`), con subagentes del mismo modelo para
las dimensiones que se pueden leer en paralelo. Árbol revisado: `master` = `96bc293` (Lean) y
`~/Groups` = `055d1b5` (Julia, solo lectura).

## Qué significa «correcto» aquí
Tres preguntas distintas, que no hay que mezclar:

1. **¿Lo que Lean acepta es lo que decimos que acepta?** (enunciados, hipótesis vacías, axiomas, casos frontera).
2. **¿Los objetos formalizados son los del artículo?** (símbolos, (C), (V), (B2)+Θ₂, Teorema 5.2, Lema 5.1), contra
   el PDF de arXiv:2112.12801v1 (`~/Groups/bc/paper.pdf`) y la versión de 2024 (`paper_yang_site.pdf`).
3. **¿Los números son los correctos?** (tablas del artículo §6, salidas de Julia, certificados, fórmula de `D_p`).

## Dimensiones y quién las mira
| # | dimensión | archivos | quién | salida |
|---|---|---|---|---|
| 0 | línea base: CI completo (11 gates), axiomas | `scripts/ci.sh` | principal | `01_baseline.md` |
| 1 | teoría núcleo y verificador (enunciados y casos frontera) | `Core`, `Torsion`, `Checker`, `Sparse/*` | principal | `02_lean_core.md` |
| 2 | definición de `BC_n(G)`: modelo ejecutable y formalización abstracta contra el artículo | `BC/{Group,Char,Model,Declarative}`, `Roadmap/Thm52{Sym,Rel}`, `Mobius`, `BridgeGeneral` | principal | `03_definition_vs_paper.md` |
| 3 | comandos y superficie de confianza | `Cert/*`, `Lib/*`, `TRUST.md`, exportadores | subagente A | `04_commands_trust.md` |
| 4 | pruebas del puente: vacuidad, hipótesis sin usar, calidad y simplificación | `Roadmap/*` | subagente B | `05_bridge_proofs.md` |
| 5 | Julia: matemáticas de `BurnsideC.jl`, validaciones, scripts `gl_*`, informe y nota | `~/Groups/bc/*` | subagente C | `06_julia.md` |
| 6 | coherencia de lo documentado con el código y con el artículo | `README`, `TRUST`, `NOTES`, `paper/writeup.tex`, `docs/**`, borradores de Overleaf | subagente D | `07_docs_claims.md` |
| 7 | rendimiento y optimización (Lean y build) | `BC/Fast`, `BC/StageF/*`, `Data/*`, `lakefile.toml`, informes R1/R9/C1 | subagente E | `08_performance.md` |
| 8 | recomputación independiente de resultados | script nuevo en el scratch, sin mirar los existentes | principal | `09_recompute.md` |
| 9 | síntesis: hallazgos verificados, prioridades, qué no se revisó | — | principal | `README.md` (este directorio) |

## Reglas de la revisión
* Solo lectura sobre el código: no se cambia ningún `.lean`, `.jl` ni script durante la revisión; los arreglos se
  proponen y se hacen después, con el visto bueno del estudiante. `~/Groups` no se toca.
* Un solo `lake build` a la vez (24 GB de RAM): solo el revisor principal ejecuta Lean; los subagentes leen y, si
  hace falta, ejecutan Python o Julia ligeros.
* Cada hallazgo lleva: archivo y línea, qué se afirma, por qué es un problema, cómo reproducirlo, gravedad
  (`crítico` = un teorema dice algo falso o distinto de lo anunciado; `alto` = hueco de confianza o resultado sin
  respaldo; `medio` = mejora importante; `bajo` = limpieza) y estado de verificación (`reproducido`, `leído`,
  `sin verificar`).
* Los hallazgos de los subagentes no se dan por buenos: el revisor principal comprueba los de gravedad `crítico` y
  `alto` antes de pasarlos a la síntesis, y dice cuáles no pudo comprobar.
* Lo que ya se sabía y está documentado (H=1, n=0, tabla de grupo sin verificar, S₅/S₆ solo como matrices, `Q_p`
  sin identificar con `BC₂(D_p)`) se menciona solo si la revisión cambia su estado.

## Orden de ejecución
1. Lanzar el CI en segundo plano y los cinco subagentes.
2. Mientras tanto, dimensiones 1, 2 y 8 a mano.
3. Verificar los hallazgos graves de los subagentes; ejecutar los experimentos de Lean que pidan (uno a la vez).
4. Escribir la síntesis y hacer commit de `docs/reports/review_2026_11/`.
