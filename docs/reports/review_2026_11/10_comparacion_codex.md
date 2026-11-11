# 10 — Comparación con la auditoría de Codex (10 nov 2026)

Compara esta revisión (`docs/reports/review_2026_11/`, Claude) con `docs/reports/codex_audit_2026_11_10/` (Codex).
Las dos parten de los mismos commits (Lean `96bc293`, Julia `055d1b5`) y ninguna cambió código de producción.
Escrito el 11 nov 2026 después de leer completos los once informes de Codex y de comprobar por mi cuenta los
hallazgos que solo tenía Codex (columna «comprobación»).

## Conclusión

1. **Coinciden en lo principal.** Ninguna encontró un teorema final falso; las dos encontraron el desbordamiento
   `Int64` de Julia, el fixture `RmSorry` y el punto ciego del gate de axiomas, y las dos comprobaron que los
   corolarios abstractos para S₄, C₂×S₃ y A₅ compilan.
2. **No hay contradicciones de fondo.** Hay una corrección a mi revisión (L1, abajo) y diferencias de gravedad.
3. **Se complementan.** Codex cubrió justo lo que yo dejé sin hacer (documentación, familia `GL`, versión de 2024
   del artículo, notas de investigación) y encontró ahí dos errores matemáticos reales en las notas (M2, R1).
   Mi revisión cubrió más a fondo los comandos, las pruebas del puente, el rendimiento del build y recalculó los
   grupos desde la definición.
4. **La de Codex es más amplia y está mejor respaldada con evidencia** (logs y probes versionados, hashes de
   integridad). La mía es más profunda en cuatro dimensiones y quedó incompleta en una (07).

## Corrección a mi revisión

* **L1 estaba mal planteado.** Recomendé «decir en `TRUST.md` que `check` no exige la cadena de divisibilidad, o
  exigirla en los comandos». Ya está: `TRUST.md:81–82, 94` lo explica y `#snf_cert … strict` comprueba
  `SmithDiag d` y añade `List.IsChain (· ∣ ·) T` a la conclusión (`Cert/Cmd.lean:359, 476`). Codex lo dijo bien
  («la documentación de confianza ya reconoce esto»). Queda solo la observación: sin `strict`, la lista es *una*
  descomposición, no la canónica. Corregido en `02_lean_core.md` y en el `README.md` de esta carpeta.
* **A1, alcance.** Escribí que «236 auditados no significa todos». Codex cierra esa duda con un escáner directo
  (`probes/all_project_axioms.lean`, `Lean.collectAxioms`): **9128 declaraciones importadas, 1 infracción
  (`RmSorry`)**. Leí su log; no lo volví a ejecutar. Con eso, el hueco del gate es un defecto de la herramienta,
  no una dependencia oculta en el estado actual.

## Hallazgos comunes

| tema | Codex | Claude | diferencia |
|---|---|---|---|
| Desbordamiento `Int64` en `cokernel_group` | J1, alta | J1/C1, alta | mismo contraejemplo `[[1,2³²],[2³²,0]]`, reproducido por los dos. Codex añade 500 matrices pequeñas sin fallo y señala `Int(d)` en la línea 263. |
| `RmSorry` con `sorryAx` importado por la raíz | T1, alta | T1, media | Codex lo detecta con el escáner; yo por lectura. Mismo arreglo (sacar los tests negativos de la raíz). |
| El gate de axiomas omite listas de varias líneas | parte de T1 | A1, alta | Codex con entrada sintética; yo con salida real de Lean 4.35 (un axioma de `decide +native` pasa sin aviso). Además: nombres terminados en `'`, la comprobación de `sorry` busca comillas y Lean imprime acentos graves, `ci.sh:36` descarta las líneas de continuación. |
| Corolarios abstractos S₄, C₂×S₃, A₅ | probe `math_bridge_probe.lean` (los tres) | B1, experimento E2 (S₄) | mismo resultado: compilan con los tres axiomas estándar; ninguno está en producción. |
| `theorem52` es el mapa inducido por `Ψ` | comprobado por `rfl` | B4, comprobado por `rfl` | igual. |
| `check` no exige cadena de divisibilidad | bien descrito | L1, mal planteado | ver corrección arriba. |
| Núcleo SNF y verificador disperso correctos | 02 | 02 | igual; Codex añade casos frontera ejecutados (`0×3`, `3×0`, diagonal con negativos). |
| Convención `H ≠ 1`, `n ≥ 1` | M1, alta | D en 03, «límite documentado» | Codex comparó las tres versiones del artículo; yo solo arXiv v1. Ver abajo. |
| CI: 11 de 11 gates | sí | sí | — |

## Solo en Codex

| ID | qué | comprobación mía (11 nov) |
|---|---|---|
| M2, alta | Las notas `gl_module_notes.md:50–83` dicen que la fórmula de inducción parabólica vale igual al sumar sobre los supergrupos `Y ⊇ H` («the argument below is the same either way»). Es falso: el bloque complementario del parabólico permuta los `Y`. | **Confirmado.** Leí el pasaje; el conteo de Codex es correcto: en `𝔽₂³`, `n = 1`, hay 7 rectas y 5 subespacios que contienen a cada una (ella misma, 3 planos, el total), rango 35 frente a 7. No afecta a ningún teorema de Lean ni a los valores calculados; sí a las notas y a `docs/paper_notes/07_modulo_GL.md`. |
| R1, alta | `research_theory_claude.md:217`: idempotentes `e_Y = Σ_{Y′≥Y} μ(Y,Y′)[Y′]` para el producto por intersección. | **Confirmado a mano.** En la cadena `H < G`: `e_H = [H] − [G]`, `e_H² = [H] − 2[H] + [G] = −e_H`. La fórmula corregida de Codex (`Σ_{Y′≤Y} μ(Y′,Y)[Y′]`) sí da idempotentes ortogonales. Es una nota de investigación, no código. |
| M1, alta | El objeto de Lean es el grupo de arXiv v1 en grado positivo, o el cociente «nontriv» de la versión de 2024; `n = 0` da `0` en Lean. | No comprobado por mí (no leí la versión de 2024). Coincide con lo que anoté como límite; Codex tiene razón en que debe decirse en el enunciado público. |
| J2, media | `validate.jl` termina en `summary()` sin `exit` distinto de cero cuando hay fallos. | **Confirmado** leyendo el final del archivo. |
| T2, media | `Cmd.lean:330`: un target `0×n` con `n` no literal se toma como `0×0` y se rechaza. | Confirmado por lectura (`(t.nE.nat?).getD 0`); no ejecutado. No es de corrección. |
| T3, media | `scripts/modcert/cert_b.py` no valida que `p`, `ℓ` sean primos. | Confirmado que no hay ninguna comprobación de primalidad; el contraejemplo `ℓ = 4` no lo ejecuté. |
| T4, media | `memtime.py:13`, `profile_build.py:35` dividen `ru_maxrss` por 1024² y lo llaman GB; en macOS viene en bytes, así que sale 1024 veces mayor. | **Confirmado** por lectura. Consecuencia para mi informe 08: las cifras de memoria que cita (9,28 GB, 7,7 GB) vienen de R1/R9; valen si se midieron en Linux, y hay que revisarlas si alguna se midió en el Mac. |
| T5, media | El oráculo Julia rompe el título al releer una entrada con `CERT 1`. | No comprobado. |
| D1, media | El packet REVIEW está incompleto. | **Confirmado**: `python3 scripts/review_packet_check.py` termina en `FAIL`. |
| D2, media | `README.md:15, 71` aún dicen que `BCModel` no está enlazado con la definición abstracta, mientras `:26` anuncia `BridgeGeneral`. | **Confirmado** leyendo esas líneas. |
| — | Write-up: compila, 18 páginas, 23 `\todo`, fuera del objetivo de 3–10. | No comprobado. |
| R2, R3 | Unidad del anillo `R_H`; Teorema B necesita `p ≥ 5`; `rank B₂⁻`; frase sobre módulos de grupos cíclicos. | No comprobado. |
| — | 20 certificados (incluye `S₆`) verificados en Python exacto con 20 mutaciones rechazadas; 58 presentaciones cíclicas; apartamentos sobre `𝔽₂`; `validate.jl all` 88/88, `gl_verify 5/7`, Steinberg. | No repetido. |
| — | Medición: obligaciones de S₄ densas 36,8 s frente a dispersas 3,6 s (≈ tiempo de importar). | No repetido; coherente con lo documentado. |

## Solo en Claude

| ID | qué | estado |
|---|---|---|
| A2 | El gate textual no ve `decide +native`, `admit`, `sorryAx`, `debug.skipKernelTC`; no recorre `tests/`. | leído por el subagente |
| A3 | Con `debug.skipKernelTC true` y `snfCert.precheck false`, `#snf_cert` acepta un certificado corrupto y `#print axioms` no lo delata. | reproducido por el subagente |
| A4 | `" as "` queda como palabra reservada para quien importe los comandos. | reproducido por el subagente |
| A5–A10 | `TRUST.md` desfasado en cuatro frases; 25 archivos `.lean` que ningún gate compila; `dense_group` sin `WF`; el lector acepta `0_0`. | leído |
| B2 | `BCprime_decomp` es la forma débil de (5.2) y falta el Lema 5.1: por eso S₅ y S₆ son teoremas sobre matrices de Julia. | leído (Codex lo roza en «lo que no se obtiene de un certificado», sin nombrar la causa) |
| B3, B5–B11 | Calidad de las pruebas del puente: violación de capas, API de caracteres duplicada, pruebas largas. | leído |
| D-a, B7, D-c | Docstrings que citan lemas inexistentes; dos explicaciones que faltan en el write-up (`Θ₂` con `r` o `r − 1` entradas). | D-a reproducido |
| C2, C4 | `verify_certificates.jl` nunca lee el archivo guardado; errata `ℤ⁴⁶`/`ℤ⁷⁰` en `REPORT.md:305`. | reproducido por el subagente |
| 09 | **23 grupos recalculados desde la definición del §4** (subgrupos, caracteres, símbolos, relaciones, SNF propia), hasta `A₆`. Codex verificó las matrices dadas; esto verifica además que las matrices son las de `BC_n(G)`. | ejecutado por mí |
| E1–E6 | Rendimiento del build: S₄ y C₂×S₃ calculados dos veces, `import Mathlib` en los datos, `coverPtr` cuadrático, `vecMulS`. | leído; sin mediciones |

## Diferencias de método

| | Codex | Claude |
|---|---|---|
| Evidencia | logs, probes y hashes guardados en el repositorio; reproducible con comandos listados | experimentos en un directorio temporal; solo el script de recomputación quedó en el repositorio |
| Cobertura | las diez dimensiones, todas terminadas | nueve de diez; 07 sin hacer; `GL` y versión de 2024 sin cubrir |
| Profundidad | media y uniforme | mayor en comandos, puente, rendimiento y recomputación |
| Julia | ejecutó `validate all`, TOM, `gl_verify`, Steinberg | ejecutó `quick` y `crosscheck` sobre una copia |
| Estado | en commit, en su rama | sin commit |

## Lista unificada de prioridades (antes del 2 dic)

1. Gate de axiomas: analizar listas de varias líneas y fallar ante registros sin analizar (o sustituirlo por el
   escáner de Codex, que es más fuerte); ampliar los tokens prohibidos (A1, A2, T1).
2. Sacar los tests negativos de la raíz (T1).
3. Corolarios `BC2_*_abstract` y `theorem52_mk` (los dos informes; son enunciados nuevos: los revisa el estudiante).
4. Julia: aritmética exacta en `cokernel_group` y `exit` distinto de cero en `validate.jl` (J1, J2). En `~/Groups`.
5. Documentación: `README.md:15, 22, 71`; packet REVIEW; versión y convención del artículo en el enunciado público
   (M1); recortar el write-up (D1, D2).
6. Corregir en las notas la fórmula `GL` (M2) y los idempotentes de Möbius (R1) antes de citarlas en cualquier sitio.
7. Arreglos pequeños: `&" as "` (A4), rechazo de `debug.skipKernelTC` (A3), target `0×n` (T2), unidades de RSS (T4).
8. Solo si sobra tiempo: rendimiento del build (E2, E3).
