# review_fixes_2026_11 — Tanda 1 de arreglos tras la revisión de noviembre

Rama `claude/review-fixes-2026-11`, creada desde `master` (`96bc293`) el 11 nov 2026. Escrito por Claude (IA).
Origen: `docs/reports/review_2026_11/` (Claude, añadida a esta rama) y `docs/reports/codex_audit_2026_11_10/` (Codex,
que no está en esta rama). Nada está fusionado en `master`.

## Estado verificado
`bash scripts/ci.sh` en el Mac del estudiante, 11 nov 2026: **11 de 11 gates pasan** (`lake build` 97 s en caliente;
gate de axiomas: 246 declaraciones auditadas, 234 con los tres axiomas estándar, 12 con menos). Sin `sorry`,
`native_decide` ni axiomas nuevos.

## Qué cambió

| # | commit | qué | cómo se comprobó |
|---|---|---|---|
| 1 | `54a9674` | `scripts/axioms_gate.py` lee listas de axiomas partidas en varias líneas, acepta nombres que terminan en `'`, reconoce el aviso ``declaration uses `sorry` `` (acentos graves) y **falla** si queda un mensaje `depends on axioms` sin analizar. `scripts/ci.sh` ya no filtra `build.log` línea a línea. | 6 entradas: salida real de Lean 4.35 con un axioma de `decide +native` en una lista partida (antes 3 auditadas y sin fallo; ahora 4 auditadas, 3 `BAD`, exit 1); caso sintético de Codex (exit 1); nombre con `'`; aviso de `sorry`; lista truncada; caso bueno (exit 0). |
| 2 | `955875f` | Los tests negativos y de comandos (12 módulos: `NegativeTests`, `NegativeTestsC10`, `Cert.Test*`, `Lib.GroupTabTests`, `Lib.TestBCCmd`, `Lib.TestDataDep`) ya no se importan desde `SNFCert.lean` sino desde el nuevo `SNFCertTests.lean`, que es un segundo objetivo por defecto: `lake build` construye lo mismo que antes. `scripts/check_layers.py` falla si la raíz importa un módulo de test. | Tras el build, un `run_cmd` que recorre el entorno de `import SNFCert`: **ninguna** declaración `RmSorry` visible; el único módulo «Test» alcanzable es `SNFCert.BC.Tests` (tests positivos, lo importa `BC2S3`). `SNFCertTests.olean` existe (los tests se compilaron). |
| 3 | `955875f` | Gate textual ampliado: `admit`, `sorryAx`, `decide +native`, `skipKernelTC` (además de `sorry`, `native_decide`, `axiom`, `unsafe`). Único archivo permitido: `SNFCert/Cert/TestTarget.lean` (fixture que `#snf_cert` debe rechazar). Los nombres entre acentos graves (documentación) no cuentan. | Archivo sonda con las cuatro formas: el gate lo rechaza (4 líneas, exit 1); sin la sonda, exit 0. |
| 4 | `9a265d6` | **Enunciados nuevos (REVIEW, pendientes de aprobación del estudiante)** en `SNFCert/AbstractExamples.lean`: `BC2_S4_abstract`, `BCprime2_S4_abstract`, `BC2_C2S3_abstract`, `BCprime2_C2S3_abstract`, `BC2_A5_abstract`, `BCprime2_A5_abstract`. Cada prueba es una línea: `abstract_of_model` / `abstract_prime_of_model` aplicado a `BC2_S4`, `BC2_C2S3`, `BC2_A5`. Biblioteca propia `SNFCertAbstractExamples` (está encima de Scale y Examples). | compila; `#print axioms`: los tres estándar. |
| 5 | `7c512ff` | **Enunciados nuevos (REVIEW)** en `Roadmap/Thm52Conj.lean`: `theorem52_mk` (`theorem52 [x] = [Ψ x]`) y `theorem52_symm_mk` (`theorem52.symm [y] = [Φ y]`), ambos por `rfl`. | compila; auditados en `ci/AxiomsExtra.lean` (`c14b140`). |
| 6 | `74ab272` | `README.md`: las tres frases que decían que `BCModel` no estaba ligado a la definición abstracta; D₅/D₇ (ligados a `BCModel` por `Thm52CrossMore`) separados de S₅/S₆ (solo matriz de Julia). Dos líneas de `docs/guide/` sobre qué importa la raíz. | lectura. |
| 7 | `a37ce3d`, `ff3ec0e` | Docstring de `theta` citaba `theta_ne_zero` (no existe); el de `Phi` decía que `mu_map` da la igualdad de las dos funciones de Möbius (esa instancia no está probada). `.DS_Store` ignorado y fuera del índice. | lectura; `grep`. |

Ningún enunciado congelado (regla 2 de `CLAUDE.md`) cambió. No se tocó `SNFCert/Data/`.

## Lo que el estudiante tiene que revisar
1. Los ocho enunciados nuevos (ítems 4 y 5): que los tipos `Equiv.Perm (Fin 4)`, `Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)`,
   `alternatingGroup (Fin 5)` y los grupos de la derecha son los que quiere afirmar. Dependen de las definiciones
   `FreeSym`, `relBC`, `Psi`, `Phi`, que siguen siendo `REVIEW:`.
2. El texto nuevo del `README.md` (es una afirmación pública sobre qué está probado).
3. Los dos docstrings corregidos están dentro de bloques `REVIEW:` (`theta`, `Phi`): solo cambió la referencia, no la
   definición.

## Límites y cosas no hechas
* El gate de axiomas sigue siendo una lista de `#print axioms` (246 declaraciones), no un recorrido de todas las
  declaraciones. El escáner de Codex (`Lean.collectAxioms` sobre todo el entorno) es más fuerte y no está en esta rama.
* El gate textual es un `grep`: no ve una táctica escrita de otra forma ni lo que haga una macro. La garantía real
  es `#print axioms`, no el `grep`.
* `SNFCert/Cert/TestTarget.lean` queda exento del gate ampliado; si alguien lo importa desde la biblioteca,
  `check_layers.py` solo lo detecta si el import está en `SNFCert.lean` directamente (no transitivamente).
* `ci/github-actions-ci.yml` no se ejecutó (solo el CI local).
* Lo que aquí quedaba como «no hecho» está en la sección «Tanda 2» de abajo (salvo el rendimiento del build).

## Tanda 2 (11 nov 2026, misma rama)

Commits `197c658..` de `claude/review-fixes-2026-11`. Ningún enunciado congelado cambió; ninguna definición ni teorema
nuevo en Lean en esta tanda (solo código de comandos, scripts y documentación).

### Qué cambió
| ID | cambio | cómo se comprobó |
|---|---|---|
| D1 | Packet REVIEW al día (153 líneas `REVIEW:`), y `scripts/review_packet_check.py` es ahora un gate del CI. | El gate falló de verdad en el CI de esta tanda, porque mis ediciones movieron tres líneas; corregido y vuelve a dar «100% coverage». |
| A5 | `TRUST.md`: cuatro frases desfasadas, conteos de axiomas, versión y convención del artículo (M1). | lectura; **texto mío, lo revisa el estudiante** |
| A3 | `#snf_cert`, `#bc_cert`, `#bc_auto` se niegan a ejecutarse con `debug.skipKernelTC` (`refuseKernelOff` en `Cert/Cmd.lean`). El gate de tokens permite solo las dos líneas marcadas de ese guard. | `tests/lean/A3KernelOff.lean` (nuevo gate del CI): dos rechazos y un control aceptado. No se añadió el test con un certificado corrupto: el rechazo ocurre antes de leer el archivo. |
| T2 | Target `0×n` con `n` no literal (`Fin (1 + 1)`): el número de columnas se toma del valor evaluado. | caso nuevo al final de `Cert/TestEdge.lean` |
| A4 | **No se cambió.** Probé `&" as "`: `target M as nombre` pasa a leerse como la aplicación `M as nombre` y el comando deja de analizarse. `as` reservado es lo que termina el término de `target`. Queda un comentario en `Cmd.lean` que lo explica. | error de sintaxis reproducido; revertido |
| T4 | `memtime.py`, `profile_build.py`: `ru_maxrss` en bytes (macOS) o KiB (Linux). | lectura; no volví a medir. Las cifras de memoria ya publicadas en R1/R9 no se recalcularon. |
| T3 | `scripts/modcert/cert_b.py`: el verificador rechaza `p` o `ℓ` no primos. | `python3 -m scripts.modcert.check_all` sigue pasando; el contraejemplo `ℓ = 4` de Codex no lo ejecuté |
| H1 | `test_lake_data_deps.py`: ya tenía `finally`; ahora SIGTERM/SIGHUP también restauran los archivos. | el gate pasa; no probé a interrumpirlo |
| M2, R1 | Notas corregidas: fibra `ℤ[Sub(𝔽_p^{r−m})]` en la inducción parabólica (`docs/paper_notes/07_modulo_GL.md` §4, `open_questions.md`), idempotentes de Möbius (`research_theory_claude.md` §5). | M2: conteo 35 frente a 7 en `𝔽₂³`; R1: cadena `H < G` a mano. **Son matemáticas en prosa, sin Lean: las revisa el estudiante.** |
| 09 | Tercer oráculo: `scripts/bc_direct_indep.py` + `scripts/third_oracle_check.py` (gate del CI, 11 casos, < 1 s). | pasa 11/11; con un valor esperado cambiado a propósito da FAIL |

### CI
`bash scripts/ci.sh`: 13 de 14 gates en verde en la ejecución completa (`lake build` 372 s en frío); el que falló fue
el del packet por los tres números de línea, corregido después y comprobado solo (no repetí el CI completo tras ese
cambio de documentación).

### Julia (`~/Groups`, rama local `claude/exact-arithmetic`, **sin subir**)
GitHub (`origin/main`) y el `main` local son el mismo commit `055d1b5`. Tres commits sobre él:
* `0e170c2` J1: la eliminación de `cokernel_group` comprueba desbordamiento (`Base.Checked`); si una operación no cabe
  en `Int64` se omite (el cociente no cambia) y la SNF final sobre `ZZ` es exacta. Prueba: 2000 matrices aleatorias
  con entradas hasta `2^62`: 0 discrepancias con la SNF exacta (el código original: 415); `validate.jl all` 88/88.
* `a1ddb91` J2: `validate.jl` termina con código 1 si algún caso falla (no probado con un fallo real).
* `a79f5da` C4: errata `B₂(𝔽₅²)` en `REPORT.md`.
No hecho: C2 (`verify_certificates.jl` no relee el archivo guardado), T5 (título `CERT 1`), M2 en
`bc/gl_module_notes.md` y `bc/REPORT.md:201–208` (la corrección está solo en las notas del repositorio Lean).

### Sigue pendiente
`ci/github-actions-ci.yml` (no incluye los gates nuevos), rendimiento del build (E1–E6),
R2/R3 de Codex (no comprobados). *(Corregido el 12 nov: las líneas de `README.md` (D2) y el borrador del write-up se trataron después en esta misma rama; ver `docs_unification_2026_11.md`. El write-up sigue siendo un borrador de IA pendiente del estudiante.)*
