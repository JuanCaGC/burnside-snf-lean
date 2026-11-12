# Revisión exhaustiva del proyecto — síntesis (10–11 nov 2026)

Árbol revisado: Lean `master` = `96bc293`; Julia `~/Groups` = `055d1b5` (solo lectura, no se tocó).
Revisor principal: Claude (`claude-fable-5-2`), con subagentes del mismo modelo. Plan previo: [00_plan.md](00_plan.md).
**No se cambió ningún archivo de código**; todo lo de abajo son hallazgos y propuestas.

## Respuesta corta

1. **Corrección de Lean: no encontré ningún teorema falso, vacío o distinto de lo anunciado.** El CI completo pasa
   (11 de 11 gates) y los 236 teoremas auditados dependen solo de los tres axiomas estándar. **Matiz importante:**
   el gate de axiomas tiene un hueco reproducido (A1: omite en silencio los mensajes de varias líneas), así que
   «236 auditados» no significa «todos»; la única declaración real omitida que se identificó
   (`Pontryagin.commonKernel_trivial_iff_closure_eq_top`) la comprobó a mano el subagente y solo usa los estándar.
2. **Corrección matemática de la definición: coincide con el §4 del artículo (v1)**, tanto el modelo ejecutable
   como la formalización abstracta, con las convenciones ya conocidas (`H ≠ 1`, `n ≥ 1`).
3. **Resultados: 23 de 23 valores recalculados por un programa independiente coinciden** con el §6 del artículo,
   con la tabla del oráculo y con los teoremas de Lean (incluye `S₅`, `A₆`, `He₃`, `PSL₂(𝔽₇)`, `ASL₂(𝔽₃)`).
4. **Julia: sin errores matemáticos encontrados; un defecto real de implementación** (aritmética `Int64` sin
   comprobar desbordamiento, reproducido con un contraejemplo artificial; no afecta a ningún valor conocido).
5. Hay una lista de mejoras concretas, casi todas baratas, ordenadas abajo por prioridad.

Esto es la opinión de un modelo, no una revisión humana. Lo que se ejecutó dice «reproducido»; lo demás, «leído».

## Informes

| archivo | contenido | autor | estado |
|---|---|---|---|
| [01_baseline.md](01_baseline.md) | CI completo y axiomas | principal | completo |
| [02_lean_core.md](02_lean_core.md) | `Core`, `Torsion`, `Checker`, `Sparse/*` | principal | completo |
| [03_definition_vs_paper.md](03_definition_vs_paper.md) | definición de `BC_n(G)` frente al artículo, línea a línea | principal | completo |
| [04_commands_trust.md](04_commands_trust.md) | comandos `#snf_cert`, `#bc_cert`, `#bc_auto`, superficie de confianza | subagente A | completo; 1 hallazgo alto (A1), 4 medios |
| [05_bridge_proofs.md](05_bridge_proofs.md) | pruebas del puente (`Roadmap/*`): vacuidad, calidad, simplificación | subagente B | completo |
| [06_julia.md](06_julia.md) | `BurnsideC.jl`, validaciones, informe de Julia | subagente C | completo (familia `gl_*` solo en parte) |
| 07 (documentación frente a código) | — | subagente D | **no hecho** (ver «Cobertura») |
| [08_performance.md](08_performance.md) | rendimiento y optimización | subagente E | completo (sin mediciones nuevas); 6 hallazgos medios, ninguno de corrección |
| [09_recompute.md](09_recompute.md) | recomputación independiente; script en [`scripts/bc_direct_indep.py`](../../../scripts/bc_direct_indep.py) | principal | completo |

## Hallazgos verificados por el revisor principal

| ID | gravedad | qué | dónde | estado |
|---|---|---|---|---|
| J1 | **alta** (implementación; ningún resultado afectado conocido) | La eliminación previa a la SNF en Julia usa `Int64` sin comprobar desbordamiento. Con `A = [[1, 2³²], [2³², 0]]` (conúcleo `ℤ/2⁶⁴`), `cokernel_group` devuelve `ℤ`. En los cálculos reales el coeficiente máximo medido (informe R2) fue 11 886, así que los valores publicados no están en riesgo práctico, pero los valores nuevos (`S₉`, familia `GL`) descansan en esta rutina sin certificado. Arreglo: `Row = Dict{Int,BigInt}` o `Base.Checked.checked_mul/checked_sub` (parche 0005 de R2, sin aplicar). | `bc/BurnsideC.jl:162, 228–230` | **reproducido** (copia en el scratch; también lo encontró la auditoría de Codex) |
| A1 | **alta** (hueco en el CI; ningún teorema actual afectado conocido) | `scripts/axioms_gate.py:13` solo reconoce mensajes `depends on axioms: [...]` de **una línea**. Cuando Lean parte la lista en varias líneas (nombre largo), la declaración se **omite en silencio**: ni se cuenta ni se marca. Con salida real de Lean 4.35, un teorema con los tres axiomas estándar **más** un axioma de `decide +native` pasa sin aviso (los otros dos casos malos del mismo archivo sí se detectan). Además el gate textual prohíbe `native_decide` pero no `decide +native` (A2), y `ci.sh:36` solo copia las líneas del log que contienen «axioms». Contradice la frase de `TRUST.md` §5 «the axioms gate fails if any audited theorem depends on something other than…». Arreglo (≈ 10 líneas): unir líneas de continuación antes de aplicar la expresión regular y **fallar** si queda alguna línea «depends on axioms» sin analizar; añadir `decide +native`, `sorryAx`, `admit`, `debug.skipKernelTC` a los tokens prohibidos. | `scripts/axioms_gate.py`, `scripts/ci.sh:36` | **reproducido** por mí (ejecuté el gate sobre la salida real de Lean del subagente: `S3_group_like` no aparece ni como auditado ni como malo) |
| A3 | media | Con `set_option debug.skipKernelTC true` **y** `snfCert.precheck false`, `#snf_cert` aceptó un certificado corrupto (`s3_badU.txt`) y `#print axioms` mostró solo los tres estándar. Hacen falta dos opciones no predeterminadas y es un comportamiento general de Lean (con esa opción el núcleo no comprueba nada), pero los comandos no lo vigilan y `TRUST.md` no lo menciona. Arreglo: que los comandos rechacen ejecutarse si `debug.skipKernelTC` está activa, y prohibir la opción en el gate textual. | `SNFCert/Cert/Cmd.lean` | reproducido por el subagente A (salida en su scratch, que leí); no repetido por mí |
| A4 | media | Los comandos declaran `" as "` como palabra clave: en cualquier archivo que importe `SNFCert.Cert.Cmd`, `example (as : List Nat) : as = as := rfl` deja de compilar. Molesto para un proyecto consumidor (`as` es un nombre habitual de listas en Mathlib). Arreglo: `&" as "` (token no reservado). | sintaxis de los tres comandos | reproducido por el subagente A (vi el error en su salida) |
| A5 | media (documentación) | Frases de `TRUST.md` desfasadas: «Lake does not know that the certificate files are inputs» (el lakefile ya los declara), «77 `#print axioms` lines» (hoy 236), la lista de gates (hoy 11), referencias de línea de §3d. | `TRUST.md` | leído por el subagente; no comprobado por mí |
| T1 | media | `SNFCert/Cert/TestTarget.lean:235` define `RmSorry` con `sorryAx` (un fixture para la prueba negativa «un target no puede traer axiomas») y ese archivo lo importa la raíz `SNFCert.lean:69`. Ningún teorema depende de él, pero contradice la letra de la regla 1 de `CLAUDE.md` y el gate textual no lo ve (se escribe `sorryAx`, no la palabra clave). Arreglo: sacar los archivos de prueba (`Test*.lean`) de la raíz a una biblioteca `SNFCertTests`, o declarar la excepción en `TRUST.md`. | ídem | leído (confirmado en el código) |
| B1 | media | Todas las anclas de cordura del lado abstracto (S₃, `n = 2`) están en el régimen degenerado (`Θ₂ = 0`, `Ψ = id`). **Verificado que el arreglo es trivial**: `abstract_of_model s4E 2 BC2_S4 : Nonempty (FreeSym (Perm (Fin 4)) 2 ⧸ relBC true ≃+ (Fin 3 → ZMod 2))` compila en 4 s con los tres axiomas estándar (y lo mismo con `relBC false`). Añadir `BC2_S4_abstract`, `BC2_C2S3_abstract`, `BC2_A5_abstract` son 3 líneas cada uno y son los enunciados más fuertes del proyecto: «`BC₂(S₄)`, definido de forma abstracta, es `(ℤ/2)³`». | `Roadmap/BridgeGeneral.lean` | **reproducido** (experimento E2) |
| B4 | baja | No hay lema que diga que `theorem52` es el mapa inducido por `Ψ` con inversa inducida por `Φ`. **Verificado**: ambas igualdades se prueban con `rfl`. Añadir `theorem52_mk` y `theorem52_symm_mk` (6 líneas). | `Roadmap/Thm52Conj.lean:227` | **reproducido** (experimento E1) |
| B2 | media (alcance) | `BCprime_decomp` da (5.2) en forma débil (cada sumando es el cociente por `comap` de todas las relaciones, no «las relaciones de la clase») y el Lema 5.1 no está formalizado. Por eso `S₅` y `S₆` son teoremas sobre matrices de Julia. Ya documentado; lo nuevo es que para `S₅` hay ahora respaldo numérico independiente (09). | `Roadmap/Thm52Decomp.lean:194–203` | leído |
| L1 | informativa | `SparseCertificate.check` no exige la cadena de divisibilidad: la lista de torsión impresa es «la diagonal del certificado», correcta salvo isomorfismo pero no necesariamente canónica. **Corrección (11 nov):** ya está cubierto por el modo `strict` de `#snf_cert` y por `TRUST.md:81–82`; no hay nada que arreglar. | `Sparse/Soundness.lean` | leído |
| D-c | media (documentación) | Dos explicaciones que faltan para el lector: `Θ₂` con `r` entradas (fórmula (4.2)) frente a `r − 1` (prueba de la p. 13), equivalentes por (4.1); y por qué `Θ₂` nunca tiene `H̄ = 1`. | write-up | leído |
| C2 | media | `verify_certificates.jl` regenera `snf_certificates.txt` y nunca lee el archivo guardado; no escribe `Uinv`/`Vinv` y solo cubre S₃, S₄. (La verificación real la hace Lean, así que no afecta a los teoremas.) | `~/Groups/bc/verify_certificates.jl:71` | reproducido por el subagente; no repetido por mí |
| C4 | media (errata) | `REPORT.md:305` da `BC₂(𝔽₅²) = (ℤ/5)² × ℤ⁴⁶`; la línea 217 da `ℤ⁷⁰`. El valor correcto de `BC₂` es `ℤ⁷⁰`; `ℤ⁴⁶` es la pieza superior. | `~/Groups/bc/REPORT.md` | reproducido por el subagente; no repetido por mí |
| C3 | media | `BC₂(S₉)` y los resultados `GL` tienen un solo camino de cálculo y ningún certificado. La nota los marca como no verificados; conviene mantener esa etiqueta hasta pasarlos por `#snf_cert`. | `REPORT.md`, `bc_note.tex` | leído |
| D-a, B7 | baja | Docstrings que citan lemas inexistentes: `theta_ne_zero` (`Thm52Rel.lean:34`), `mu_map` para una igualdad no probada (`Thm52Sym.lean:204`). | — | D-a reproducido (`grep`) |
| H1–H3 | baja | Higiene: `scripts/test_lake_data_deps.py` modifica un archivo versionado y lo deja sucio si se interrumpe; proceso huérfano pid 70084; `.DS_Store` sin ignorar. | [01](01_baseline.md) | reproducido |

Hallazgos de gravedad baja no listados aquí: B3, B5–B11 en [05](05_bridge_proofs.md); C5–C10 en [06](06_julia.md).
**Ningún hallazgo crítico** (teorema falso o distinto de lo anunciado) en ninguna dimensión revisada.

## Tabla de resultados

Ver [09_recompute.md](09_recompute.md). Resumen: definición directa en Python independiente = artículo §6 = Julia =
Lean, en los 23 casos comparables. `validate.jl quick` 48/48 y `crosscheck` 36/36 (subagente C, sobre una copia).

## Mejoras y optimizaciones, por prioridad

### Antes del congelamiento (2 dic) — baratas y de alto valor
1. **Corolarios abstractos `BC2_S4_abstract`, `BC2_C2S3_abstract`, `BC2_A5_abstract`** (B1; 9 líneas; verificado
   que funciona). Son el titular natural del proyecto.
2. **`theorem52_mk` / `theorem52_symm_mk`** (B4; 6 líneas, `rfl`).
3. **Arreglar el gate de axiomas** (A1, A2; ≈ 10 líneas de Python) y volver a ejecutar el CI: es lo que respalda
   la frase «solo los tres axiomas estándar» de toda la documentación. De paso `&" as "` (A4) y el rechazo de
   `debug.skipKernelTC` (A3).
3b. **Arreglar el desbordamiento en Julia** (J1): aritmética comprobada o `BigInt` en `cokernel_group`. Es en
   `~/Groups`, lo hace el estudiante.
4. **Sacar los archivos de prueba de la raíz** o declarar la excepción de `RmSorry` (T1).
5. **Dos frases en el write-up** (D-c).
6. Borrar las dos referencias rotas de docstrings (D-a, B7); `.DS_Store` en `.gitignore`; `finally` en el test (H1).
7. Añadir el script de [`scripts/bc_direct_indep.py`](../../../scripts/bc_direct_indep.py) como tercer oráculo en el CI (< 2 s para los
   grupos pequeños).

### Si sobra tiempo antes de la entrega
8. Mover `BridgeS3`, `SymBridgeS3` y las secciones de cordura a ejemplos (B6): elimina la única violación de capas
   y hace que `BridgeGeneral` no dependa de 33 `decide +kernel`.
9. `Roadmap/IsChr.lean` con la API de caracteres en un solo sitio (B3): ≈ −40 líneas, bajo riesgo.
10. Corolario abstracto de `lemmaB` («`Θ₂` es un símbolo», B5; ≈ 15 líneas).

### Después del curso
11. Lema 5.1 y forma fuerte de (5.2) (B2): convierte `S₅`, `S₆` en teoremas sobre `BC₂`.
12. Imports mínimos en lugar de `import Mathlib` (B11); partir las cinco pruebas de más de 75 líneas.
13. Certificados para los valores nuevos de Julia (`S₉`, `GL`) (C3).
14. Convención para `H = 1` y `n = 0` según la versión de 2024.

### No vale la pena
* Unificar los verificadores denso y disperso o reenunciar el núcleo con `≃ₗ[ℤ]` (L3, L4): toca enunciados
  congelados sin ganar corrección.

### Rendimiento de Lean (detalle en [08_performance.md](08_performance.md))
El subagente E **no ejecutó Lean**: los tiempos y la memoria vienen de los informes anteriores (R1, R9) y del log
del CI; solo los tamaños y el grafo de imports son suyos. Ningún hallazgo afecta la corrección. Antes del 2 dic,
de menor a mayor riesgo:

* **O1 (E3): quitar `import Mathlib` de los datos generados** (una línea en cada exportador y regenerar). Estimado:
  120–150 CPU-s de build en frío. Comprobé que `Data/Snf.lean` y `Data/Sparse/S6.lean` empiezan con
  `import Mathlib`; **no** comprobé que compilen sin él.
* **O2 (E2): S₄ y C₂×S₃ se calculan dos veces en el build por defecto.** `StageF.S4.Glue` y `StageF.C2xS3.Glue`
  solo los importan `SNFCert.lean:59–60` y `Axioms.lean:8–9` (comprobado por mí con `grep`); ≈ 385 CPU-s según R9.
  Sacarlos elimina del build por defecto la comprobación cruzada de la ruta rápida: conviene dejarla como gate
  aparte del CI.
* **O3 (E1): `coverPtr` con árbol en vez de `List.getD`**, solo si un experimento confirma que `getD` domina los
  94 CPU-s de A₅. Es condición necesaria para S₅ por definición directa.

Para después del curso: `SubStep` sin ordenación (E4, pico de ≈ 7,7 GB), mezcla equilibrada en `vecMulS` (E5,
explica el crecimiento ≈ p⁵ en `D_p`), testigos empaquetados (E6: los `.olean` de datos pesan 80–110× la fuente).

## Cobertura: qué NO se revisó o quedó a medias

La revisión se interrumpió tres veces por los límites de uso del plan (los subagentes se detuvieron a mitad), lo que
redujo la profundidad respecto al plan:

* **07 — coherencia de la documentación con el código** (README, TRUST, NOTES, `paper/writeup.tex`, borradores de
  Overleaf): **no se hizo**. Lo único comprobado de pasada: la tabla del borrador de Overleaf coincide con los
  teoremas existentes y con 09.
* **04 y 08**: los subagentes A y E se reanudaron al final con presupuesto reducido y terminaron sus informes.
  De 04 reproduje yo A1; A3 y A4 los reprodujo el subagente (leí su salida) y A5–A10 son solo lectura suya. Las
  subsecciones A3/A4 y la sección 6 de 04 conservan alguna frase escrita antes de los experimentos: manda el
  resumen del principio. De 08 solo comprobé los imports de E2 y E3; **ningún tiempo se midió en esta revisión**.
* **Julia, familia `gl_*`** (descomposición en caracteres, no escisión para `p = 5, 7`, Steinberg): leída solo en
  parte; no se respalda ni se refuta.
* `validate.jl full` (S₇, S₈), `S₉` y `S₆` por definición directa: no ejecutados.
* `BC/Char.lean`, `BC/Declarative.lean`, `Roadmap/Mobius.lean`, `BC/Fast`, `BC/StageF/*`: no leídos línea a línea
  por el revisor principal (los cubre el núcleo de Lean en cuanto a corrección, no en cuanto a calidad).
* La versión de 2024 del artículo no se comparó; solo arXiv v1.
* No se hizo compilación en frío ni desde un clon limpio.

## Comparación con la auditoría de Codex
Hecha el 11 nov: [10_comparacion_codex.md](10_comparacion_codex.md). Sustituye a la nota de abajo, que se escribió
antes de leer esa auditoría completa.

## Nota: hay otra auditoría en paralelo
Durante esta revisión apareció en el repositorio `docs/reports/codex_audit_2026_11_10/` (auditoría independiente de
Codex, rama `codex/audit-2026-11-10`). No la usé para escribir estos informes, salvo para dos comprobaciones
cruzadas: su J1 (desbordamiento) coincide con el C1 de nuestro subagente y lo **reproduje**; su T1 (`RmSorry`) lo
**confirmé** leyendo el código. Sus hallazgos M2 (fórmula `GL` sin la acción sobre los supergrupos `Y`) y R1
(idempotentes de Möbius en las notas de investigación) tocan partes que esta revisión no cubrió: **sin verificar
por mí**. Las dos auditorías coinciden en lo principal: ningún fallo en los teoremas finales; defectos en Julia
(`Int64`), en la superficie de pruebas y en la documentación.

## Estado del repositorio
Estos archivos están **sin commit** (directorio sin seguimiento `docs/reports/review_2026_11/`). El checkout
cambió de rama durante la revisión (otra sesión trabaja en `codex/review-statements-2026-11-11`), así que no hice
commit para no mezclar trabajos; decide el estudiante en qué rama van.
