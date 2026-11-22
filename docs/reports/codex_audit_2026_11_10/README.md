# Auditoría independiente de Lean y Julia — 10 noviembre 2026

**Resultado:** las verificaciones oficiales y los certificados revisados sostienen los cálculos concretos, pero hay errores reproducibles de implementación, documentación matemática y cobertura de confianza. No encontré un fallo en las pruebas finales SNF/puentes examinadas. No debe interpretarse ese resultado como validación de todas las afirmaciones históricas.

Bases: Lean `96bc293`, Julia `055d1b5`. Rama de entrega: `codex/audit-2026-11-10`. Se planificó antes de ejecutar, se usaron auxiliares y el agente principal verificó los hallazgos y completó los informes. Se conservaron el trabajo local no subido y las fuentes de producción; solo se añaden esta carpeta y una nota en NOTES.md.

## Hallazgos prioritarios

1. **J1 — Overflow silencioso en Julia.** Una matriz 2×2 cuyo cociente es ℤ/(2⁶⁴) se reporta como ℤ. La eliminación usa Int antes de llegar a OSCAR/ZZ. [Explicación y prueba](06_JULIA.md).
2. **M2 — Fórmula GL incompleta.** Las notas omiten la acción sobre los supergrupos Y. En F₂³, n=1, la pieza tiene rango 35, frente al 7 de la fórmula simplificada. [Contraejemplo y fórmula corregida](03_MATHEMATICS.md).
3. **R1 — Idempotentes de Möbius incorrectos.** El orden de la suma está invertido para el producto por intersección. Una cadena de dos elementos ya contradice idempotencia. [Corrección](05_RESEARCH.md).
4. **T1 — Excepción axiomática invisible al CI oficial.** El agregado importa un fixture `RmSorry` dependiente de `sorryAx`. El escaneo completo lo detecta; los teoremas finales auditados no tienen esa dependencia. Además, el parser oficial omite listas de axiomas multilínea. [Evidencia y alcance](04_TOOLING.md).
5. **M1 — Convenciones del artículo distintas.** El objeto Lean corresponde al sector no trivial de las versiones posteriores; n=0 también requiere una convención explícita. [Contraste con fuentes primarias](03_MATHEMATICS.md).

Otros hallazgos: validador Julia con exit 0 tras fallos; checker modular sin validar primalidad; target 0×n rechazado si n no es numeral literal; oracle que rompe el título al releer `CERT 1`; RSS macOS multiplicado por 1024; packet REVIEW desactualizado; hipótesis/unidad mal precisadas en notas de investigación. Cada uno tiene ubicación, impacto, evidencia y propuesta en los informes.

## Qué sí se verificó

- Los **11 gates del CI oficial pasan**; build con caché, no desde cero.
- **20 certificados enteros** verificados con código Python independiente, y 20 mutaciones rechazadas.
- Julia: **88/88**, comparaciones TOM S₄,…,S₈, GL p=5,7 y Steinberg r=3,4; 500 matrices pequeñas contrastadas con SNF exacta.
- **58 presentaciones cíclicas** recompuestas; todas coinciden con las fórmulas en los rangos probados.
- Apartamentos F₂ de rangos 2,3,4: dimensiones 2,8,64 y todas las relaciones comprobadas independientemente.
- **9128 declaraciones Lean importadas** auditadas por dependencias: una excepción, el fixture indicado; 9127 sin axiomas fuera de la lista permitida.
- Cinco demos con resultado esperado. Write-up compilado: **18 páginas, 23 TODO**, aún fuera del objetivo local de 3–10 páginas.

El puente abstracto→modelo **ya existe en general**, pese a avisos antiguos que aún dicen lo contrario. Las fórmulas generales de investigación y la identificación semántica de todos los datos GL tienen límites específicos; no se elevan tests finitos a teoremas generales.

## Informes y evidencia

- [00 — Plan previo](00_PLAN.md)
- [01 — Línea base y CI](01_BASELINE.md)
- [02 — Núcleo Lean y módulos](02_LEAN_CORE.md)
- [03 — Definiciones, artículo y puente matemático](03_MATHEMATICS.md)
- [04 — Confianza, parsers e infraestructura](04_TOOLING.md)
- [05 — Investigación: Steinberg, fórmulas cíclicas y anillo](05_RESEARCH.md)
- [06 — Julia y cálculos GL](06_JULIA.md)
- [07 — Documentación y entrega](07_DOCUMENTATION.md)
- [08 — Mejoras y optimización](08_OPTIMIZATION.md)
- [09 — Recomputación de certificados](09_RECOMPUTATION.md)
- [10 — Cobertura, comandos y límites](10_COVERAGE_REPRODUCTION.md)
- [Checkpoint para continuar](CHECKPOINT.md)

Prioridad recomendada: corregir aritmética/validación y alcance de confianza; después reparar afirmaciones matemáticas/documentación; finalmente optimizar. No se aplicaron esos cambios como parte de la revisión.
