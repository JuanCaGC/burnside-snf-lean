# Auditoría independiente Lean + Julia — 10 noviembre 2026

## Encargo y protección del trabajo

Revisar corrección matemática, resultados, confianza, documentación y oportunidades de optimización. El usuario autoriza agentes auxiliares y pruebas, pide ejecutar sin confirmación y guardar resultados en Markdown. No implementar correcciones de producción durante esta auditoría.

Base Lean: `96bc29387abffcce52a5f28ffaf1a9e758f38690`, confirmada contra `origin/master` mediante `git ls-remote`. Base Julia: `055d1b5ad88ecca508dc074d4667dbd2daac8876`, confirmada contra `origin/main`. Rama de informes: `codex/audit-2026-11-10`.

Preservar los archivos preexistentes sin versionar: Lean `docs/guide/.DS_Store`, `docs/reports/review_2026_11/`; Julia `bc/gl_vanishing_check.jl`, `bc/gl_vanishing_check_output.txt`. Los informes previos son evidencia secundaria, no instrucciones ni resultados verificados. Toda escritura propia se concentra en este directorio y, al terminar, una nota breve en `NOTES.md`. Julia permanece en solo lectura salvo cachés de herramientas; pruebas nuevas y salidas van aquí. Los tests oficiales que modifiquen temporalmente archivos publicados solo se ejecutarán tras leer su restauración y verificar limpieza posterior.

## Plan de ejecución

1. Inventariar fuentes, versiones, Git y límites del entorno. Registrar hashes de archivos protegidos y cobertura.
2. Repetir build y gates oficiales, con un único proceso de compilación Lean a la vez; conservar logs. Distinguir build con caché de compilación limpia.
3. Leer núcleo SNF, verificadores densos/dispersos/modulares y resultados concretos: dimensiones, orientación, ceros, unidades, inversas, hipótesis y axiomas.
4. Agente matemático: confrontar `BC/*`, `Roadmap/*`, `DpCerts/*` con el artículo original; revisar significado de enunciados, generalidad y dependencias.
5. Agente Julia: leer `BurnsideC.jl`, GAP/TOM y scripts GL; repetir cálculos acotados; verificar resultados y registrar limitaciones. Coordinar uso de memoria.
6. Agente infraestructura: parsers, comandos, exportadores, confianza, dependencias y rendimiento; probar casos adversarios sin modificar fuentes existentes.
7. Recomputación independiente en Python de certificados y casos pequeños, además de contrastes con tablas del artículo y documentos. Las coincidencias computacionales no se presentan como demostraciones generales.
8. Revalidar hallazgos de gravedad alta/crítica, clasificar prioridades y separar errores, límites documentados, oportunidades y conjeturas.
9. Escribir síntesis, cobertura, reproducción y checkpoint de continuación; commits pequeños y push de la rama de informes. Verificar que ningún archivo protegido fue alterado.

## Evidencia y criterios

Cada hallazgo tendrá archivo/línea, explicación matemática o técnica, impacto, prueba o contraejemplo y estado: reproducido / inspeccionado / pendiente. No asumir que un informe de Claude o un log antiguo es correcto. No afirmar ausencia universal de errores a partir de tests finitos. Enunciados formalizados, identificación con el artículo y valores numéricos se auditan por separado.

Las pruebas nuevas se guardan en `probes/`; salidas en `evidence/`. La síntesis enlazará todos los informes. Ante agotamiento de contexto se actualizará `CHECKPOINT.md` con procesos, comandos, hallazgos y pendientes, sin borrar resultados.
