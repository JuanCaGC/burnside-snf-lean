# Cobertura, reproducción y límites

## Qué significa «revisado» en esta auditoría

Se inventariaron ambos repositorios y se ejecutó el CI completo, pero no se afirma haber probado la ausencia de errores en cada archivo histórico. Se usaron cuatro niveles de evidencia:

- **Lectura matemática detallada:** núcleo SNF; soundness disperso; presentaciones y retículos; puentes generales y alcance de símbolos/relaciones; acciones, reducción, Norton y cadenas; pruebas de investigación descritas en 05.
- **Pruebas ejecutadas:** bibliotecas alcanzadas por CI, parsers/comandos, invalidación de datos, consumidores, cinco demos, Julia validate/TOM/GL acotados, contraejemplos nuevos.
- **Recomputación independiente:** veinte certificados, presentaciones cíclicas, apartamentos y contraejemplo GL. La independencia exacta se especifica por prueba.
- **Inspección documental/estática:** inventario de `.md`, estado y contradicciones, packet REVIEW, nombres TeX, scripts de tooling y material histórico. Leer o buscar un archivo no certifica todas sus afirmaciones.

Los módulos experimentales no importados por `SNFCert.lean`, spikes y algunas fuentes históricas no recibieron un nuevo build individual. El escaneo de 9128 declaraciones cubre el cierre **importado** del proyecto, no todo archivo Lean del disco. El build fue con caché caliente; no se borraron dependencias para un rebuild desde cero. Los cálculos grandes y el alcance de investigación no cerrado están detallados en 05 y 06.

## Entorno y bases

Lean: `/Users/juancagc/Final CAFM Lean`, base `96bc29387abffcce52a5f28ffaf1a9e758f38690`, Lean/Mathlib v4.35.0. Julia: `/Users/juancagc/Groups`, base `055d1b5ad88ecca508dc074d4667dbd2daac8876`, Julia 1.12.4, OSCAR 1.8.2, GAP 4.16.1. Las bases coincidían con GitHub al inicio. Los hallazgos se refieren a ellas, no a cambios futuros de master/main.

Los probes Julia emplean el entorno existente `Groups/bc/Project.toml`. No se instalaron versiones nuevas ni se modificaron manifests. Algunos probes contienen rutas absolutas de este entorno; adaptarlas para ejecutar en otra máquina.

## Comandos principales

Ejecutar desde la raíz Lean, salvo donde se indica. No ejecutar dos builds Lean simultáneamente. Estos comandos reproducen la auditoría; **no hace falta repetirlos todos después de una edición de documentación**.

```bash
cd '/Users/juancagc/Final CAFM Lean'
export PATH="$HOME/.elan/bin:$PATH"
bash scripts/ci.sh
python3 docs/reports/codex_audit_2026_11_10/probes/independent_certificates.py
python3 docs/reports/codex_audit_2026_11_10/probes/independent_steinberg.py
python3 docs/reports/codex_audit_2026_11_10/probes/julia_parabolic_probe.py
python3 -m unittest scripts.modcert.tests.test_r8
DEMO_VERBOSE=1 bash demo/run_all.sh
python3 scripts/review_packet_check.py
python3 scripts/check_tex_syntax.py paper/writeup.tex
python3 -I scripts/check_tex_names.py
```

`review_packet_check.py` debe fallar en la base auditada. El gate oficial de CI pasa aunque la auditoría ampliada T1 falle. La prueba Python independiente escribe su propio JSON de resultados dentro de esta carpeta.

```bash
lake env lean docs/reports/codex_audit_2026_11_10/probes/core_edges.lean
lake env lean docs/reports/codex_audit_2026_11_10/probes/math_bridge_probe.lean
lake env lean docs/reports/codex_audit_2026_11_10/probes/all_project_axioms.lean
lake env lean docs/reports/codex_audit_2026_11_10/probes/tooling_empty_target.lean
lake env lean docs/reports/codex_audit_2026_11_10/probes/tooling_refeed.lean
```

Los tres últimos tienen **salida no cero esperada**: axioma del fixture detectado; target válido rechazado por el bug; certificado con título inválido rechazado. No importar estos probes a producción. `lean_probes.json` conserva el primer intento fallido del escáner por falta de anotación de tipo, con una nota explícita; el resultado del escáner corregido está en `all_project_axioms.log`, sin tiempo final medido.

```bash
julia --project=/Users/juancagc/Groups/bc /Users/juancagc/Groups/bc/validate.jl all
julia --project=/Users/juancagc/Groups/bc /Users/juancagc/Groups/bc/validate_tomlib.jl small
julia --project=/Users/juancagc/Groups/bc /Users/juancagc/Groups/bc/gl_verify.jl 5
julia --project=/Users/juancagc/Groups/bc /Users/juancagc/Groups/bc/gl_verify.jl 7
julia --project=/Users/juancagc/Groups/bc /Users/juancagc/Groups/bc/gl_steinberg_check.jl
julia --project=/Users/juancagc/Groups/bc docs/reports/codex_audit_2026_11_10/probes/julia_boundary_probe.jl
julia --project=/Users/juancagc/Groups/bc docs/reports/codex_audit_2026_11_10/probes/julia_validate_exit_probe.jl
julia --project=/Users/juancagc/Groups/bc docs/reports/codex_audit_2026_11_10/probes/independent_cyclic.jl
```

El probe de overflow comprueba que el bug está presente: si se arregla, su aserción que espera rango libre 1 dejará de pasar. El probe del validador imprime un fallo deliberado y sale con 0; ese comportamiento es justamente J2. `validate.jl all` se comprobó leyendo el resumen de 88/88, no confiando únicamente en el exit status.

Para el dominio modular:

```bash
python3 - <<'PY'
from pathlib import Path
from scripts.modcert import cert_b
p = Path('docs/reports/codex_audit_2026_11_10/probes/tooling_composite_l.cert')
print(cert_b.check(p.read_text()))
PY
```

La aceptación de ℓ=4 reproduce T3. El contraejemplo al parser de axiomas se conserva íntegro, incluido el input, en `evidence/axioms_gate_multiline.log`.

Para timings, ejecutar individualmente `lake env lean` sobre `perf_import.lean`, `perf_sparse.lean`, `perf_dense.lean` y medir tiempo de pared del proceso. Los valores de esta sesión están en `perf_runs.json`; no se pretende que coincidan milimétricamente en otra máquina.

## Archivos conservados y no entregados

Se conservan scripts, logs de texto, JSON y el certificado inválido mínimo necesario para reproducir T5. No se versionan PDFs descargados, PDF compilado, renderizados ni cachés. Las fuentes primarias quedan identificadas por URL/hash en `sources.json`; Miller–Patzt–Putman se consultó por web y está enlazado en 05.

Los 1006 archivos preexistentes registrados en `baseline_hashes.json` se compararon por SHA-256 al cierre de las pruebas: **cero cambios**. Después se permite únicamente una nota breve añadida a `NOTES.md`, registrada en el control final. Los archivos no subidos del usuario permanecen intactos. No se hicieron commits en el repositorio Julia, ni cambios de código de producción Lean.

## Qué queda como seguimiento, no como resultado verificado

1. Implementar las correcciones propuestas en ramas independientes, con las regresiones mínimas descritas.
2. Revisión humana de definiciones/enunciados y versión del artículo; completar packet y write-up.
3. Revisar por completo referencias y extensiones en la fórmula general cíclica; cerrar las identificaciones generales aún no formalizadas.
4. Repetir cálculos históricos grandes solo si se van a citar y necesitan garantía exacta frente a J1.
5. Si se busca una publicación, estudiar novedad bibliográfica y pruebas completas del anillo y módulos; esta auditoría no certifica prioridad.
