# Decisiones de diseño de la biblioteca (provisionales, 5 nov 2026)

La estudiante aprobó `docs/design/library.md` el 5 nov. Las decisiones D-L1…D-L8 que ese documento dejaba abiertas se toman, **provisionalmente
y sin comprometer nada irreversible**, así (cada una se puede revertir antes de la v0.1; marcar aquí si cambian):

| id | decisión provisional | por qué | reversible |
|---|---|---|---|
| D-L1 | un paquete, varias `lean_lib` definidas por *módulos* (sin mover archivos ni cambiar nombres de módulo) | no rompe ramas en curso (R9) ni las rutas de los informes | sí |
| D-L2 | los enunciados públicos de §4.1 son *propuestas*; cada uno se promueve con docstring `REVIEW:` y espera la aprobación de la estudiante antes de la v0.1 | regla del curso: los enunciados son de la estudiante | sí |
| D-L3 | **conservar `BCModel`/`GroupEnum`** (no se cambia nada marcado `REVIEW:`); la entrada por tabla construye un grupo de Mathlib desde la tabla y su `GroupEnum` | evita invalidar `BC2_*` y las auditorías C8/C10 | sí |
| D-L4 | **licencia MIT (decidida por la estudiante el 2026-11-05; archivo `LICENSE`)**; el repositorio sigue privado: hacerlo público es decisión pendiente de la estudiante | es legal y de cara al exterior | – |
| D-L5 | alcance objetivo antes del 9 dic: F0–F4 (v0.5), F5–F6 como trabajo futuro | §9 de library.md | sí |
| D-L6 | `SNFCert.Core` se mantiene en el mismo repo; separarlo es posterior | menos mantenimiento | sí |
| D-L7 | formato de intercambio: texto (`cert v1`; hecho: cabecera `CERT 1`, especificada en `docs/spec/formats.md`) | continuidad con `certs/*.txt` | sí |
| D-L8 | el wrapper Julia vive en `scripts/julia/` de este repo (el repo de Julia es de solo lectura para los agentes) | `~/Groups` solo lectura | sí |

Reglas para los agentes de la biblioteca: no cambiar enunciados existentes ni `REVIEW:`; código nuevo en archivos nuevos; nada de `sorry`/`native_decide`/axiomas;
el enunciado de cualquier teorema generado se construye desde las entradas del usuario, nunca desde la salida del oráculo; un archivo de CI de GitHub **no** se puede
subir con el token actual (falta el permiso `workflow`): se guarda como plantilla en `ci/` y se prueba con `scripts/ci.sh`.
