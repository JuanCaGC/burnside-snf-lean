# Plan de los siguientes pasos (escrito el 5 nov 2026; progress check 25 nov, entrega final 9 dic)

Estado de partida: `master` con C1–C10, R1–R9, G1–G3, F1, F4, L1–L5, MIT, auditoría Codex final. L6 en curso (sesión local).
Etiquetas: **ESTIMADO** (mi estimación, no medida), **LEÍDO** (de un informe del repo), **TÚ** (decisión o trabajo de la estudiante).
Regla de trabajo: tareas de ≤ 1 sesión (≈ 0.5–2 días de reloj), cada una con rama propia, informe en `docs/reports/<id>.md`,
`bash scripts/ci.sh` verde antes de fusionar. Sin crédito de nube: todo en sesiones locales.

## 0. Restricciones que ordenan el plan
* El Mac tiene 24 GB: **máximo 2 sesiones pesadas de Lean a la vez** (A₅ llegó a 9–10 GB por proceso). Las tareas de documentación no cuentan.
* Calendario: 20 días hasta el 25 nov, 34 hasta el 9 dic. Congelar código el **2 dic**; 3–8 dic solo write-up y ensayo de defensa.
* Lo más serio que sigue abierto (auditoría Codex §5, C9 T4): **el modelo `BCModel` es el del artículo** (completitud de subgrupos y caracteres,
  independencia del orden). Es lo que más fortalece el paper y la defensa, y lo más arriesgado; por eso se trocea en pasos que dejan algo útil aunque no se llegue al final.

## 1. Pista A — endurecer la biblioteca (tareas pequeñas, bajo riesgo)
| id | tarea | hecho cuando | tamaño | depende de |
|---|---|---|---|---|
| **L6** (en curso) | `#snf_cert … target <matriz>`: el teorema habla de la matriz del usuario; modo estricto de divisibilidad de Smith | tests negativos con certificado válido de otra matriz; informe | 2–4 d ESTIMADO | – |
| **A2** | `#bc_auto`: validar el certificado antes de publicarlo en la caché (archivo temporal + chequeo + renombrar); *timeout* configurable del oráculo con limpieza del proceso | caché envenenada ya no persiste; test | 1 d | – |
| **A3** | Los archivos `.cert`/`.group` pasan a ser dependencias de Lake (`input_file` o equivalente) | cambiar solo el `.cert` fuerza recompilar (probado) | 1–2 d | – |
| **A4** | Proyecto consumidor externo mínimo (`experiments/downstream/`, `require` por ruta) que usa `#snf_cert` y `bc_of_check` sin Examples/Research | `lake build` del consumidor verde; mide imports | 1 d | L6 |
| **A5** | Casos frontera del formato (bloques no seleccionados, 0×n) y tabla única de «qué garantiza cada comando» en `TRUST.md` | tests + tabla | 1 d | L6 |

## 2. Pista B — de «el modelo ejecutable» a «el grupo del artículo» (F6 troceado)
Cada paso termina en un teorema independiente y útil. Archivos nuevos bajo `SNFCert/Roadmap/` (o `SNFCert/BC/` si no depende de Circle).
Detalle de origen: `docs/reports/R7_thm52_lean.md` §3, `docs/reports/R4_formal_roadmap.md` §7, `docs/reports/C9_bc_foundations.md` T4.

| id | tarea | resultado (teorema) | tamaño ESTIMADO | depende de |
|---|---|---|---|---|
| **B1** | Dualidad de Pontryagin: «β genera `H^∨` ⇔ núcleo común trivial» (R7 la usa como *definición* de `Sym.gen`) | `gen_iff_ker_trivial` para `H` abeliano finito, caracteres a `Circle` | 100–150 líneas | – |
| **B2** | Caso concreto S₃: conectar los símbolos abstractos con las 11 columnas de `PsiS3` | biyección símbolos abstractos ↔ columnas de `BCModel 2 S₃`, y `Coker` igual | 150–250 | B1 (solo `gen`) |
| **B3** | Caracteres: `Hom(H, ZMod D) ≃ Hom(H, Circle)` vía `x ↦ exp(2πi·v/D)` con `D` = exponente de `G`; completitud de `T.chars` | cada carácter abstracto es la imagen de uno del modelo, e inyectividad | 150–300 | B1 |
| **B4** | Subgrupos: completitud de `T.subgroups` (cada subgrupo aparece en la lista) y conexión `Subgroup G` ↔ listas | `mem_subgroups_iff` para `GroupEnum` | 150–300 (incierto: ver §5) | – |
| **B5** | Independencia del orden de enumeración (C9 T4): dos `GroupEnum` del mismo grupo dan `BCModel` isomorfos | `BCModel.equiv_of_enum_equiv` | incierto; puede ser solo un análisis | B3, B4 |
| **B6** | Puente `FreeSym ⧸ relBC true ≃ BCModel n E` para `G` concreto → luego general | `bridge`; con `theorem52`: `BCModel ≃ BC′` | 200–400 | B3, B4 |
| B7 (opc.) | L11 (Lema 5.1, `B_n(H)` operacional) y L12 (matriz de bloques de Julia) | certificar las matrices pequeñas de Julia | 300 + 400 | B6 |

Salidas parciales aceptables para el 9 dic: **B1+B2** (todo S₃ de punta a punta contra el artículo) y **B3 o B4** completo. B6 general es objetivo condicional.

## 3. Pista C — teoría de representaciones modular (recomendación de tu asesor)
Antes de gastar sesiones: **TÚ** pregunta al profesor qué espera exactamente (R8 §7 y `docs/guide/research/` tienen preguntas listas).
Tareas candidatas, solo si responde: **C-a** instancia completa `(3,2,3)` en Lean (R8 la dejó como negativo por tamaño 312×128: ver su §2.4); **C-b** identificar factores de composición con caracteres de Brauer en Lean para `(p,r,n)` pequeños; **C-c** nota de 2 páginas «qué se sabe y qué se certificó» para presentar.

## 4. Pista D — entregables (TÚ, con ayuda mía)
| id | tarea | quién | cuándo |
|---|---|---|---|
| D1 | Leer (4.2) del artículo contra `relB2` (`SNFCert/BC/Model.lean:113–134`) y firmar los `REVIEW:` | TÚ | antes del 25 nov |
| D2 | Actualizar `paper/writeup.tex` con F4, R9, auditoría, L6 (resumir, no copiar) | yo propongo borrador, TÚ reescribes | 25 nov primera versión; 8 dic final |
| D3 | Guion del progress check (`docs/guide/research/progress_check_outline.md`) + demo de 5 min (`#snf_cert`, `#bc_cert`, A₅) | TÚ, yo preparo el *script* de demo | 22 nov |
| D4 | Decidir: repo público (hoy privado), nombre del paquete, n = 0, modo estricto Smith | TÚ | 15 nov |

## 5. Olas (cuántas cosas a la vez) y calendario
| ola | fechas | sesiones pesadas (≤ 2) | ligeras / TÚ |
|---|---|---|---|
| **1** | 5–10 nov | L6 (corre) + **B1** | A2 (ligera), D4 |
| **2** | 10–17 nov | **B2** + **B3** (o B4 si B3 se atasca) | A3, fusionar L6/B1, D1 |
| **3** | 17–24 nov | **B4** + A4/A5 | borrador D2, D3 → **progress check 25 nov: demo S₃ de punta a punta + A₅ + `#snf_cert target`** |
| **4** | 25 nov–2 dic | **B6** (parcial) o B5 como análisis | congelar código el 2 dic |
| **5** | 3–8 dic | nada nuevo en Lean | write-up final, ensayo de defensa, `NOTES.md` cerrado |

## 6. Riesgos y qué hacer si fallan
* **B4 (completitud de `T.subgroups`)**: el argumento es «todo subgrupo es join de cíclicos, un `joinStep` por cíclico» (`BC/Group.lean`, docstring de `subgroups`); formalizar el punto fijo puede ser largo. Plan B: certificado del kernel por grupo concreto (la lista contiene un subgrupo por cada subconjunto cerrado) y dejar el teorema general como trabajo futuro, dicho así en el write-up.
* **B3**: depende de elegir la identificación `ZMod D` ↔ raíces de la unidad; hay una elección de generador. Plan B: limitar a `H` de exponente `D` fijo.
* **Memoria**: no lanzar una tercera sesión pesada. Si el Mac se satura, pausar A4/A5.
* **Calendario**: si al 17 nov B1+B2 no están fusionadas, recortar B6 y presentar «S₃ de punta a punta» como alcance de Lean.
* Toda afirmación de los informes de sesiones es *no verificada* hasta que yo reconstruya y corra `scripts/ci.sh` en `master`.

## 7. Qué NO se hace (y se dice en el write-up)
Pipeline automático de Julia a gran escala (la F4 genérica llega a orden ≈ 12; A₅ va por la ruta especializada de R9); P3 «completa»; identificación general con el artículo si B6 no cierra; convención gradada n = 0 (fuera de alcance documentado: n ≥ 1).
