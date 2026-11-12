# Guía del pipeline: de Julia al kernel de Lean

> **Estado vigente (12 nov 2026):** la hoja canónica es [`docs/STATUS.md`](../../STATUS.md). Este archivo se escribió antes (5–6 nov) y conserva filas históricas; si dice otra cosa, vale STATUS.

Esta guía explica **todo lo que no es código fuente de Lean** en el repositorio: los scripts (Julia, Python, shell), los
ficheros intermedios de texto, los ficheros Lean *generados*, y cómo encajan. Está escrita para Juan Camilo, que tiene que
poder defender cada paso.

Documentos de esta carpeta:

| Documento | Qué contiene |
|---|---|
| [README.md](README.md) (este) | El pipeline, el diagrama completo y qué flechas son confiables |
| [scripts.md](scripts.md) | Tabla de **todos** los scripts: propósito, comando, tiempo, si necesitan Julia/GAP, quién los creó, si Lean depende de su salida y **qué probé yo** |
| [data_and_certs.md](data_and_certs.md) | Cada fichero de `certs/`, `data/`, `SNFCert/Data/`, `SNFCert/Modular/Data/` y `docs/reports/*_data\|*_evidence`: formato, tamaño, regeneración |
| [reproduce.md](reproduce.md) | Receta paso a paso desde un clon limpio, tests Python, regeneración y trampas (macOS) |
| [repo_map.md](repo_map.md) | Árbol anotado del repositorio y tabla tarea → brief → informe → PR → ficheros |

Convención de esta guía: **VERIFICADO** = lo ejecuté en este Mac (salida citada en `scripts.md`); **NO PROBADO** = no lo
ejecuté (por coste, porque necesita un build de Lean que el Mac no tenía preparado, o porque falta una herramienta);
**NO VERIFICADO** = afirmación que solo viene de un documento del repo y no comprobé.

---

## 1. En una frase

Julia (con OSCAR) calcula la matriz de relaciones y una descomposición de Smith **sin confiar en ella**; el resultado se
escribe como texto (`certs/*.txt`), un script de Python lo convierte en un módulo Lean con listas literales
(`SNFCert/Data/*.lean`), y **el kernel de Lean re-verifica** las igualdades `U·A·V = D`, `U·Uinv = 1`, `V·Vinv = 1`.
Si algo de la cadena produce basura, el kernel lo rechaza; lo que el kernel no puede comprobar es que la matriz `A`
sea la matriz de relaciones de `BC_n(G)` tal como la define el paper. Esa es la brecha que las tareas C2–C9 y R4 atacan.

---

## 2. El pipeline principal

Es la cadena del `CLAUDE.md`:

```
Julia/OSCAR (no confiable)  →  certs/*.txt  →  scripts/export_snf*.py (no confiable)  →  SNFCert/Data/*.lean  →  kernel de Lean
```

| # | Paso | Herramienta | Produce | ¿Confiable? | Qué comprueba el siguiente paso |
|---|---|---|---|---|---|
| 1 | Cálculo de `A, U, V, D` (+ `Uinv, Vinv` a veces) | `scripts/gen_cert.jl`, `scripts/gen_c2s3_cert.jl` (Julia + OSCAR, lee `~/Groups/bc` en solo lectura) | `certs/*.txt` (bloques `A`, `U`, `V`, `D`, `Uinv`, `Vinv`) | **No** | Nada todavía: los `assert` de Julia son comprobaciones *dentro* del mismo programa no confiable |
| 2 | Texto → módulo Lean | `scripts/export_snf.py` (con `--ctor` para las listas `Int.negSucc`) y `scripts/export_snf_sparse.py` (formato disperso) | `SNFCert/Data/*.lean`, `SNFCert/Data/Sparse/*.lean` | **No** | Nada: el exportador verifica formas y `U·A·V = D` en Python, pero eso no cuenta como prueba |
| 3 | Verificación | Kernel de Lean + Mathlib: `decide +kernel` sobre `Certificate.check`, `checkSparse`, … | Teoremas `S3_group`, `S4_group`, `C2S3_group`, `BC2S3`, … | **Sí** (junto con el enunciado) | — es el final |

Lo que **sí** se prueba: si el kernel acepta, entonces `A` tiene cokernel `ℤ^freeRank × ⊕ ℤ/dᵢ` (Teorema 1/2 de
`SNFCert/Core.lean` y `SNFCert/Torsion.lean`).

Lo que **no** se prueba: que `A` sea la matriz de relaciones de `BC_n(G)`. Ver §4.

---

## 3. Diagrama completo (Mermaid)

Incluye el pipeline principal y los flujos secundarios: la reimplementación en Python, los oráculos de símbolos, el
pipeline de módulos (`modcert`), los generadores de etapas y las comprobaciones.
Los **nodos rojos** son productores no confiables (Julia, exportadores, generadores); los **verdes** son confiables
(kernel de Lean y enunciados). Cada arista tiene su etiqueta «no confiable» o «confiable». Las flechas **punteadas**
(`-.->`) son comprobaciones que leen datos pero que ningún teorema de Lean importa. El experimento `hex` (C3) está
fuera del diagrama: es un proyecto Lean aislado (ver `scripts.md` §7.2).

```mermaid
flowchart LR
  %% ---------- productores NO confiables ----------
  subgraph NC["Productores no confiables"]
    JUL["Julia + OSCAR<br/>~/Groups/bc/BurnsideC.jl<br/>(solo lectura)"]
    GENJ["gen_cert.jl<br/>gen_c2s3_cert.jl<br/>gen_more_certs.sh"]
    DUMP["SNFCert/BC/Dump.lean<br/>(Lean ejecutable:<br/>matriz del modelo)"]
    SNFPY["snf_py.py<br/>SNF en Python"]
    EXP["export_snf.py<br/>export_snf_sparse.py"]
    EXPMOD["modcert/export_lean.py"]
    GENG["gen_group_enums.py"]
    STG["SNFCert/BC/StageGen.lean<br/>+ regen_stage.sh"]
    ORC["export_direct_symbols.jl<br/>(oráculo Julia)"]
    PYM["modcert/produce.py<br/>cert_a.py, cert_b.py, cert_st.py"]
    RPSI["r4_psi_s3.py --lean"]
  end

  %% ---------- ficheros intermedios de texto ----------
  subgraph TXT["Ficheros intermedios (texto)"]
    CERTS["certs/*.txt<br/>bloques A U V D Uinv Vinv"]
    CBM["certs/bc_model_*.txt<br/>(matriz del modelo Lean)"]
    ORAC["certs/oracle/*.txt"]
    MCERT["data/modcert/*.txt"]
  end

  %% ---------- Lean generado ----------
  subgraph LG["Lean generado (no editar)"]
    DATA["SNFCert/Data/Snf.lean, C2S3.lean,<br/>BCModelS3.lean"]
    SPARSE["SNFCert/Data/Sparse/*.lean"]
    STGL["SNFCert/BC/Stage/*.lean<br/>GroupsS4C2S3.lean"]
    MODL["SNFCert/Modular/Data/<br/>P2R2N2L2, P3R2N2L3"]
    PSID["SNFCert/Roadmap/PsiS3Data.lean"]
  end

  %% ---------- confiable ----------
  subgraph TR["Confiable"]
    KER["Kernel de Lean + Mathlib<br/>decide +kernel"]
    ENU["Enunciados: coker_equiv_pi_zmod,<br/>Certificate.check, S3_group, ...<br/>(+ docstrings REVIEW:)"]
  end

  %% ---------- Python independiente y comprobaciones ----------
  subgraph IND["Comprobaciones independientes (no alimentan Lean)"]
    BC52["bc52.py<br/>Teorema 5.2 en Python"]
    AUD["audit_bc_py.py<br/>definición directa (3ª impl.)"]
    BN["modcert/bn.py<br/>(enunciado R6)"]
    CMP["compare_symbols.py<br/>audit_compare_lean.py"]
    REP["audit_reparse.py<br/>check_all.py"]
    TAB["bc_table.py, bc_explore.py<br/>data/bc_table.csv"]
  end

  %% ---------- pipeline principal ----------
  JUL -- "no confiable" --> GENJ
  GENJ -- "texto" --> CERTS
  CERTS -- "no confiable" --> EXP
  EXP -- "no confiable" --> DATA
  DATA -- "confiable" --> KER
  ENU -- "confiable" --> KER

  %% ---------- flujo del modelo Lean ----------
  DUMP -- "no confiable (lake env lean --run)" --> SNFPY
  SNFPY --> CBM
  CBM -- "no confiable" --> EXP
  CBM -- "no confiable" --> SPARSE
  SPARSE -- "confiable" --> KER

  %% ---------- certificados disperso desde los densos ----------
  CERTS -- "no confiable" --> SPARSE

  %% ---------- generadores de etapas y grupos ----------
  STG --> STGL
  GENG --> STGL
  STGL -- "confiable" --> KER

  %% ---------- modcert ----------
  BN --> PYM
  PYM --> MCERT
  PYM --> EXPMOD
  EXPMOD -- "no confiable" --> MODL
  MODL -- "confiable" --> KER

  %% ---------- R4 ----------
  RPSI --> PSID
  PSID -- "confiable" --> KER

  %% ---------- oráculos y comprobaciones (sin Lean) ----------
  JUL --> ORC
  ORC --> ORAC
  ORAC --> CMP
  DUMP -.-> CMP
  AUD --> CMP
  BC52 --> TAB
  MCERT --> REP
  CERTS -.-> REP
  DATA -.-> REP
  BN -.-> AUD

  classDef untrusted fill:#fde2e2,stroke:#b33,color:#000;
  classDef trusted fill:#e2f7e2,stroke:#2a2,color:#000;
  class JUL,GENJ,DUMP,SNFPY,EXP,EXPMOD,GENG,STG,ORC,PYM,RPSI untrusted;
  class KER,ENU trusted;
```

Notas para leer el diagrama:

* `Dump.lean` es un programa Lean (no el kernel) que imprime la matriz de relaciones del modelo `BCModel` definido en
  Lean. La matriz **no** se certifica por sí misma: después pasa por `snf_py.py` y por la cadena no confiable, y
  el kernel comprueba el SNF resultante; la fidelidad del modelo a la definición se apoya en `REVIEW:` y en las
  comprobaciones diferenciales (`CMP`).
* Las líneas punteadas (`-.->`) son comprobaciones: leen certificados y datos, pero ningún teorema de Lean las importa.
* `data/modcert/*.txt` **no** es importado por Lean: son certificados que `check_all.py` re-verifica en Python. Los
  ficheros de Lean de `SNFCert/Modular/Data/` se generan **de nuevo** por `export_lean.py` (ver `reproduce.md`).

---

## 4. Qué flechas son confiables, y qué NO cierra Lean

| Confiable | Motivo |
|---|---|
| Kernel de Lean 4 + Mathlib `v4.35.0` | Es el juez. Los `decide +kernel` se reducen en el kernel, no en el elaborador. |
| Enunciados de los teoremas principales (`CLAUDE.md` regla 2) | Son la especificación. Cambiarlos cambia lo que se prueba. |
| Definiciones con docstring `REVIEW:` | Las tiene que leer el estudiante línea a línea contra el paper. |
| `#print axioms` (`SNFCert/Axioms.lean`) | Solo `propext`, `Classical.choice`, `Quot.sound`: sin `sorry`, sin `native_decide`. |

No confiables (aunque el resultado sea "correcto" hoy): Julia/OSCAR, `export_*.py`, `snf_py.py`, `gen_*.py`, los
generadores de etapas, `produce.py`, `export_lean.py`. Un error en ellos **solo puede hacer fallar** la comprobación del
kernel; no puede hacerla pasar con un enunciado falso. Eso es lo que significa "untrusted" en este proyecto.

**Lo que no cierra ningún script ni el kernel**: que `A` (o la matriz del modelo) coincida con la matriz de relaciones
de `BC_n(G)` del paper. Lo intentan: `docs/spec/bc_definition.md` (especificación), `SNFCert/BC/*` (definición dentro de
Lean), `audit_bc_py.py` (tercera implementación independiente), `bc52.py` (Teorema 5.2 en Python, validado contra
los valores impresos del paper), y `SNFCert/Roadmap/` (R4). Ver `docs/reports/C8_bc_audit.md` y `docs/reports/R4_formal_roadmap.md`.

---

## 5. Los flujos secundarios, en una tabla

| Flujo | Entrada | Salida | Lean lo usa | Script(s) principal(es) |
|---|---|---|---|---|
| Certificados densos (S₃, S₄, C₂×S₃, …) | Julia (`gen_cert.jl`) o `certs/snf_certificates.txt` | `certs/*.txt` → `SNFCert/Data/*.lean` | Sí (`Instances*.lean`) | `gen_cert.jl`, `export_snf.py` |
| Certificados dispersos | `certs/*.txt` y `SNFCert/Data/Snf.lean` | `SNFCert/Data/Sparse/*.lean` | Sí (`SparseInstances.lean`, `SparseSmall.lean`, `BC/BC2S4.lean`, …) | `export_snf_sparse.py` |
| Modelo BC dentro de Lean | `SNFCert/BC/Model.lean` vía `Dump.lean` | `certs/bc_model_*_n*.txt` → `Data/BCModel*.lean` | Sí (`BC2S3`, `BC2S4`, `BC2C2S3`) | `regen_bc_data.sh`, `regen_bc_sparse.sh`, `snf_py.py` |
| Etapas (literales + `computation = literal`) | `SNFCert/BC/StageGen.lean` | `SNFCert/BC/Stage/*.lean` | Sí | `regen_stage.sh` |
| Grupos S₄ y C₂×S₃ como listas | `gen_group_enums.py` | `SNFCert/BC/GroupsS4C2S3.lean` | Sí | `gen_group_enums.py` |
| Oráculo de símbolos (Julia) | `bc_direct` en `~/Groups/bc` | `certs/oracle/*.txt` | No (solo comparación) | `export_direct_symbols.jl`, `compare_symbols.py`, `run_symbol_tests.sh` |
| Teorema 5.2 en Python | grupos de `bc_groups.py` | números (`bc52.py`), `data/bc_table.csv` | No | `bc52.py`, `bc_table.py`, `bc_explore.py`, `test_bc52.py` |
| Definición directa en Python (3ª impl.) | grupo y `n` | símbolos, HNF, cokernel | No (auditoría C8) | `audit_bc_py.py`, `run_c8_audit.sh` |
| Módulos `GL_r(F_p)` (R6) | `modcert/bn.py` | `data/modcert/*.txt` (Python) y `SNFCert/Modular/Data/*.lean` (Lean) | Sí, solo las dos instancias de `Modular/Data` | `make_data.py`, `check_all.py`, `export_lean.py` |
| Isomorfismo Ψ en S₃ (R4) | `certs/bc_model_s3_n2.txt` (matriz del modelo) y el bloque S₃ de `certs/snf_certificates.txt` (Thm 5.2) | `SNFCert/Roadmap/PsiS3Data.lean` | Sí (`Roadmap/PsiS3`, en el root) | `r4_psi_s3.py --lean` |
| Sondeo `hex` (C3) | certificados de `certs/` | proyecto aislado `experiments/hexprobe/` | No (fuera del root) | `experiments/hexprobe/scripts/*` |
| Parches a la librería Julia (R2) | `~/Groups/bc` @ `055d1b5` | `docs/patches/julia/*.diff` (no aplicados) | No | `scripts/r2/*` |

---

## 6. Dónde mirar después

* ¿Qué hace exactamente cada script y cuánto tarda? → [scripts.md](scripts.md)
* ¿Qué contiene `certs/bc_model_s3_n2.txt`? ¿Cómo se leen los bloques? → [data_and_certs.md](data_and_certs.md)
* ¿Cómo reproduzco todo desde un clon? → [reproduce.md](reproduce.md)
* ¿Dónde está cada tarea y su PR? → [repo_map.md](repo_map.md)
