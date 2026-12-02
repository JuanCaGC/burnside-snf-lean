# Reproducir todo desde un clon limpio

> **Estado vigente (12 nov 2026):** la hoja canónica es [`docs/STATUS.md`](../../STATUS.md). Este archivo se escribió antes (5–6 nov) y conserva filas históricas; si dice otra cosa, vale STATUS.

Receta para reproducir el proyecto desde cero: preparar el entorno, compilar, regenerar cada fichero generado y comprobar
que el `git diff` queda limpio, y ejecutar las suites de Python. Al final, las trampas que encontré.

Lo que está marcado **SÍ** se ejecutó en este Mac el 2026-11-04 y la salida está citada. **NO PROBADO** = no lo ejecuté
(motivo en cada caso). Ningún comando de esta guía escribe fuera del repositorio ni en `~/Groups`.

Repositorio: `https://github.com/JuanCaGC/burnside-snf-lean` (remoto `origin` del worktree). Rama de trabajo de esta guía:
`claude/g2-pipeline-guide-54991f`.

---

## 0. Prerrequisitos

| Herramienta | Versión verificada | Para qué | Cómo comprobarla |
|---|---|---|---|
| `git` | cualquiera reciente | clonar | `git --version` |
| `elan` (gestor de Lean) | 4.2.4 (NOTES.md) | instalar Lean | `elan --version` |
| Lean | `leanprover/lean4:v4.35.0` (`lean-toolchain`) | compilar | `lean --version` |
| Mathlib | tag `v4.35.0` (`lakefile.toml`) | biblioteca | se descarga con `lake exe cache get` |
| Python | 3.14.7 (`/opt/homebrew/bin/python3`) | scripts y tests | `python3 --version` (los scripts usan solo la biblioteca estándar) |
| Julia | 1.12.4 (`~/.juliaup`) | **opcional**: regenerar certificados | `julia --version` |
| OSCAR | instalado en `~/.julia/packages` | **opcional**, solo Julia | `ls ~/.julia/packages \| grep -i oscar` |
| `gap` | **no instalado** en el PATH | solo `scripts/r2/*` | `which gap` (no aparece) |
| `gh` | `/opt/homebrew/bin/gh` | abrir PRs | `gh --version` |

Julia/OSCAR solo son necesarios para **regenerar** certificados de `certs/` (`gen_cert.jl`, `gen_c2s3_cert.jl`,
`export_direct_symbols.jl`, `theta_check.jl`). Para compilar y verificar Lean **no** hacen falta.

Julia lee el código del estudiante en `~/Groups/bc` (repositorio `JuanCaGC/combinatorial-burnside-groups`, commit
`055d1b5`). **Solo lectura.** Antes y después de cada uso:

```bash
git -C ~/Groups status --short      # debe imprimir nada (limpio)
git -C ~/Groups rev-parse --short HEAD   # 055d1b5
```

Verificado: al final de mi sesión `git -C ~/Groups status --short` imprimió 0 líneas y `HEAD` es `055d1b5`.

---

## 1. Clonar

```bash
git clone https://github.com/JuanCaGC/burnside-snf-lean.git
cd burnside-snf-lean
git checkout claude/g2-pipeline-guide-54991f      # o master, cuando esté fusionado
git status --short                                # debe estar limpio
```

Nota: las PRs #1 a #14 aparecen como merges en el historial de esta rama (`git log --merges`). `master` es la rama
principal de las PRs de esta guía.

---

## 2. Preparar Lean (bootstrap)

El script idempotente es `scripts/cloud_bootstrap.sh`. Hace: instalar `elan` si falta, `elan toolchain install`, `lake exe cache get`
(descarga la caché de Mathlib) y `lake build SNFCert.Core` como prueba de humo.

```bash
bash scripts/cloud_bootstrap.sh
```

**NO PROBADO en este worktree**: el worktree no tiene `.lake/` y el Mac ya tiene el toolchain. La copia principal del
repositorio (`/Users/juancagc/Final CAFM Lean`) sí tiene `.lake/` (≈ 7,7 GB) y paquetes (`Cli`, `LeanSearchClient`, `Qq`, …).
Lo que sí verifiqué: `~/.elan/toolchains/leanprover--lean4---v4.35.0` existe y `lake` está en `~/.elan/bin`.

Si `lake exe cache get` falla por red, el mensaje de error nombra el servidor bloqueado: hay que permitirlo.

---

## 3. Compilar

```bash
lake build                            # proyecto completo
lake build SNFCert.Core               # un módulo
lake env lean SNFCert/Core.lean       # un fichero (necesita sus módulos ya compilados)
python3 scripts/timeit.py 600 SNFCert/Core.lean   # un fichero con límite de tiempo (sustituto de timeout)
```

Tiempos y memoria según `NOTES.md` (**no medidos aquí**): `lake build` completo ≈ 2 min en el Mac del estudiante y
≈ 4 min en la caja de la nube (4 núcleos, 16 GB). `SNFCert/Instances.lean` necesita 7–10 GB.

Reglas que vienen de `CLAUDE.md` y `NOTES.md`:

* **Nunca dos builds de Lean a la vez.** En la nube se produjo un OOM (`NOTES.md`, auditoría C5).
* Los módulos pesados son `SNFCert.Instances`, `SNFCert.InstancesC2S3`, `SNFCert.BC.Stage.S4` (≈ 350 s y 8 GB según
  `docs/reports/C7_bc_step_e.md`). Se compilan de uno en uno: `lake build SNFCert.BC.Stage.S4`.
* Comprobación de axiomas: `lake build SNFCert.Axioms` (o `lake env lean SNFCert/Axioms.lean`). Solo deben aparecer
  `propext`, `Classical.choice`, `Quot.sound`. Las salidas guardadas de R1 están en
  `docs/reports/R1_data/axioms_after_step6.txt`.

**NO PROBADO en esta sesión**: ningún build de Lean. Motivo: el worktree no tenía `.lake/` y el Mac estaba compartido
con otras sesiones que ya compilaban (varios procesos `lean` y `lake build` activos durante mi sesión). Según las reglas
de este proyecto no lancé uno más.

---

## 4. Regenerar cada fichero generado y confirmar `git diff` limpio

Patrón general: regenerar → `git status` / `git diff --stat` → si sale algo, el fichero generado no coincide con su fuente.

```bash
python3 scripts/export_snf.py --ctor certs/snf_certificates.txt SNFCert/Data/Snf.lean
python3 scripts/export_snf.py --ctor certs/c2s3_certificate.txt SNFCert/Data/C2S3.lean
python3 scripts/export_snf.py certs/bc_model_s3_n2.txt SNFCert/Data/BCModelS3.lean
git status --short SNFCert/Data
```

Tabla completa (todas verificadas en este Mac salvo donde se indica):

| Fichero generado | Comando de regeneración | Resultado |
|---|---|---|
| `SNFCert/Data/Snf.lean` | `python3 scripts/export_snf.py --ctor certs/snf_certificates.txt SNFCert/Data/Snf.lean` | **SÍ**: byte a byte |
| `SNFCert/Data/C2S3.lean` | `python3 scripts/export_snf.py --ctor certs/c2s3_certificate.txt SNFCert/Data/C2S3.lean` | **SÍ**: byte a byte |
| `SNFCert/Data/BCModelS3.lean` | `python3 scripts/export_snf.py certs/bc_model_s3_n2.txt SNFCert/Data/BCModelS3.lean` | **SÍ**: byte a byte |
| `SNFCert/Data/Sparse/{A5,D5,D7,S5,S6,C2xS3,BCModelC2xS3,BCModelS4}.lean` | `python3 scripts/export_snf_sparse.py SNFCert/Data/Sparse certs/a5_n2.txt certs/d5_n2.txt …` (un fichero por entrada) | **SÍ**: byte a byte |
| `SNFCert/Data/Sparse/{S3,S4}.lean` | `python3 scripts/export_snf_sparse.py OUT certs/snf_certificates.txt` | **SÍ** salvo la primera línea (cabecera) |
| `SNFCert/Data/Sparse/{S3,S4}.lean` desde `SNFCert/Data/Snf.lean` | `python3 scripts/export_snf_sparse.py OUT SNFCert/Data/Snf.lean` | **FALLA**: `ValueError … 'Int.negSucc'` (ver §8) |
| `SNFCert/Modular/Data/P2R2N2L2.lean` | `python3 -m scripts.modcert.export_lean 2 2 2 2` | **SÍ**: byte a byte |
| `SNFCert/Modular/Data/P3R2N2L3.lean` | `python3 -m scripts.modcert.export_lean 3 2 2 3` | **SÍ**: byte a byte |
| `SNFCert/Modular/Data/P2R3N3L2.lean` | `python3 -m scripts.modcert.export_lean 2 3 3 2 --no-certA` | **SÍ** (con `--no-certA`; sin esa opción **cambia** 42 líneas) |
| `SNFCert/BC/GroupsS4C2S3.lean` | `python3 scripts/gen_group_enums.py` | **SÍ**: byte a byte (no tiene argumentos) |
| `data/modcert/certA_*`, `certB_*`, `certSt_*` (20 ficheros) | `python3 -m scripts.modcert.make_data` | **SÍ**: byte a byte (8 s) |
| `SNFCert/Roadmap/PsiS3Data.lean` | `python3 -I scripts/r4_psi_s3.py --lean` | NO PROBADO (sobrescribe; ver `scripts.md`) |
| `SNFCert/BC/Stage/*.lean` | `bash scripts/regen_stage.sh S4 2 split` | NO PROBADO (necesita `lake env lean --run SNFCert/BC/StageGen.lean`) |
| `certs/bc_model_*_n*.txt` y `SNFCert/Data/BCModel*` desde Lean | `bash scripts/regen_bc_data.sh S3 2 BCModelS3` | NO PROBADO (necesita `Dump.lean` compilado) |
| `certs/oracle/direct_symbols_S3_n2.txt` | `julia --project=/Users/juancagc/Groups/bc scripts/export_direct_symbols.jl S3 2 OUT.txt` | **SÍ**: byte a byte (37 s) |
| `certs/*.txt` (Julia) | ver §5 | parcial (ver §5) |

Comprobación final, que es lo que pide el enunciado:

```bash
git status --short             # no debe listar ningún fichero generado
git diff --stat                # vacío
```

Si `git status` lista un fichero de `SNFCert/Data` después de regenerarlo, el generador o la fuente han cambiado. No lo
edites a mano (`CLAUDE.md`, regla 3). Restaura con `git checkout -- FICHERO` y mira qué cambió el script.

Regla de Python: los exportadores generan rutas relativas al repositorio. Ejecútalos siempre desde la raíz.

---

## 5. Regenerar certificados desde Julia (opcional, necesita OSCAR)

Escribir siempre en una carpeta temporal o en `certs/` **solo** si quieres sobrescribir (y luego `git diff`).

```bash
# S3, n=2 -> verificado: A, U, V, D idénticos a certs/snf_certificates.txt (líneas 2-42), ~44 s
T=$(mktemp -d)                                                                       # carpeta temporal
julia --project=/Users/juancagc/Groups/bc scripts/gen_cert.jl S3 2 "$T/S3_n2.txt"

# C2xS3, n=2 -> verificado: A, U, V, D idénticos a certs/c2s3_certificate.txt, ~54 s
julia --project=/Users/juancagc/Groups/bc scripts/gen_c2s3_cert.jl OUT.txt

# Oráculo S3 n=2 -> verificado byte a byte, ~37 s
julia --project=/Users/juancagc/Groups/bc scripts/export_direct_symbols.jl S3 2 OUT.txt

# Prueba del término Θ₂ (F1 de C8) -> verificado: 8 de 8 casos AGREE, ~54 s
julia --project=/Users/juancagc/Groups/bc scripts/theta_check.jl
```

Salida real de `theta_check.jl` (copiada de mi ejecución):

```text
C3xC3 n=2    |G|=9  Thm 5.2: Z^15   direct: Z^15   symbols=64   AGREE
C3xC3 n=3    |G|=9  Thm 5.2: Z^3   direct: Z^3   symbols=200   AGREE
C2xC4 n=2    |G|=8  Thm 5.2: (Z/2)^7 × Z^6   direct: (Z/2)^7 × Z^6   symbols=68   AGREE
C2xC4 n=3    |G|=8  Thm 5.2: (Z/2)^3   direct: (Z/2)^3   symbols=185   AGREE
C2xC2 n=2    |G|=4  Thm 5.2: (Z/2)^2   direct: (Z/2)^2   symbols=15   AGREE
C2xC2 n=3    |G|=4  Thm 5.2: 0   direct: 0   symbols=28   AGREE
C2xC6 n=2    |G|=12  Thm 5.2: (Z/2)^14 × Z/4 × Z^20   direct: (Z/2)^14 × Z/4 × Z^20   symbols=157   AGREE
C2xC6 n=3    |G|=12  Thm 5.2: (Z/2)^9   direct: (Z/2)^9   symbols=565   AGREE
```

Salida real de `gen_cert.jl S3 2` (tramo final):

```text
S3 n=2: 2 [H,Y] blocks; A size = (10, 7); structure+presentation 3.9 s; certify_snf 0.0 s
U*A*V == D: true; det(U) = -1; det(V) = 1; Smith chain: true
certificate group = Z/2; bc(st, n).total = Z/2; match: true
```

Los certificados grandes (`s5_n2`, `s6_n2`) se regeneran con `scripts/gen_more_certs.sh`, que **sobrescribe `certs/`**
(NO PROBADO; ejecuta cada `gen_cert.jl` por separado a una carpeta temporal si quieres comprobarlo).

Verificado en `certs/gen_more.log`: S₅ n=2 → `(Z/2)^6 × Z/4`, `match: true`.

---

## 6. Suites de Python

Todas se ejecutan desde la raíz del repositorio. Resultados de mi ejecución (2026-11-04):

### 6.1 Tests de `bc52.py` (Teorema 5.2 en Python)

```bash
python3 scripts/test_bc52.py --all
```

**Resultado: PASA.** Últimas líneas de la salida:

```text
      Theorem 5.2 and the direct definition agree in 63 of 63 cases

185 checks, 0 failures, 43s
```

(exit 0, 44 s de pared). `--all` incluye `--audit`: compara `bc52` con la definición directa de `audit_bc_py.py` en grupos de orden ≤ 24.
Sin flags (`python3 scripts/test_bc52.py`) corre la parte rápida; no lo medí.

### 6.2 Tests de `scripts/modcert`

```bash
python3 -m unittest scripts.modcert.tests.test_cert_a scripts.modcert.tests.test_cert_b_st_chars scripts.modcert.tests.test_validate_bn
```

**Resultado: PASA.** Salida final:

```text
Ran 31 tests in 20.482s

OK
```

(exit 0, 21 s). La salida completa también tiene puntos por test.

```bash
python3 -m scripts.modcert.check_all
```

**Resultado: PASA.** Última línea: `all certificates verified` (exit 0, 20 s). Recorre los 20 certificados de
`data/modcert/` y muestra por cada uno `OK <fichero> <tiempo> {…}`, por ejemplo:

```text
OK    certSt_p3_r3_n4_l3.txt                  4.6s  {'p': 3, 'r': 3, 'n': 4, 'twist': 1, 'dim': 27, 'U_order': 27}
all certificates verified
```

### 6.3 Auditoría C8 (parte Python) y definición directa

```bash
bash scripts/run_c8_audit.sh py          # groupfacts table sensitivity sensitivity-extra theta thetacond mutants cyclic
python3 -I scripts/audit_bc_py.py table  # tabla de la especificación
```

**Resultado: PASA** (exit 0, 14 s). Ejemplo de `table` (cabecera y primeras filas):

```text
group   n  #sym  coker                       spec#  spec-coker           oracle-symbols
C3      2     5  Z                               5  Z                    EQUAL   [OK] rows=4
S3      2    11  Z/2                            11  Z/2                  EQUAL   [OK] rows=46
S4      2   107  (Z/2)^3                       107  (Z/2)^3              EQUAL   [OK] rows=2092
C2xS3   2    68  (Z/2)^5 x Z/4                  68  (Z/2)^5 x Z/4        EQUAL   [OK] rows=497
```

`cyclic` imprime, por ejemplo, `BC_2(C7): 27 symbols, coker = Z^3 x Z/2`.

### 6.4 R4 (Teorema 5.2 frente a la definición; Möbius; Ψ)

```bash
python3 -I scripts/r4_check_mobius.py          # → "all checks passed"
python3 -I scripts/r4_extra_vanishing.py S3:2  # → "(4.3) is a consequence … in ALL tested cases"
python3 -I scripts/r4_psi_check.py             # → "ALL OK" (2 s)
python3 -I scripts/r4_psi_s3.py                # → "verified in Python: A1 Q = P1 A2, A2 R = P2 A1, R Q = 1 + M A2, Q R = 1 + N A1"
```

**Resultado: PASAN** los cuatro.

### 6.5 Comprobaciones pequeñas

```bash
python3 scripts/count_symbols.py S4 2          # 107 símbolos
python3 scripts/bc52.py S4 2                   # BC_2(S4) = (Z/2)^3
python3 -I scripts/check_tex_names.py paper/writeup.tex   # exit 0
python3 scripts/compare_symbols.py SALIDA certs/oracle/direct_symbols_S3_n2.txt 11   # "OK Lean=11 oracle=11"
python3 -m scripts.modcert.chars               # = data/modcert/chars_p3.txt
python3 -m scripts.modcert.trace_distinguish 3 2 3 3   # (y 3 3 4 3 y 2 3 3 2) = data/modcert/trace_distinguish_p3.txt
```

`compare_symbols.py` detecta diferencias: comparado con `certs/oracle/direct_symbols_S3_n3.txt` sale con código 1.

### 6.6 Tests que **fallan** en este Mac

```bash
python3 scripts/audit_reparse.py --cert C2xS3=certs/c2s3_certificate.txt
```

**FALLA** (exit 1). Procesa `BCModelS3.lean` (`shape A=26x11; UAV=D, … OK; free rank 0; torsion [2]`) y luego revienta:

```text
  File ".../scripts/audit_reparse.py", line 34, in lean_namespaces
    mats[d.group(1)] = [[int(x) for x in r.replace(",", " ").split()] for r in rows]
ValueError: invalid literal for int() with base 10: 'Int.negSucc'
```

Causa: el parser solo lee enteros con signo (`-k`), y `Snf.lean`/`C2S3.lean` se generan con `--ctor` (`Int.negSucc k`).
Es un fallo de la auditoría C5, no de los datos: los datos están bien (regeneración byte a byte). **No** lo presentes como
una auditoría que pasa.

`python3 scripts/bc_table.py …` y `python3 scripts/memprof.py …` también fallan en macOS (ver §8).

---

## 7. Lo que no pude probar (y por qué)

| Qué | Motivo |
|---|---|
| `lake build` completo y `lake env lean` de cualquier módulo | el worktree no tiene `.lake/`; el Mac tenía varios builds de otras sesiones; regla de no lanzar builds extra |
| `scripts/regen_*.sh`, `check_cokernels.sh`, `run_symbol_tests.sh`, `run_c8_audit.sh lean` | necesitan `lake env lean --run SNFCert/BC/Dump.lean` (Lean) |
| `scripts/r2/*` | necesitan `gap` (no instalado) y rutas `/home/user/…` de la nube |
| `scripts/bc_table.py` completo, `bc_pass2.py` | fallan en macOS (ver §8) |
| `scripts/profile_build.py`, `timeit.py` sobre el proyecto | builds de horas / necesitan `.lake` |
| `experiments/*` | exploraciones; sin objetivo de reproducción |

---

## 8. Trampas (todas comprobadas salvo donde se indica)

1. **macOS no tiene `timeout`.** Comprobado: `(eval):1: command not found: timeout`. Usa
   `python3 scripts/timeit.py SEGUNDOS fichero.lean` (para Lean) o `scripts/memtime.py SEGUNDOS comando …`.
2. **zsh y los globs.** Comprobado: `grep -rln … SNFCert --include=*.lean` (sin comillas) da `no matches found: --include=*.lean`.
   Pon siempre el patrón entre comillas: `--include='*.lean'`. Además, zsh no separa por espacios una variable sin
   comillas como hace bash (comportamiento por defecto de zsh; no lo comprobé aquí). Para bucles, usa `for f in *.lean`
   o un `bash -c '…'`.
3. **`bc_table.py` no funciona en macOS.** Comprobado: el inicializador de los workers hace
   `resource.setrlimit(RLIMIT_AS, …)` (línea 99), y macOS responde `current limit exceeds maximum limit`. Los workers
   mueren una y otra vez (193 errores en el log) y el `Pool` **se bloquea**: tuve que matarlo a los 212 s. La misma
   función se usa en `bc_pass2.py`. Workaround: ninguno sin editar el script (no lo edité: la regla es no tocar scripts
   ajenos a la tarea).
4. **`memprof.py` solo funciona en Linux.** Comprobado: `FileNotFoundError: '/proc'`.
5. **`memtime.py` etiqueta mal la memoria en macOS.** Comprobado: `ru_maxrss` es **bytes** en macOS (15 335 424 para un
   `python3`), y el script divide por 1024² y escribe «GB». Un `print(1)` aparece como `peakRSS=14.39 GB`; son ≈ 14 **MB**.
   En Linux (KB) es correcto. Los picos de R1 (`build_profile_clean.tsv`) vienen de Linux.
6. **`export_snf_sparse.py` no lee `SNFCert/Data/Snf.lean`.** Comprobado: `ValueError … 'Int.negSucc'`. Usa
   `certs/snf_certificates.txt` (da el mismo contenido salvo la cabecera).
7. **`audit_reparse.py` no lee los ficheros `--ctor`.** Comprobado (§6.6).
8. **`export_lean.py` tiene dos modos.** Comprobado: por defecto escribe la parte A (42 líneas más en `P2R3N3L2`); el
   fichero committed es el de `--no-certA`. Un `git status` sucio tras `export_lean.py 2 3 3 2` **no** es un error de datos:
   vuelve a ejecutar con `--no-certA`.
9. **`SNFCert/Modular/Data/P2R3N3L2.lean` no está importado por la raíz.** `SNFCert/Modular/All.lean` solo importa
   `P2R2N2L2` y `P3R2N2L3`. Comprobado leyendo `All.lean`.
10. **`trace_distinguish.py` no admite cualquier `(p,r,n,l)`.** Comprobado: `3 2 2 3` → `IndexError`. Usa los tres casos
    del fichero de datos: `3 2 3 3`, `3 3 4 3`, `2 3 3 2`.
11. **Ficheros `.pyc` versionados.** `git ls-files | grep pycache` lista 5 ficheros (`scripts/__pycache__/audit_bc_py.cpython-313.pyc`,
    `export_snf.cpython-313.pyc`, y tres en `experiments/R5/__pycache__/`), aunque `.gitignore` tiene `__pycache__/`. Son
    basura de las PRs C1, C8 y R5. Para quitarlos del índice (**no lo hice**): `git rm --cached` de esos cinco ficheros.
12. **Los 48 logs de R1 están vacíos.** Comprobado: `find docs/reports/R1_data/logs -empty` → 48. No hay nada que leer.
13. **`scripts/r2` no es ejecutable tal cual.** Usa rutas `/home/user/burnside-snf-lean/…` y `/tmp/claude-0/…` y necesita
    `gap` (no instalado). Comprobado leyendo los scripts.
14. **Dos builds de Lean a la vez pueden tirar la máquina.** `NOTES.md` (OOM en la auditoría C5) y `CLAUDE.md`
    («never run two builds at once there: OOM»). Comprueba con `ps aux | grep lean` antes de lanzar uno.
15. **`vendor/` no existe.** Está en `.gitignore`. Los scripts que aluden a `vendor/groups` (la auditoría de R6 en su
    docstring) no lo leen: los valores están fijados en el test (verificado con `grep open(`).
16. **`~/Groups` es de solo lectura.** Julia lo `include`a. Si lo ensucias, el `git -C ~/Groups status` sale distinto de vacío.
    Comprobado al final de mi sesión: limpio, `HEAD = 055d1b5`.
