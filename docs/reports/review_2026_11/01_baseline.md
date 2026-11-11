# 01 — Línea base: CI completo y axiomas (10 nov 2026)

Árbol: `master` = `96bc293`. Comando: `bash scripts/ci.sh` (Mac, 24 GB, caché de `lake` caliente).
Registro completo: se ejecutó en el scratch de la sesión; el resumen literal es este:

```
PASS  lake build (6s)                      <- caché caliente: NO mide una compilación en frío
PASS  forbidden tokens (1s)
PASS  axioms gate (64s)
PASS  python suites (16s)
PASS  layer check (0s)
PASS  data-file deps (static) (0s)
PASS  bc_auto producer/cache tests (32s)
PASS  target-axiom test (35s)
PASS  downstream project (57s)
PASS  downstream gate negative test (42s)
PASS  lake data-file rebuild test (186s)
CI: ALL GATES PASSED
```

## Lo que esto establece
* `lake build` termina (9246 trabajos) sin errores. Como la caché estaba caliente, esto confirma que los `.olean`
  existentes corresponden a las fuentes actuales (Lake recompila lo que cambió), no el tiempo de compilación.
* No hay `sorry`, `native_decide`, `axiom` ni `unsafe` en las fuentes Lean fuera de `Spike/` (búsqueda textual).
* **Axiomas:** 236 declaraciones auditadas; 224 dependen exactamente de `propext`, `Classical.choice`, `Quot.sound`
  y 12 de menos. Ninguna depende de otro axioma.
* Las suites de Python pasan (185 comprobaciones + 31 tests); entre ellas, «Theorem 5.2 and the direct definition
  agree in 63 of 63 cases» (comparación numérica, en Python, de las dos rutas).
* Capas: 1 violación de importación, conocida y documentada (`Roadmap.BridgeS3` → `BC.BC2S3`).
* El proyecto consumidor (`experiments/downstream`) compila y su prueba negativa falla como debe.

## Lo que NO establece
* No es una compilación en frío ni desde un clon limpio (eso lo cubre el informe de reproducibilidad anterior, no
  esta revisión).
* El gate de «forbidden tokens» es textual y excluye `Spike/`; el gate de axiomas es el que de verdad cubre los
  teoremas (ver `04_commands_trust.md` para la superficie de confianza de los comandos).

## Observaciones de higiene (gravedad baja)
* Al empezar la revisión `git status` mostraba `tests/golden/depcheck.cert` modificado; después de este CI ya no.
  El test `scripts/test_lake_data_deps.py` modifica ese archivo versionado y lo restaura al final: una ejecución
  interrumpida lo deja sucio. Mejora: que el test trabaje sobre una copia (o restaure en un `finally`).
* Hay un proceso huérfano de una sesión antigua (pid 70084, un bucle `until pgrep -f 'lean SNFCert/Roadmap/BridgeS3'`
  en el worktree `b2-s3-bridge-8bee44`) que se encuentra a sí mismo y no termina nunca. Es inofensivo; se puede
  matar con `kill 70084`.
* `docs/guide/.DS_Store` está sin versionar: añadir `.DS_Store` a `.gitignore`.
