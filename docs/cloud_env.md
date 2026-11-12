# Entorno en la nube para las sesiones de Lean (pasos manuales)

Las sesiones en la nube clonan el repo desde GitHub y corren en un contenedor Linux. Para Lean+Mathlib necesitan
(1) acceso al repo, (2) acceso de red a los servidores de Lean/Mathlib, (3) instalar `elan`.

## 1. Repo en GitHub
El repo debe existir en GitHub (privado está bien) y la app/cuenta de Claude Code web debe tener permiso sobre él
(claude.ai/code → configuración de GitHub → dar acceso al repo `JuanCaGC/burnside-snf-lean`).

## 2. Entorno (claude.ai/code → Environments → New / editar el default)
* **Acceso de red**: lo más simple es "Full/Unrestricted" mientras dure esta tanda. Si prefieres lista de dominios,
  permite al menos:
  `github.com`, `raw.githubusercontent.com`, `objects.githubusercontent.com`, `codeload.github.com`,
  `releases.lean-lang.org`, `cache.mathlib.org`, `lakecache.blob.core.windows.net`, `reservoir.lean-lang.org`,
  `pypi.org`, `files.pythonhosted.org`.
  (No he podido comprobar desde aquí qué dominios exactos usa la caché de Mathlib en Linux; si el bootstrap falla en
  `lake exe cache get`, el mensaje de error dice qué host está bloqueado — añádelo.)
* **Script de preparación (setup script)**, opcional pero acelera: pega el contenido de `scripts/cloud_bootstrap.sh`
  sin la línea `cd` y ejecutándolo desde la raíz del repo. El propio repo trae `scripts/cloud_bootstrap.sh`;
  `CLAUDE.md` lo documenta como bootstrap idempotente. El estado actual está en [STATUS.md](STATUS.md).

## 3. Comprobación rápida
Desde la raíz del repo, comprueba que `bash scripts/cloud_bootstrap.sh` termine con
`bootstrap OK: Lean (version 4.35.0 …)`. Si falla, detén la sesión desde la app (no gastes créditos) y arregla la red.
