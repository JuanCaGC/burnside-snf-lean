# Proyecto *downstream* (A4): usar la biblioteca como paquete externo

Mini proyecto Lake aparte (`lakefile.toml` propio, `lean-toolchain` igual al nuestro) que hace
`require SNFCert from "../.."` y solo importa

* `Downstream/Snf.lean`: `import SNFCert.Cert.Cmd` → comando `#snf_cert` (forma simple, `target <término>`, `dense target`)
  sobre una matriz 2×3 propia, `[[1,2,3],[4,5,6]]`, con certificado propio `Downstream/certs/mine.cert` (torsión `[3]`, rango libre 1);
* `Downstream/BC.lean`: `import SNFCert.Lib.BCCert` (→ `BCGeneric`, `GroupTab`) → `#bc_cert` sobre el grupo cíclico C₃
  con **copias** de `tests/golden/C3.{group,cert}` en `Downstream/data/`.

Nada de `SNFCertExamples/Research/Scale/Audit` se compila; Mathlib no se vuelve a descargar ni compilar.

## Receta (verificada)

1. En la raíz del repo, una vez: `lake exe cache get` (o `bash scripts/cloud_bootstrap.sh`). Esto deja `../../.lake/packages/mathlib` ya compilado.
   (En un *git worktree* sin `.lake`: `mkdir .lake && ln -s <checkout principal>/.lake/packages .lake/packages`.)
2. `lakefile.toml` del downstream:
   * `[[require]] name = "SNFCert", path = "../.."` — dependencia por ruta;
   * **`packagesDir = "../../.lake/packages"`** — es la clave: las dependencias transitivas (Mathlib, Batteries, …) se resuelven
     en el directorio de paquetes del repo padre, que ya está compilado, en lugar de clonarse en `downstream/.lake/packages`
     (mismo truco que `docbuild/lakefile.toml`). Los `rev` de `lake-manifest.json` coinciden con los del padre (comprobado: `mathlib 56a0058…`).
   * `defaultTargets = ["Downstream"]`: se construye solo lo que los módulos de `Downstream` importan (Lake compila por demanda, no hay que
     construir las `lean_lib` del padre completas).
3. `cd experiments/downstream && lake update` (una vez; el `lake-manifest.json` generado está versionado) y luego `lake build`.
4. `bash experiments/downstream/run.sh` borra `experiments/downstream/.lake/build`, reconstruye, comprueba que la clausura de imports solo toca
   `SNFCertCore/Pres/BC` (`closure.py --assert-light`) y que no se compiló Mathlib ni capas pesadas.

Para un usuario realmente externo (sin el repo local) el `require` sería `git "<url>" @ "<rev>"` y Lake traería Mathlib por su cuenta
(`lake exe cache get`): **NO PROBADO** aquí (sin red). Ver `docs/reports/A4_downstream.md`.

## Rutas de los certificados

`#snf_cert "ruta"` busca primero relativo al *cwd* y luego relativo al directorio del archivo `.lean`. Con `lake build` el cwd es la raíz del
proyecto Lake que se construye, por eso las rutas son `Downstream/certs/mine.cert`, también si se invoca como `lake --dir experiments/downstream build`
desde otro directorio. Con `lake env lean` desde otro cwd puede funcionar la segunda búsqueda si la ruta es relativa al archivo Lean;
las rutas usadas aquí incluyen `Downstream/` y requieren el cwd del proyecto.

CI incluye `downstream project` (`run.sh`), `downstream gate negative test` (`test_gate.sh`, consumidor
deliberadamente roto) y `lake data-file rebuild test` (`scripts/test_lake_data_deps.py` desde la raíz del repo).
Este proyecto declara sus archivos de datos con `input_file` y `needs` en su `lakefile.toml`; un consumidor
externo debe hacer lo mismo para que un cambio de datos fuerce la recompilación. Véase [STATUS.md](../../docs/STATUS.md).

## Medidas

`python3 closure.py` imprime la clausura estática de módulos `SNFCert.*` (ver el informe para la tabla).
