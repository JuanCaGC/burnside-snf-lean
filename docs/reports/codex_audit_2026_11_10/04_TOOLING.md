# Confianza, parsers, validación e infraestructura

Prioridades: alta = afecta una garantía publicada o puede producir un resultado matemático falso; media = entrada válida rechazada, dominio no validado o diagnóstico engañoso; baja = ergonomía. Son hallazgos de auditoría, sin correcciones de producción.

## T1 — Alta: el gate oficial no cubre todas las dependencias

`SNFCert.lean:69` importa `SNFCert.Cert.TestTarget`. En `TestTarget.lean:233–235`, el fixture `RmSorry` usa explícitamente `sorryAx` bajo `warn.sorry false`. Es deliberado: prueba que el comando rechaza targets contaminados. Sin embargo, la declaración permanece en el entorno importado por la raíz y contradice la política literal de no tener esa dependencia en módulos alcanzables.

El [escáner nuevo](probes/all_project_axioms.lean) usa `Lean.collectAxioms` sobre **todas las declaraciones de módulos SNFCert importadas**, incluidas privadas y generadas. Resultado: 9128 declaraciones, 1 infracción: `RmSorry`. Las otras 9127 no dependen de axiomas fuera de `propext`, `Classical.choice`, `Quot.sound`. [Log completo](evidence/all_project_axioms.log). El escáner termina con error intencional al encontrarla.

No se encontró contaminación de los teoremas finales ni una prueba falsa del checker. El problema es la importación de un fixture negativo en el agregado y una afirmación de cobertura demasiado amplia. Corrección recomendada: separar tests negativos en una biblioteca de pruebas no importada por producción y auditar el cierre de importaciones de las bibliotecas públicas. Mantener el test negativo.

Además, `scripts/axioms_gate.py:14,32` analiza cada línea con una expresión que exige cerrar `]` en esa misma línea. Lean puede partir listas de axiomas, como ocurre realmente en `math_bridge_probe.log`. Una entrada con una declaración buena y otra lista multilínea que contiene `sorryAx` sale con código 0 si alcanza el mínimo mediante las buenas. [Reproducción](evidence/axioms_gate_multiline.log). Esto demuestra un punto ciego del parser, no una dependencia oculta adicional en los resultados: el escáner directo la habría encontrado. Preferir salida estructurada/directa de Lean y fallo ante registros incompletos.

## T2 — Media: dimensión `0×n` correcta rechazada

`SNFCert/Cert/Cmd.lean:330` usa `t.nE.nat?` y, si no es un numeral literal, asume 0. Pero el paso previo sí evalúa la dimensión con `kNat`. Para `def auditColumns := 2`, un target `Matrix (Fin 0) (Fin auditColumns) ℤ` se diagnostica como 0×0 y se rechaza ante el certificado correcto 0×2.

El [probe](probes/tooling_empty_target.lean) verifica que el numeral literal funciona y `precheck false` también, con axiomas estándar. [Log](evidence/tooling_empty_target.log). Reutilizar las dimensiones evaluadas en `Target` o abstenerse de rechazar cuando no se conozcan; el kernel ya comprueba el resultado. No es un fallo de soundness.

## T3 — Media: certificado modular acepta módulo no simple fuera del dominio primo

`scripts/modcert/cert_b.py:57–116` no comprueba primalidad de p ni de ℓ y da por irreducibles los bloques de dimensión 1. El archivo [tooling_composite_l.cert](probes/tooling_composite_l.cert), con `p=2,r=n=1,ℓ=4`, es aceptado con `factor_dims=[1]`. Pero el módulo regular ℤ/4 contiene el submódulo propio no nulo 2ℤ/4: ese factor no es simple. [Evidencia](evidence/tooling_composite_l.txt), repetido por el agente principal.

La API se describe sobre cuerpos primos; la entrada viola esa precondición matemática pero no es rechazada. Validar p y ℓ antes de construir matrices. No extrapolar este fallo a las instancias primas ya comprobadas ni a los lemas Lean que exigen un cuerpo. Otra mejora: sustituir `assert` por errores explícitos en las fronteras públicas si el verificador se debe usar bajo `python -O`, que deshabilita asserts; los comandos auditados se ejecutaron sin `-O`.

## T4 — Media: memoria RSS reportada 1024 veces mayor en macOS

`scripts/memtime.py:13` y `scripts/profile_build.py:35` dividen `ru_maxrss` por 1024² suponiendo KiB. Darwin devuelve bytes. Un hijo que reserva 32 MiB reportó `48660480` bytes; el script imprimió **46.44 GB**, cuando son aproximadamente 46.4 MiB. [Salida](evidence/tooling_memory_units.txt).

Dividir por 1024³ en Darwin y por 1024² en Linux para GiB; etiquetar GiB, no GB. Aclarar que `RUSAGE_CHILDREN` no representa necesariamente la suma simultánea de memoria de un árbol de procesos. No convertir automáticamente antiguos números cloud/Linux: allí la unidad asumida puede ser correcta.

## T5 — Media: reintroducir `CERT 1` en el oracle produce texto ilegible

`scripts/julia/snf_oracle.jl` anuncia entrada con o sin versión, pero toma `lines[1]` como título. Con una entrada versionada emite primera línea `CERT 1` y segunda `CERT 1; Oscar …`, en lugar de `<nombre> n=<k>; …`. El parser Lean rechaza esa segunda línea. [Salida de Julia](evidence/tooling_refeed_julia.log), [certificado producido](evidence/tooling_refeed.cert), [rechazo Lean](evidence/tooling_refeed.log), [probe](probes/tooling_refeed.lean).

Reconocer y saltar la versión antes del título; preservar el identificador y n. El camino normal de `bc_auto` que entrega un título sin versión no queda refutado por este caso.

## Verificaciones positivas y límites

Los gates de datos verifican cambios de contenido, reconstrucción y consumidor downstream; pasaron. El productor Julia/Python sigue siendo no confiado: las identidades y la igualdad con un target se revisan dentro de Lean. Los certificados densos/dispersos sí rechazan matrices alteradas y targets con axiomas indebidos en los casos probados.

No se hizo un análisis de seguridad de una máquina comprometida ni del binario Lean. Se revisó el límite matemático productor→certificado→kernel. Los fixtures de esta auditoría que deben fallar están fuera de las bibliotecas de producción y no deben importarse en `SNFCert.lean`.
