# D1 — paquete de revisión de los enunciados `REVIEW:` (nota de método y límites)

Rama `claude/d1-packet-4ac63c`. Solo documentación (IA, Claude): no se editó Lean, no se corrió `lake build`, no se corrió Lean en absoluto. Entregable: [`docs/guide/research/review_packet.md`](../guide/research/review_packet.md) (español, para Juan Camilo). Comprobador: `python3 scripts/review_packet_check.py`.

## Qué se hizo
1. **Inventario.** `grep -rn --include='*.lean' 'REVIEW' SNFCert` da **134 líneas** (MEDIDO, `master` `103a96d`) en **133** docstrings/comentarios distintos (`SNFCert/Lib/BCCert.lean` tiene dos líneas en la misma docstring: 274 y 281). `grep -i review` no encuentra otras formas; no hay hits fuera de `.lean`. Cada docstring recibió un id `R001…R133` (orden alfabético de archivo, luego línea).
2. **Lectura.** Por cada entrada leí la docstring y la declaración que la sigue (script de extracción desechable en el scratchpad), y para los bloques de `BC/Model.lean`, `BC/Char.lean`, `BC/Group.lean`, `BC/Declarative.lean`, `Roadmap/Thm52{Sym,Rel,Conj}.lean`, `RelBridgeOrd.lean`, `RelBridgeB2b.lean` (inicio), `RelBridgeTheta.lean` (`theta_row_eq`), `BridgeGeneral.lean` también el código/prueba circundante. Las entradas del puente y de la parte modular se anotaron a partir de la docstring y la firma, no de las pruebas.
3. **Paper.** (4.1)/(4.2)/(C)/(V)/(O) se leyeron en el PDF de arXiv (`arxiv.org/pdf/2112.12801`, pp. 4–6, descargado con WebFetch y leído con el lector de PDF); §5–§6 se citan desde `docs/paper_notes/02_el_paper.md` (no re-leídos).
4. **Entregable.** Recuento y reproducción (§1), orden de lectura con 15 bloques M1–M15 y tiempos (§2), sección dedicada (4.2) vs `relB2` con las tres posibles fuentes de desajuste (§3), entradas completas M1–M15 + apéndice de declaraciones sin etiqueta que también se confían (§4), el resto por archivo (§5), preguntas para autores/profesor (§6), índice de cobertura (§7), límites (§8).
5. El documento se generó con un script de usar y tirar (recuentos, enlaces, tablas) a partir de `grep` más anotaciones **escritas a mano** (enunciado en matemáticas, fuente, qué comprobar). Solo se conserva `scripts/review_packet_check.py`.

## Resultados que merecen atención (observaciones, no veredictos)
* Dos hits reales de `REVIEW` son comentarios de módulo que solo mencionan la palabra (R048, R078) y uno dice lo contrario (R089, `Mobius.lean:30`); 3 más son docstrings de comandos (`#snf_cert`, `#bc_auto`, `#bc_cert`). 33 de las 133 docstrings son de la parte modular (9) o de comandos/certificados (24), menos críticas para `BC_n(G)`.
* **Comentario inexacto conocido** (no corregido, no tocamos Lean): la docstring de `symbols` (`BC/Model.lean:70`) dice `H != [1]` pero el código filtra `H != [T.one]` (ya listado como C8 F4).
* Para `relB2` ↔ (4.2): tres puntos de lectura (`δ` frente a `δ⁻¹`; orden de posiciones `i<j` frente al paper; condición «algún `b_k ∈ ⟨δ⟩`» y signo de `Θ₂`). Ejemplos a mano en §3.5 (`ℤ/3×ℤ/3` para el signo de `δ`, Klein para `Θ₂`; el grupo de Klein **no** distingue `δ` de `δ⁻¹`).
* Tres declaraciones críticas **no llevan** etiqueta `REVIEW` y no entran en el 100 % del grep: `Certificate.sound`, `symbolsEquiv`, `theta_b2_pos/neg` (y otras; ver el apéndice A del paquete).

## Límites (honestidad)
* No es una verificación matemática ni afirma que ningún enunciado sea correcto; mi paráfrasis puede contener errores.
* Tiempos de lectura: estimaciones mías sin medir.
* Números de línea de `master` `103a96d`; si el código se mueve, el comprobador lo detecta (solo comprueba que las líneas listadas siguen conteniendo `REVIEW` y que todas las líneas con `REVIEW` están en el índice; no valida el contenido de las anotaciones).
* El apéndice A (declaraciones sin etiqueta) puede estar incompleto.
