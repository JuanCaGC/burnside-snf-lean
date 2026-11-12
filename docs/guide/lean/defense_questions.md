# Preguntas de defensa sobre la parte Lean (con respuesta corta y puntero)

> Guía en español. Cada respuesta fue contrastada con el código (`archivo:línea`, rama `claude/fervent-edison-6xfg1x`). Si no pude verificar algo, está marcado `NO VERIFICADO`.
> Páginas relacionadas: [README](README.md) · [trust_map](trust_map.md) · [a](a_core.md) · [b](b_certificates.md) · [c](c_bc_definition.md) · [d](d_roadmap.md) · [e](e_modular.md) · [f](f_audit_tests_spikes.md).
> Consejo: las preguntas 1–14 son las que casi seguro caen; las 15–30 muestran que entiendes los límites; 31–36 son de contexto.

---

## A. Teoría central (Teoremas 1, 2 y solidez)

**1. ¿Qué dice exactamente el Teorema 1 y dónde está?**
Si `U * A * V = D`, `U`, `V` unimodulares y `D` diagonal rectangular, entonces `Coker A ≃+ Π j, ZMod (diagEntry D j).natAbs`. `SNFCert.coker_equiv_pi_zmod`, `Core.lean:157` (versión con término: `cokerEquivPiZMod`, `Core.lean:142`). No hace falta la cadena de divisibilidad.

**2. Esquema de la prueba, sin mirar el código.**
(a) `U` unimodular no cambia el span de filas (`rowSpan_mul_left`, `Core.lean:57`); (b) `rowSpan (B*Q) = (rowSpan B).map (·ᵥ* Q)` (`:69`); (c) `x ↦ x ᵥ* V` es automorfismo de `ℤⁿ` (`vecMulEquiv`, `:80`), así que transporta `Coker A` a `ℤⁿ/rowSpan D`; (d) `rowSpan D = Π_j (d_j)` (`rowSpan_diag`, `:112`); (e) `quotientPi` + `Int.quotientSpanEquivZMod`.

**3. ¿Qué es `Coker A` y por qué filas y no columnas?**
`rowSpan A = range (x ↦ x ᵥ* A)`, `Coker A = (Fin n → ℤ) ⧸ rowSpan A` (`Core.lean:26,30`): `n` generadores, una relación por fila. En Julia es `coker(Aᵀ)`; en Lean no hay transposición (`Core.lean:5-8`). `NegativeTests.lean:259-293` prueba semánticamente la orientación (`[[2,3]]` da rango libre 1; `[[2],[3]]` da el grupo trivial).

**4. ¿Y si la matriz no es cuadrada (`m ≠ n`)?**
`IsDiagRect` es "rectangular" (`Core.lean:35`) y `diagEntry` rellena con `0` si `j ≥ m` (`:44`): un generador sin fila es libre. `vecMul_diag` (`:94`) es el único sitio donde `m ≠ n` importa. Casos probados: `m=0<n` (`c02`), `n=0<m` (`c20`), `1×3` (`c13`), `2×1` (`c21`) en `NegativeTests.lean` §5.

**5. ¿Por qué `ZMod 0`?**
`ZMod 0 = ℤ` en Mathlib; así una entrada diagonal `0` da automáticamente un factor `ℤ`. En el Teorema 2 los ceros se separan (`freeRank`, `Core.lean:48`) y se usa `zmodZeroEquiv` (`Torsion.lean:47`).

**6. ¿`torsionInvariants` son los factores invariantes de Smith?**
Solo si `D` cumple la cadena de divisibilidad. `check` no la exige (hallazgo C5-F5); `checkSmith` (`Checker.lean:68`) sí. Contraejemplo: `diag(2,3)` da `[2,3]`, no `[6]` (`NegativeTests.lean`, `cNoChain`, `§6`). Para la *iso* de grupos es irrelevante.

**7. ¿Por qué se certifica la unimodularidad con `U * Uinv = 1` y no con `det U = ±1`?**
`Matrix.det` es una suma de Leibniz: ni 7×7 se evalúa en el kernel (`Spike/Experiments/TestDetS3.lean`, `NOTES.md` "Design findings"). Una inversa derecha entera basta: `Matrix.isUnit_det_of_right_inverse` (`Checker.lean:77-82`).

**8. ¿Qué hace `Certificate.check` y qué garantiza `Certificate.sound`?**
`check` = `U*A*V = D ∧ U*Uinv = 1 ∧ V*Vinv = 1 ∧ IsDiagRect D` (`Checker.lean:57`; equivalencia exacta probada en `NegativeTests.check_eq_true_iff`, `:58`). `sound` (`:91`): `check = true → Nonempty (Coker A ≃+ ℤ^freeRank × Π ℤ/…)`.

**9. ¿Qué es `toMat` y por qué es "confiable"?**
`toMat m n L i j = (L.getD i []).getD j 0` (`Checker.lean:22`): interpreta la lista de listas. Si el dato está mal formado trunca/rellena con `0` en silencio, por eso existe `WF` (`:26`) y se prueba para los datos reales (`S3_wf`, …). Su spec es `toMat_apply` (`:30`).

**10. ¿Cuál es la diferencia entre `decide`, `decide +kernel` y `native_decide`? ¿Cuál usas y por qué?**
`decide +kernel` evalúa la proposición decidible con el kernel y **no añade axiomas**; `decide` (elaborador) falla por recursión/heartbeats en datos grandes; `native_decide` compila y añade `Lean.ofReduceBool` (confía en el compilador). Regla 1 de CLAUDE.md: solo `decide +kernel`. Único `native_decide` del repo: `Spike/Experiments/TestListsS4native.lean` (no está en el build).

**11. ¿Qué axiomas usan tus teoremas finales y cómo lo compruebas?**
Solo `propext`, `Classical.choice`, `Quot.sound`. `SNFCert/Axioms.lean`, junto con `ci/AxiomsExtra.lean` y los comandos de los demás módulos, imprime `#print axioms` de los teoremas principales; listado de R1 en `docs/reports/R1_data/axioms_after_step6.txt`. En aquel listado histórico, cuatro teoremas daban solo `[propext]` (`S4cert_corrupt_check`, `S6cert_corrupt_check`, `Stage.{C2xS3,S4}.symbols_eq`).

---

## B. Certificados y checker disperso

**12. ¿Por qué un checker disperso? ¿Qué es el árbol de Braun?**
Las matrices tienen 0,8–15 % de entradas no nulas (`CLAUDE.md`); el kernel no comparte trabajo en `Matrix` densa (S₄ ≈ 34 s, C₂×S₃ ≈ 57 s; disperso S₄ ≈ 0,4 s, S₆ ≈ 12 s según NOTES). `RowTree` (`Sparse/Defs.lean:90`) da acceso a la fila `l` en `O(log)` pasos (recorrer una lista cuesta `l` pasos de kernel); `RowTree.get_ofList` (`Soundness.lean:119`) prueba que equivale a `Y.getD l []`.

**13. ¿Qué prueba `toMat_mulS` y por qué importa?**
`toMat m n (mulS X Y) = toMat m k X * toMat k n Y` si las columnas de `X` son `< k` (`Soundness.lean:157`). Es lo que convierte la igualdad de **listas** `mulS U A = T` (computada por el kernel) en igualdad de **matrices** de Mathlib. Se apoya en `val_addRowF` (`:40`): la mezcla preserva el significado para cualquier fuel.

**14. ¿Se usa `SparseMat.WF` en la prueba de solidez?**
Solo `WF_col_lt` (columnas `< n`; `Soundness.lean:235`). El orden estricto, valores no nulos y `d.length = min m n` son comprobaciones extra para poder comparar listas (C1 §5.4). `checkShape` (`:325`) las ejecuta de todos modos.

**15. ¿Cómo sabes que el checker no es trivialmente verdadero?**
`NegativeTests.lean`: corrompes una entrada a la vez de `A`, `U`, `V`, `D`, `Uinv`, `Vinv` y el kernel prueba `check = false` (`mut*_rejected`, `:99-105`), indicando qué conjunto falla (`mut*_which`). En el checker disperso: `S4cert_corrupt_check`… `S6cert_corrupt_check` (`SparseInstances.lean:225-242`). Son *tests*: la corrección general es `sound`.

**16. ¿Cómo se prueban hoy `S3_group`, `S4_group`, `C2S3_group` si antes costaban minutos?**
Desde los certificados dispersos: `S3_check := Sparse.check_of_dense Sparse.S3scert Sparse.S3_sparse_check … S3_dense_eq…` (`Instances.lean:130`). `check_of_dense` es `Sparse/Bridge.lean:39`; `S3_dense_eq` (`Instances.lean:119`) es una igualdad estructural de listas. R1: 115 s → ≈16 s (`Instances`), 177 s → ≈19 s (`InstancesC2S3`). **Los enunciados no cambiaron.**

**17. ¿`S3_group : Nonempty (Coker (toMat 10 7 Data.S3.A) ≃+ ZMod 2)` dice que `BC_2(S_3) = ℤ/2`?**
**No.** Dice que el grupo presentado por *esa matriz* es `ℤ/2`. Que la matriz sea la de `BC_2(S_3)` viene de Julia (brecha J en [trust_map](trust_map.md)). Es el hallazgo C5-F1 y la motivación de la tarea C2.

**18. ¿Qué pasa si el exportador o Julia escriben un número mal?**
`decide +kernel` no cierra y el teorema no se prueba: nunca se prueba algo falso (C1 §5.1). Un caso real: la primera corrida de C₂×S₃ usó los generadores incorrectos y calculó `BC_2(S_6)`; lo atrapó una aserción en Julia contra el valor del paper, **no** Lean (`NOTES.md`).

---

## C. El modelo ejecutable de `BC_n(G)` en Lean

**19. ¿Cómo entra el grupo `G` de Mathlib al modelo?**
Solo mediante `GroupEnum G` (`BC/Group.lean:63`): una lista `els` que contiene cada elemento exactamente una vez (`nodup`, `complete`). Se extrae la tabla de multiplicar `E.tab` (`:74`) y `GroupEnum.tab_spec` (`:185`) **prueba** que `els[mul i j] = els[i] * els[j]`. Todo lo demás (subgrupos, caracteres, símbolos) es código sobre índices.

**20. ¿Qué es un símbolo y dónde se define?**
`structure Sym` con `H Y : List ℕ` (subgrupos como listas ordenadas de índices) y `β : List Chr` (multiconjunto ordenado de caracteres) — `BC/Model.lean:23`. `GTab.symbols` (`:76`) lista `H ≠ 1` abeliano, `Y` con `H ≤ Y ≤ Z_G(H)`, `β` de 1..n caracteres no triviales que generan `H^∨`.

**21. ¿Cómo se representa un carácter?**
Como lista de valores en `[0,D)` (`Chr := List ℕ`, `Char.lean:17`), `D` = exponente de `G` (`Group.lean:105`), en el orden de la lista ordenada `H`; `isHom` (`Char.lean:76`) verifica aditividad mod `D`. Es la desviación 1 de C2 (valores `ℕ` mod `D`, no `ZMod D`).

**22. ¿Por qué la relación (C) se impone para todo `g ∈ G` y no solo para generadores?**
Decisión D2 de la especificación: fidelidad al paper; Julia usa generadores y por eso sus conteos de filas difieren (4, 18, 10, …) — C2, desviación 3. `relC` (`Model.lean:89`) recorre `T.elems`.

**23. ¿Qué es el término `Θ₂` y por qué es el punto débil?**
En (B2), si `b_i ≠ b_j` y *ningún* `b_k ∈ ⟨δ⟩` (`δ = b_i − b_j`), se resta además `(H̄, Y, β|_{H̄})` con `H̄ = ker δ` (`relB2`, `Model.lean:113-135`; declarativo `declB2b`, `Declarative.lean:119`). Hallazgo C8-F1: casi ningún caso del cuadro de la especificación lo ve; solo C₂×S₃ n=2, C₃×C₃ n=2, C₂×C₄ n=2, y los dos últimos sin oráculo de Julia. `scripts/theta_check.jl` validó el signo contra Teorema 5.2.

**24. ¿Cómo se relaciona la condición lateral del código con la del paper?**
El código decide "algún `b_k ∈ ⟨δ⟩`" con `charSpan` (fuel `|H|`); el paper dice "`β|_{ker δ}` tiene una entrada cero". **`side_condition_iff`** (`SymbolFacts.lean:423`) las prueba equivalentes para **todo** símbolo de **todo** `GroupEnum`; se apoya en `mem_charSpan_iff` (`SideCondition.lean:436`) y `zmod_graph` (`:58`). Reemplaza las pruebas por kernel de C2/C8.

**25. ¿Por qué es inocua la limpieza `dropTrivialRows`?**
`rowLattice_dropTrivialRows` (`PresentedLattice.lean:184`): para *cualquier* lista de filas, normalizar, quitar filas vacías y repetidas no cambia el retículo generado, luego tampoco el grupo (`BCModel.equivRaw`, `Clean.lean:41`). Así la limpieza no es parte de la definición.

**26. ¿Qué es `declRels` y qué te da frente a `relationRows`?**
La misma lista de relaciones escrita como conjuntos con cuantificadores sobre `FreeSym := Sym →₀ ℤ` (`Declarative.lean:28,127`). `lattice_decl` (`:363`) y `BCModel.equivDecl` (`:374`): el grupo es `ℤ^{#símbolos}/⟨declRels⟩`. Se lee como el spec (`for every symbol, every g: s − s^g`, …). No elimina la lista de símbolos de la base de confianza.

**27. ¿Qué NO está probado de la definición? (pregunta clásica)**
La identificación humana de las definiciones con el artículo sigue pendiente: convención arXiv v1 (dic. 2021), `H ≠ 1`, `n ≥ 1`; `n = 0` y el sector trivial de 2024 quedan fuera de alcance. La completitud de subgrupos (`subgroups_complete`) y caracteres (`toCircle_surjective`, `chars_bridge`) ya está probada; `bridge_general` ensambla el puente a la definición abstracta, y `BCModel_enum_independent` prueba independencia de la enumeración **como grupo**, no de la matriz o del certificado. Fuente actual: `docs/STATUS.md` §§3–4.

**28. ¿Cómo se prueba `BC2_S4` si el kernel no puede evaluar todo el modelo de una vez?**
Por etapas (`BC/Stage.lean`): para cada etapa un teorema `computation(literal) = literal` por `decide +kernel` (`tab_eq`, `reps_eq`, `nw*_eq`, `step1/2/3`, `symbols_eq`, `chunks_eq`, `dd*_eq`, `rows_eq`) encadenados con lemas pegamento (`subgroups_stage`, `symbols_stage`, `relationRows_stage`, `Stage.lean:49,91,160`); las `*_eq` de re-expresión son `rfl`. Luego `rowsAgree rowsL A` (`RowAgree.lean:36`) y el certificado disperso. Los literales los escribe `StageGen.lean` (no confiable). `BC2S4.lean:28-79`.

**29. ¿Qué es el "agujero `colOf`"?**
`colOf syms s = syms.idxOf s` (`Model.lean:81`) devuelve `#symbols` si `s` no es símbolo y `relMatrix` ignora esa columna, perdiendo en silencio el término (C8-F2). Nunca se activó (`rowsInRangeOK`, `Tests.lean:41`; `chunks_inRange`), pero no está excluido por teorema.

---

## D. Hoja de ruta y resultados derivados

**30. ¿Qué dice `Thm52Cross` y qué no?**
Para S₃, S₄, C₂×S₃ (n=2): `Coker (matriz de Julia) ≃+ BCModel 2 E` (`Thm52Cross.lean:41,48,55`), componiendo `*_sparse_group` con `BC2_*`⁻¹. **No** dice que sea el isomorfismo inducido por `Ψ`, ni prueba el Teorema 5.2, ni vale para otros `G`, `n` (docstring `Thm52Cross.lean:21-27`). `SNFCert/Thm52CrossMore.lean` añade `thm52_A5_iso_BCModel`, `thm52_D5_iso_BCModel`, `thm52_D7_iso_BCModel`; en D₅/D₇ el modelo se construye desde tablas de `data/crossmore/`.

**31. ¿Qué prueba `PsiS3`?**
Un isomorfismo **explícito** `Coker A2 ≃+ BCModel 2 s3E` dado por `x ↦ x * Q`. `SNFCert.Roadmap.cokerEquivOfCert` (`PresentedIso.lean:46`) lo construye a partir de 6 matrices y 4 ecuaciones (`A₁Q = P₁A₂`, `A₂R = P₂A₁`, `RQ = 1 + MA₂`, `QR = 1 + NA₁`), verificadas por kernel (`PsiS3.lean:44-47`). Datos de `scripts/r4_psi_s3.py` (no confiable). No prueba que `Q` sea `Ψ` en general.

**32. ¿Por qué hace falta `Mobius.lean` si Mathlib ya tiene `IncidenceAlgebra.mu`?**
Mathlib tiene la función `mu` y la inversión **solo con top o bottom**; el poset de abelianos `𝓗` no tiene top (p. ej. S₃). Aquí: `phi_psi`/`psi_phi` para cualquier poset finito (`Mobius.lean:76,88`), Weisner dual (`:164`), **Lema 2.1 del paper** (`lemma_2_1`, `:189`; y la forma de la prueba del Teorema 5.2, `lemma_2_1'`, `:199`) y `mu_map` (`:218`). Compilado por mí: depende solo de los tres axiomas estándar (ver README, "Verificación realizada").

**33. ¿Qué prueba y qué no `Modular/*`?**
Prueba la solidez de formatos de certificado: acción bien definida (`actionEquiv`, `Action.lean:77`), reducción mod `ℓ` explícita (`reductionEquiv`, `Reduction.lean:53`), cadenas de submódulos (`chainSub_invariant`, `Chain.lean:52`) y el criterio de Norton sobre cualquier cuerpo (`norton`, `Norton.lean:50`). **No** prueba que `R` sea `B_n(𝔽_p^r)` (modelo Python) ni conecta Norton con datos de matrices; `P2R3N3L2.lean` ni siquiera está en el build.

**34. ¿Qué está probado del Teorema 5.2 y qué falta?**
`theorem52` (`Roadmap/Thm52Conj.lean`) prueba el **Teorema 5.2 (BC ≅ BC′)**, con los mapas inducidos por `Psi`/`Phi`. `BCprime_decomp` prueba la forma débil de (5.2); faltan el **Lema 5.1 y la forma fuerte de (5.2)**. S₃, S₄, C₂×S₃ y A₅ están probados desde el modelo y transferidos a la definición abstracta (`BC2_S3_abstract_general`, `BC2_S4_abstract`, `BC2_C2S3_abstract`, `BC2_A5_abstract`). S₅ y S₆ siguen siendo solo certificados de la matriz de Julia.

---

## E. Contexto del proyecto

**35. ¿Qué partes son tuyas y cuáles asistidas por IA?**
Los **enunciados** (definiciones, teoremas, formato de certificados) son tuyos; las pruebas y la automatización son asistidas por IA y están registradas en `NOTES.md` ("AI-assisted parts") y en los informes. Debes poder explicar cada prueba antes de citarla como propia (regla del curso, `CLAUDE.md`).

**36. ¿Cuánto tarda el build y cuánta memoria necesita?**
R1 (medido): build limpio paralelo ≈ 235 s dentro de un cgroup de 8 GB (pico privado 3,95 GB); módulo más caro `BC.Stage.S4` ≈ 136 s de pared (4 núcleos). Antes de R1, `Instances`/`InstancesC2S3` necesitaban 5–8 GB privados y mataban builds paralelos. Tabla por archivo en el [README](README.md).

---

### Preguntas "trampa" a tener preparadas
* *«Muéstrame dónde Lean sabe que `Data.S4.A` es la matriz de `BC_2(S_4)`.»* En ningún sitio para la matriz de Julia; para `BC_2(S_4)` hay dos objetos distintos: la matriz de Julia (54×32) y `BCModel 2 s4E` (542×107), y solo `thm52_S4_iso_BCModel` los relaciona (isomorfismo abstracto).
* *«¿Podría haber un error en `Model.lean` que ningún test detecte?»* Sí, por ejemplo en `Θ₂` o en el orden de las posiciones; las tres implementaciones independientes (Julia, Python C8, Lean) coinciden, pero ninguna se comparó con el paper por un programa — eso es tu lectura (C8 §8).
* *«¿Por qué confías en los literales de `Stage/S4Parts/Lits.lean` (7494 líneas)?»* No confío: cada `computation = literal` lo verifica el kernel; un literal falso haría fallar el `decide +kernel`.
