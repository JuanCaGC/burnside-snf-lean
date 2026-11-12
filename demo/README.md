# Demo en vivo (≈ 5 min) — progress check, 25 nov 2026

Estado de los teoremas: [docs/STATUS.md](../docs/STATUS.md). Convención: arXiv v1 (dic. 2021), `H ≠ 1`,
`n ≥ 1`; grado cero y sector trivial de 2024 fuera de alcance.

Todo se ejecuta **desde la raíz del repositorio** (las rutas `certs/…`, `tests/golden/…`, `SNFCert/Cert/testdata/…` son relativas a ella)
y necesita un `.lake` ya construido (`lake exe cache get && lake build`, una vez). **Ningún paso reconstruye nada**: cada archivo solo
importa módulos ya compilados y elabora unas pocas líneas.

```bash
bash demo/run_all.sh          # los 5 archivos, con tiempo, una línea de resumen cada uno (≈ 22 s en total)
DEMO_VERBOSE=1 bash demo/run_all.sh   # además, las primeras 8 líneas de cada salida
```

**Tiempos MEASURED** en esta máquina (MacBook Apple M4, 24 GB, macOS, `lake env lean demo/Demo1_snf_cert.lean` y los otros cuatro archivos, sesión D3, 6 nov 2026):
≈ 4–5 s por archivo con la caché de disco caliente (2 corridas seguidas de `run_all.sh` más corridas sueltas: 4,0–4,8 s por archivo; los cinco archivos tardan casi lo mismo, incluido
el Demo 5 que no calcula nada, así que casi todo parece ser cargar `Mathlib`/`SNFCert`); la **primera** corrida tras construir/clonar `.lake` tardó 39,7 s en el Demo 1 (caché de disco fría).
→ Antes de la presentación, corre `bash demo/run_all.sh` una vez para calentar la caché. Estos números **no** son los de otra máquina.

> Los Demos 1–3 contienen **rechazos deliberados**: `lean` termina con código 1 y escribe líneas `error:`. Eso es lo que se quiere mostrar
> («el verificador *rechaza* un certificado malo»). `run_all.sh` espera `exit 1` para ellos y `ok` para los Demos 4 y 5.
> `run_all.sh` solo compara el código de salida; para ver *qué* error salió, mira la salida completa (`lake env lean demo/Demo1_snf_cert.lean` (o el archivo correspondiente)).

---

## Guion de 5 minutos

### Paso 1 — `#snf_cert`: un archivo de texto se vuelve un teorema (≈ 1 min 30 s) — `demo/Demo1_snf_cert.lean`

```bash
lake env lean demo/Demo1_snf_cert.lean
```

**Salida real (MEASURED, 4,0 s con caché caliente):**

```
#snf_cert: certs/snf_certificates.txt: validated only the selected block `S_3 n=2; all 2 [H,Y] blocks`; NOT validated (never checked): [`S_4 n=2; all 11 [H,Y] blocks`]
#snf_cert: S3_demo : 10×7, free rank 0, torsion [2] (Uinv/Vinv computed by the elaborator, re-checked by the kernel)
S3_demo : Nonempty
  (Coker (Sparse.SparseMat.toMat 10 7 [[(0, Int.negSucc 0), (1, Int.ofNat 1)], …]) ≃+
    (Fin 0 → ℤ) × ((i : Fin [2].length) → ZMod ([2].get i)))
'S3_demo' depends on axioms: [propext, Classical.choice, Quot.sound]
demo/Demo1_snf_cert.lean:24:0: error: #snf_cert: SNFCert/Cert/testdata/s3_badA.txt: the certificate is not valid: U·A·V ≠ D (first difference at entry (0,0): left side has 0, right side has 1)
demo/Demo1_snf_cert.lean:27:0: error: #snf_cert: the kernel rejected the check `T·V = D` (kernel: (kernel) application type mismatch)
demo/Demo1_snf_cert.lean:30:7: error(lean.unknownIdentifier): Unknown identifier `S3_bad`
```

**Qué decir:** el certificado de S₃ viene de Julia (no confiable) como texto; el comando lo lee, construye un término de prueba y el
*kernel* de Lean comprueba `U·A·V = D` y las inversas. El teorema habla de `ℤ⁷ / rowspan A ≃ ℤ/2` y solo depende de los tres axiomas
estándar. Después, el mismo archivo con **una entrada de `A` cambiada**: (i) con las opciones por defecto una pre-comprobación
(no confiable) da un mensaje preciso; (ii) con `set_option snfCert.precheck false` no hay ayuda del elaborador y **es el kernel quien rechaza**.
Los fallos no dejan rastro: `S3_bad` no existe (el último `error` es esa comprobación, esperado).
Ojo con la primera línea: el comando dice explícitamente qué bloque validó y qué bloques **no** validó.

**Plan B:** si tarda (> 20 s), muestra la salida ya pegada arriba y di «esto lo medí en 4 s». Si falla con «unknown module» o similar,
`.lake` no está construido: `lake build SNFCert.Cert.Cmd` (≈ 1–2 min si hay caché de Mathlib).

---

### Paso 2 — `target` y `strict` (≈ 1 min) — `demo/Demo2_target.lean`

```bash
lake env lean demo/Demo2_target.lean
```

**Salida real (MEASURED, 4,4 s):**

```
#snf_cert: S3_t : 10×7, free rank 0, torsion [2] (matrix checked against the target)
'S3_t' depends on axioms: [propext, Classical.choice, Quot.sound]
demo/Demo2_target.lean:26:0: error: #snf_cert: SNFCert/Cert/testdata/target_rect_other.txt: the certificate is not for the target matrix: first differing entry (0,0): the certificate's A has 1, the target has 2
#snf_cert: D23 : 2×2, free rank 0, torsion [2, 3]
demo/Demo2_target.lean:32:0: error: #snf_cert: the kernel rejected the check `the diagonal of D is a Smith diagonal (d₀ ∣ d₁ ∣ …, all ≥ 0)` (kernel: (kernel) application type mismatch)
#snf_cert: D24s : 2×2, free rank 0, torsion [2, 4] (strict: Smith chain checked)
'D24s' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Qué decir:** sin `target`, el teorema habla de la matriz *que está en el archivo*: un productor tramposo podría darte un certificado
perfectamente válido… **de otra matriz**. Con `target <término>` el enunciado es sobre *tu* matriz y el kernel prueba «matriz del archivo = target»
entrada por entrada; aquí un certificado válido de otra matriz de 2×3 se rechaza nombrando la primera entrada distinta.
`strict` hace que el kernel compruebe también la cadena `d₀ ∣ d₁ ∣ …`: `diag(2,3)` es una diagonalización válida (por defecto se acepta) pero **no** son
los factores invariantes; `strict` la rechaza y acepta `diag(2,4)`.

**Plan B:** solo la sección 1–2 (positivo + rechazo): copia en pantalla `SNFCert/Cert/TestTarget.lean` §2, que fija esos mismos mensajes con `#guard_msgs`.

---

### Paso 3 — `#bc_cert`: desde un archivo de grupo (≈ 1 min) — `demo/Demo3_bc_cert.lean`

```bash
lake env lean demo/Demo3_bc_cert.lean
```

**Salida real (MEASURED, 4,7 s):**

```
#bc_cert: S3_demo : BC_2(S3) ≃+ ℤ^0 × Π ℤ/dᵢ with d = [2]; A is 26×11 (certificate `tests/golden/S3.cert`, block `S3 n=2; Oscar snf_with_transform of the Lean model's relation matrix`)
S3_demo : Nonempty
  (BC.BCModel 2 (S3_demo.table.enum S3_demo.isGroup) ≃+ (Fin 0 → ℤ) × ((i : Fin [2].length) → ZMod ([2].get i)))
S3_demo.isGroup : S3_demo.table.IsGroupTab
'S3_demo' depends on axioms: [propext, Classical.choice, Quot.sound]
demo/Demo3_bc_cert.lean:23:0: error: #bc_cert: the certificate's A is not the relation matrix of BC_2(G) for this group: entry (0,0) is 1 in the model's matrix and 2 in the certificate's A
demo/Demo3_bc_cert.lean:24:7: error(lean.unknownIdentifier): Unknown identifier `S3_bad`
```

**Qué decir:** aquí el *grupo* también viene de un archivo (`tests/golden/S3.group`, una tabla de Cayley). El kernel comprueba que la tabla es un grupo,
**recalcula él mismo** la matriz de relaciones del modelo `BCModel 2 G` y comprueba que es la `A` del certificado; luego `U·A·V = D`.
El resultado es `BC_2(S₃) ≃ ℤ/2` sobre el *modelo*. Con `A` manipulada se rechaza y no queda ninguna declaración.
**Qué NO muestra:** el enlace con la definición abstracta (Paso 4), ni que la tabla sea el grupo pretendido.
La fidelidad de la definición abstracta al paper sigue siendo revisión del estudiante.

**Plan B:** `SNFCert/Lib/TestBCCmd.lean` tiene las mismas líneas con sus mensajes pegados (`#guard_msgs`).

---

### Paso 4 — el puente general (≈ 1 min) — `demo/Demo4_bridge.lean`

```bash
lake env lean demo/Demo4_bridge.lean
```

**Salida real (MEASURED, 4,1 s):**

```
@bridge_general : ∀ {G : Type} [inst : Group G] [inst_1 : DecidableEq G] (E : BC.GroupEnum G) (n : ℕ),
  Nonempty (Roadmap.Thm52.FreeSym G n ⧸ Roadmap.Thm52.relBC true ≃+ BC.BCModel n E)
'SNFCert.Roadmap.BridgeGeneral.bridge_general' depends on axioms: [propext, Classical.choice, Quot.sound]
@BCModel_enum_independent : ∀ {G : Type} [inst : Group G] [inst_1 : DecidableEq G] (E E' : BC.GroupEnum G) (n : ℕ),
  Nonempty (BC.BCModel n E ≃+ BC.BCModel n E')
'SNFCert.Roadmap.BridgeGeneral.BCModel_enum_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
BC2_S3_abstract_general : Nonempty (Roadmap.Thm52.FreeSym Roadmap.BridgeS3.S3 2 ⧸ Roadmap.Thm52.relBC true ≃+ ZMod 2)
'SNFCert.Roadmap.BridgeGeneral.BC2_S3_abstract_general' depends on axioms: [propext, Classical.choice, Quot.sound]
colEquiv_phi : ∀ (j : Fin 11),
  ((Roadmap.RelBridge.colEquiv BC.s3E 2) fun₀ | Roadmap.BridgeS3.φ j => 1) = Pi.single ⟨↑j, ⋯⟩ 1
'SNFCert.Roadmap.BridgeGeneral.colEquiv_phi' depends on axioms: [propext, Classical.choice, Quot.sound]
S3_sizes : (BC.s3E.tab.symbols 2).length = 11 ∧ (BC.s3E.tab.relationRows 2).length = 26
```

**Qué decir:** `bridge_general` — para *todo* grupo finito `G` enumerado y todo `n`, el grupo **abstracto** `FreeSym G n ⧸ relBC true`
(símbolos `(H, Y, β)` con `H` subgrupo de Mathlib y `β` caracteres a valores en el círculo, relaciones (C),(V),(4.1),(4.2) con `Θ₂`) es isomorfo
como grupo abeliano al modelo ejecutable. Es un enlace modelo ↔ definición abstracta; no identifica en general las matrices de Julia con el modelo.
`BC2_S3_abstract_general` es el caso S₃: el `BC₂(S₃)` abstracto es `ℤ/2`. `colEquiv_phi` es un control de cordura (el diccionario general coincide con el de
B2 hecho a mano). Solo se imprimen enunciados y axiomas: la prueba (varios módulos de `SNFCert/Roadmap/`) ya está compilada. **Lo que hay que leer a mano** son los
enunciados con `REVIEW:` (`docs/guide/research/review_packet.md`), p. ej. que `relBC` y `Thm52.Sym` sean la definición del paper.

**Plan B:** `lake env lean SNFCert/Roadmap/BridgeGeneral.lean` (mismo contenido; termina con `#print axioms`).

---

### Paso 5 — A₅ (≈ 30 s) — `demo/Demo5_A5.lean`

```bash
lake env lean demo/Demo5_A5.lean
```

**Salida real (MEASURED, 4,1 s):**

```
BC2_A5 : Nonempty (BCModel 2 a5E ≃+ (Fin 3 → ZMod 2))
'SNFCert.BC.BC2_A5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Qué decir:** `BC₂(A₅) ≅ (ℤ/2)³` desde el modelo, con la matriz de relaciones de 2939×209. La parte pesada (datos por etapas, comprobaciones en el kernel,
≈ 800 CPU-s según R9) **no se recalcula**: el archivo importa el módulo ya construido y solo imprime. Las ≈ 4 s son (casi seguro) cargar los módulos importados.
El resultado también se transfiere a la definición abstracta en `BC2_A5_abstract` (`SNFCert/AbstractExamples.lean`),
y se cruza con la matriz de Julia en `thm52_A5_iso_BCModel` (`SNFCert/Thm52CrossMore.lean`).
**Qué NO muestra:** no se ve el cálculo; se ve el enunciado y que no usa axiomas extra. Para reconstruirlo de verdad: `lake build SNFCert.BC.BC2A5` (≈ 45 s con las etapas ya construidas; las etapas, no en vivo).

**Plan B:** `grep -n "theorem BC2_A5" -A1 SNFCert/BC/BC2A5.lean` y mostrar el enunciado en el editor.

---

## Archivos

| archivo | qué hace |
|---|---|
| `Demo1_snf_cert.lean` | `#snf_cert … block "S_3"`, `#print axioms`; luego `s3_badA.txt` rechazado (pre-check y kernel) |
| `Demo2_target.lean` | `target` positivo y negativo; `strict` (diag(2,3) rechazada, diag(2,4) aceptada) |
| `Demo3_bc_cert.lean` | `#bc_cert group tests/golden/S3.group n 2 cert tests/golden/S3.cert`; `bad_A.cert` rechazado |
| `Demo4_bridge.lean` | `#check`/`#print axioms` de `bridge_general`, `BCModel_enum_independent`, `BC2_S3_abstract_general`, `colEquiv_phi` |
| `Demo5_A5.lean` | `#check @BC2_A5`, `#print axioms BC2_A5` (sin recomputar) |
| `run_all.sh` | ejecuta los cinco con `scripts/timeit.py` y resume (una línea por archivo) |

Los archivos `demo/*.lean` no son parte de ninguna librería de Lake (se ejecutan con `lake env lean`); sí están dentro del alcance del
gate de tokens prohibidos (`sorry`, `native_decide`, `axiom`) de `scripts/ci.sh`. Informe con límites y fallos: `docs/reports/D3_demo.md`.
