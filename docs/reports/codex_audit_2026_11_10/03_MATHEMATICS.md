# Definiciones, artículo y alcance de los resultados

## Qué enlace sí está formalizado

El aviso inicial de AGENTS.md («la matriz aún no está enlazada con la definición») está desactualizado para el HEAD auditado. `SNFCert/Roadmap/BridgeGeneral.lean:44` define `abstractEquivGeneral`: el cociente abstracto `FreeSym G n / relBC true` es linealmente equivalente a `BCModel n E` para toda enumeración válida `E : GroupEnum G`. La igualdad de retículos está probada en `RelBridgeAssembly`; no se supone como hipótesis del resultado final.

La cadena separa correctamente: subgrupos y caracteres completos; símbolos abstractos con caracteres en Circle; correspondencia con símbolos enumerados; equivalencia de módulos libres; transporte del submódulo de relaciones al retículo de filas. `GroupEnum` aporta completitud y correspondencia de la tabla con una estructura de grupo Mathlib. Una tabla externa aislada no adquiere automáticamente el nombre de un grupo conocido.

`Thm52Conj.theorem52` es la aplicación Ψ inducida en el cociente, con inversa obtenida mediante inversión de Möbius. Se comprobó por `rfl` su valor en cada generador abstracto; no es solamente una equivalencia por comparación de factores invariantes. Por contraste, los cruces de matrices de `Thm52CrossMore` sí son isomorfismos abstractos a través de un grupo común: no afirman implementar Ψ.

El [probe](probes/math_bridge_probe.lean) comprueba que `abstract_of_model` transporta directamente `BC2_S4`, `BC2_C2S3`, `BC2_A5` al cociente abstracto y audita las dependencias de los puentes. [Salida](evidence/math_bridge_probe.log). No se añadieron estos corolarios a producción.

## M1 — Alta: fijar versión y convención del artículo

Se consultaron tres fuentes primarias y se guardaron URL y SHA-256 en [sources.json](evidence/sources.json). Sus convenciones **no son intercambiables**:

- [arXiv 2112.12801, versión de diciembre de 2021](https://arxiv.org/pdf/2112.12801): en grado positivo se eliminan los símbolos con H trivial; la convención de grado cero es separada.
- [PDF de Yang, mayo de 2022](https://kaiqi-yang1994.github.io/files/bcn/bcn.pdf): introduce símbolos triviales con lista vacía y distingue la contribución no trivial.
- [PDF de Zhang, enero de 2024](https://zhijiazhangz.github.io/bcn.pdf): §4 conserva el sector trivial y define explícitamente el cociente `BC_n(G)nontriv`. Ese sector trivial es libre sobre clases de conjugación de subgrupos Y.

El proyecto usa símbolos de longitud positiva con H no trivial: su interpretación corresponde al grupo de la primera convención en grados positivos, o al **cociente no trivial** de la convención posterior. No debe anunciarse el resultado finito de S₃ como el grupo completo de la versión 2024, que también tiene un sumando libre trivial.

Para `n=0`, `Thm52.Sym G 0` es vacío: `card_pos` y `card_le` son incompatibles. El cociente Lean es cero, y `bridge_general` lo dice explícitamente. No reproduce por ello una convención externa que asigne ℤ al grado cero. Esto no invalida los teoremas Lean; limita la traducción al artículo. Recomendación: incluir versión, fecha, rango `n>0` y convención en la definición pública y en el write-up.

La lectura contrastó las relaciones (O), (C), (V), duplicados y blow-up (4.2): signo positivo de Θ₂, restricción al núcleo de la diferencia, mismo Y y condición que anula el término adicional. No se encontró una discrepancia nueva en esas relaciones. La implementación usa listas ordenadas/multisets y caracteres aditivos; hay que traducir inversos de caracteres multiplicativos a signos, no comparar literalmente nombres de variables.

## M2 — Alta: falta la fibra Y en la fórmula de inducción GL

Ubicaciones: `/Users/juancagc/Groups/bc/gl_module_notes.md:50–83`, `bc/REPORT.md:201–208`; propagación en `docs/paper_notes/07_modulo_GL.md:129–179` y `docs/guide/research/open_questions.md:101`.

La fórmula de inducción escrita es correcta para la suma con **una sola copia por H**. El error está en afirmar que el mismo argumento da esa fibra al sumar también sobre todos los `Y≥H`, como requiere BC. El bloque complementario del parabólico actúa sobre esos Y, aunque fije H punto por punto.

Contraejemplo exacto: G=F₂³, n=1, dim H=1. Hay siete rectas H y cinco supergrupos Y por recta. Cada `B₁(H)=ℤ`: la pieza completa tiene rango **35**, mientras que inducir solo `B₁(F₂)` desde el estabilizador de una recta da rango **7**. La matriz que intercambia e₂ y e₃ fija H=⟨e₁⟩ y permuta los planos ⟨e₁,e₂⟩ y ⟨e₁,e₃⟩. [Enumeración independiente](probes/julia_parabolic_probe.py), [salida](evidence/julia_parabolic_probe.log).

La corrección, sobre ℤ o tras cambio de coeficientes, es

```text
⊕_{dim H=m, H≤Y≤V} B_n(H)
  ≅ Ind_{P_m}^{GL(V)} (B_n(F_p^m) ⊗ ℤ[Sub(F_p^{r−m})]).
```

La fibra es un módulo del Levi `GL_m × GL_{r−m}`: el primer factor actúa contragredientemente en los caracteres de H y el segundo permuta subespacios del cociente V/H. El radical unipotente actúa trivialmente en ambos. Alternativamente se induce por estabilizadores de banderas H≤Y para cada pareja de dimensiones. No basta multiplicar por el número de Y con acción trivial.

Esto **no** refuta los cálculos del bloque superior H=V ni la fórmula aditiva que ya cuenta todos los pares (H,Y). Sí refuta la simplificación documentada del módulo GL completo. El informe teórico GPT posterior usa banderas y no necesita heredar este error.

## Lo que aún no se obtiene de un certificado

- Un certificado SNF identifica el cociente de su A. Para llamarlo BC de un grupo concreto hace falta el enlace A=modelo y la enumeración del grupo, o un teorema independiente apropiado.
- `DpCerts` certifica nueve matrices `interiorMat p` y sus grupos. El enlace uniforme `Q_p ≅ BC₂(D_p)` y la fórmula para todo primo no están probados allí. D₅ y D₇ sí tienen cruces concretos.
- La independencia de enumeración demostrada es isomorfismo de grupos; no igualdad literal de matrices, certificados ni bases escogidas.
- La teoría de módulos GL certifica identidades matriciales y factores concretos; su enlace general con el B_n del artículo sigue siendo trabajo distinto, como explica [02](02_LEAN_CORE.md).

No se recomienda cambiar los enunciados protegidos. Se recomienda precisar su interpretación y añadir corolarios con hipótesis y convención explícitas.
