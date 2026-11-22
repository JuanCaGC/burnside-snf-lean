# Construcción completa de A para BC₂(S₃)

Ejemplo guiado solicitado por Juan Camilo el 16 noviembre 2026. Se usa la definición directa con H no trivial que hemos revisado, no la presentación por bloques del Teorema 5.2. Solo se crean archivos didácticos: no se cambia código de producción.

## 1. Entrada: grupo y grado

Tomamos G=S₃, n=2. Escribimos permutaciones sobre {1,2,3}, componiendo de derecha a izquierda. El modelo Lean usa `Fin 3`, por eso sus listas de imágenes tienen valores 0,1,2. Su enumeración, traducida a ciclos, es:

```text
índice  0    1      2      3       4       5
        e   (23)   (12)   (123)   (132)   (13)
```

El exponente de S₃ es D=6. Un valor de carácter k en el programa representa exp(2πik/6), no el número complejo k.

## 2. Subgrupos H y opciones para Y

Los subgrupos abelianos no triviales son exactamente:

- H₂₃=⟨(23)⟩, índices [0,1].
- H₁₂=⟨(12)⟩, índices [0,2].
- K=A₃=⟨(123)⟩, índices [0,3,4].
- H₁₃=⟨(13)⟩, índices [0,5].

El trivial se excluye por la convención del modelo; S₃ se excluye porque no es abeliano. Para cada uno de esos cuatro H, Z_G(H)=H. Por tanto H≤Y≤Z_G(H) obliga a Y=H. Todavía conservamos los tres subgrupos conjugados de orden 2 como objetos distintos: (C) se impondrá mediante filas.

## 3. Caracteres y símbolos: de aquí salen las columnas

Para H_t de orden 2, σ_t es su único carácter no trivial. Su tabla mod 6 es [0,3]. Hay dos multisets permitidos de longitud 1 o 2: [σ_t] y [σ_t,σ_t]. Llamaremos a esos símbolos t_t y u_t respectivamente. Cada uno significa el triple completo (H_t,H_t,β).

Para K, elegimos χ((123))=ζ₃. Los caracteres no triviales son χ y χ², con tablas [0,2,4] y [0,4,2] sobre [e,(123),(132)]. Los cinco símbolos son:

```text
a = (K,K,[χ])
b = (K,K,[χ²])
c = (K,K,[χ,χ])
d = (K,K,[χ,χ²])
e = (K,K,[χ²,χ²])
```

Aquí la letra e usada como símbolo no es la identidad del grupo; en las filas solo es el nombre de una columna. Todos esos caracteres generan K dual. Las repeticiones están permitidas.

Hay 3·2+5=11 símbolos. Este es el orden EXACTO de columnas del modelo Lean, con índices empezando en 0:

```text
0:t23  1:u23  2:t12  3:u12  4:a  5:b  6:c  7:d  8:e  9:t13  10:u13
```

Advertencia: la lista externa `certs/oracle/direct_symbols_S3_n2.txt` tiene otro orden en los cinco símbolos de K. No usar sus números de línea como índices de esta matriz. El orden de aquí se comprueba con el modelo y coincide con `BridgeS3.mmL`.

## 4. Relaciones C: igualar conjugados

Las transposiciones son conjugadas, de modo que C identifica los tres t_t entre sí y los tres u_t entre sí. Por ejemplo, g=(12) envía (23) a (13); produce t23−t13=0 y u23−u13=0.

En K, conjugar por una transposición intercambia χ y χ². Por tanto aparecen a−b=0 y c−e=0. La lista [χ,χ²] se envía a [χ²,χ], que es el mismo multiset: esa relación es d−d=0 y se elimina.

El programa considera TODOS los g y TODOS los símbolos, no solo representantes de clases de conjugación. Por eso conserva, por ejemplo, tanto a−b como b−a: son filas diferentes aunque generen el mismo subgrupo. El limpiador elimina duplicados literales tras normalizar, no toda dependencia lineal.

## 5. Relaciones V: anular pares inversos

En H_t, σ_t²=1. Por tanto u23=0, u12=0 y u13=0.

En K, χ·χ²=1. Por tanto d=0.

No se aplica V directamente a a,b,c,e: las listas de longitud 1 no tienen pares, y χ² y (χ²)²=χ no son triviales.

## 6. Relaciones B2: repetidos y caracteres distintos

Para los repetidos:

```text
u23−t23=0
u12−t12=0
u13−t13=0
c−a=0
e−b=0
```

Para d=(K,K,[χ,χ²]), δ=χ(χ²)⁻¹=χ². El subgrupo ⟨δ⟩ es todo K dual; contiene las entradas originales, así que Θ₂=0. Las dos listas modificadas son [χ²,χ²] y [χ,χ]. La fila es

```text
d−c−e=0.
```

No hay ningún término adicional Θ₂ en este ejemplo completo: en los subgrupos de orden 2 solo hay pares iguales; el único par distinto de K es el anterior.

## 7. Convertir una relación en una fila

Cada columna representa UN símbolo, no un elemento de S₃ ni un carácter aislado. La relación t23=t13 se escribe t23−t13=0 y produce

```text
[1,0,0,0,0,0,0,0,0,-1,0].
```

La relación V que mata d produce

```text
[0,0,0,0,0,0,0,1,0,0,0].
```

La relación B2 d=c+e produce

```text
[0,0,0,0,0,0,-1,1,-1,0,0].
```

Los coeficientes son enteros y las relaciones se imponen simultáneamente. Una diagonal de Smith no participa en esta construcción.

## 8. Las 26 filas reales

A continuación están todas las filas del archivo `certs/bc_model_s3_n2.txt`, en el orden del modelo. Los números de fila de esta explicación empiezan en 1; las columnas siguen el orden anterior.

1. **C:** `t23 − t13 = 0`.
2. **C:** `t23 − t12 = 0`.
3. **C:** `u23 − u13 = 0`.
4. **C:** `u23 − u12 = 0`.
5. **V:** `u23 = 0`.
6. **B2 repetidos:** `− t23 + u23 = 0`.
7. **C:** `t12 − t13 = 0`.
8. **C:** `− t23 + t12 = 0`.
9. **C:** `u12 − u13 = 0`.
10. **C:** `− u23 + u12 = 0`.
11. **V:** `u12 = 0`.
12. **B2 repetidos:** `− t12 + u12 = 0`.
13. **C:** `a − b = 0`.
14. **C:** `− a + b = 0`.
15. **C:** `c − e = 0`.
16. **B2 repetidos:** `− a + c = 0`.
17. **V:** `d = 0`.
18. **B2 distintos:** `− c + d − e = 0`.
19. **C:** `− c + e = 0`.
20. **B2 repetidos:** `− b + e = 0`.
21. **C:** `− t12 + t13 = 0`.
22. **C:** `− t23 + t13 = 0`.
23. **C:** `− u12 + u13 = 0`.
24. **C:** `− u23 + u13 = 0`.
25. **V:** `u13 = 0`.
26. **B2 repetidos:** `− t13 + u13 = 0`.

La matriz A completa es:

```text
      t23 u23 t12 u12  a  b  c  d  e t13 u13
 1:    1  0  0  0  0  0  0  0  0 -1  0
 2:    1  0 -1  0  0  0  0  0  0  0  0
 3:    0  1  0  0  0  0  0  0  0  0 -1
 4:    0  1  0 -1  0  0  0  0  0  0  0
 5:    0  1  0  0  0  0  0  0  0  0  0
 6:   -1  1  0  0  0  0  0  0  0  0  0
 7:    0  0  1  0  0  0  0  0  0 -1  0
 8:   -1  0  1  0  0  0  0  0  0  0  0
 9:    0  0  0  1  0  0  0  0  0  0 -1
10:    0 -1  0  1  0  0  0  0  0  0  0
11:    0  0  0  1  0  0  0  0  0  0  0
12:    0  0 -1  1  0  0  0  0  0  0  0
13:    0  0  0  0  1 -1  0  0  0  0  0
14:    0  0  0  0 -1  1  0  0  0  0  0
15:    0  0  0  0  0  0  1  0 -1  0  0
16:    0  0  0  0 -1  0  1  0  0  0  0
17:    0  0  0  0  0  0  0  1  0  0  0
18:    0  0  0  0  0  0 -1  1 -1  0  0
19:    0  0  0  0  0  0 -1  0  1  0  0
20:    0  0  0  0  0 -1  0  0  1  0  0
21:    0  0 -1  0  0  0  0  0  0  1  0
22:   -1  0  0  0  0  0  0  0  0  1  0
23:    0  0  0 -1  0  0  0  0  0  0  1
24:    0 -1  0  0  0  0  0  0  0  0  1
25:    0  0  0  0  0  0  0  0  0  0  1
26:    0  0  0  0  0  0  0  0  0 -1  1
```

## 9. Por qué son 26 filas, y no una por símbolo

Cada símbolo puede producir varias relaciones C, además de V y B2. El programa concatena todas esas filas, suma términos de la misma columna, elimina ceros y duplicados literales. Resultado: 16 filas C, 4 filas V y 6 filas B2, total 26.

No se trata de una lista de relaciones linealmente independientes. Tampoco se elimina de entrada un símbolo que V vaya a matar: se mantiene su columna y se añade una fila que lo anula. Esto hace transparente la correspondencia con la definición.

## 10. Resolver el cociente a mano, después de construir A

En cada subgrupo de orden 2, V da u_t=0 y B2 da u_t=t_t. Luego los seis generadores t_t,u_t desaparecen. Sus relaciones de conjugación quedan satisfechas automáticamente.

Quedan a,b,c,d,e. Las filas imponen:

```text
b=a, c=a, e=b, d=0, d=c+e.
```

Por tanto b=c=e=a, d=0 y 2a=0. No hay una relación adicional que mate a: enviar a,b,c,e a 1 mod 2 y los otros siete generadores a 0 respeta las 26 filas. El cociente es exactamente ℤ/2.

Esto es un cálculo en el cociente original. Si escribimos después una matriz pequeña con las relaciones simplificadas, será OTRA presentación equivalente, no la matriz A original 26×11. Conservar esta distinción es importante al revisar certificados.

## 11. Dónde entra Smith y dónde entra Lean

Solo DESPUÉS de construir A buscamos U,V,D. En el certificado existente, las once posiciones diagonales de D son diez unos y un 2. D tiene 26 filas y 11 columnas: las quince filas cero adicionales NO crean generadores libres; no hay columnas adicionales sin pivote.

`SNFCert/BC/BC2S3.lean` contiene:

- `S3_shape`: 26 filas y 11 símbolos.
- `S3_rows_dense`: la matriz calculada desde las relaciones coincide con los datos del certificado.
- `S3bc_UAV`, `S3bc_UUinv`, `S3bc_VVinv`, `S3bc_diag`: identidades del certificado.
- `S3bc_invariants`: rango libre 0, torsión [2].
- `BC2_S3`: el grupo del modelo es isomorfo a ℤ/2.

La equivalencia con la definición abstracta se obtiene por el puente general, no por leer el nombre S3 de un archivo.

## 12. Reproducción y límites

`probe.lean` imprime los elementos, cada símbolo y las filas C/V/B2 que genera, antes de quitar duplicados. Incluye además una comprobación `decide +kernel` de la igualdad de la matriz de relaciones con `Data.BCModelS3.A`. Los `#eval` sirven de traza didáctica; no se presentan como pruebas del kernel.

```bash
PATH="$HOME/.elan/bin:$PATH" lake env lean docs/reports/guided_s3_n2_2026_11_16/probe.lean
```

La primera ejecución del probe tenía nombres sin cualificar (`relV`, `relB2`); falló al elaborar la traza y se corrigió a `GTab.relV`, `GTab.relB2`. Se conserva `probe.initial.log`. El resultado del probe corregido se registra en `probe.log`; la comparación adicional entre su traza y las 26 filas se registra en `verification.log`.

Este documento es una explicación del asistente. No registra aprobación del usuario ni reemplaza su revisión. No se ejecutó un build completo ni se modificaron fuentes de producción.

Resultado observado el 16 noviembre 2026: el probe corregido terminó con código 0, incluida la comparación por `decide +kernel`. `verify_trace.py` pasó: las 11 columnas coinciden con el diccionario, las 26 filas coinciden en orden, el reparto es C=16/V=4/B2=6 y la aplicación no nula al grupo ℤ/2 respeta todas las filas. Para repetir la comparación de la traza guardada: `python3 docs/reports/guided_s3_n2_2026_11_16/verify_trace.py`.
