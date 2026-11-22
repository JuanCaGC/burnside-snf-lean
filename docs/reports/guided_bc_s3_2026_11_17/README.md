# Ejemplo del algoritmo bc: BC₂(S₃) por bloques

17 noviembre 2026. Continuación de la revisión guiada. Se compara `bc` con el ejemplo directo 26×11, sin modificar ninguno de los dos repositorios de producción.

## La entrada y la descomposición

La llamada es `bc(symmetric_group(3), 2)`. Primero `bc_structure` usa GAP para enumerar clases de pares (H,Y) y la acción de sus estabilizadores sobre H. `bc` calcula B₂(H) con las relaciones de esa acción para cada clase de pares y suma los grupos abelianos resultantes. La justificación es el Teorema 5.2, no eliminar arbitrariamente Θ₂ de la definición directa.

En S₃, los tres subgrupos de orden 2 son conjugados y cada uno tiene Y=H. Dan una sola clase de pares, representada por (⟨(12)⟩,⟨(12)⟩). No se multiplica su contribución por tres. El otro par es (K,K), K=A₃≅C₃. Hay exactamente dos bloques.

La acción relevante es la de N_G(H)∩N_G(Y) en H:

- Para H=C₂, su normalizador es H y actúa trivialmente sobre H.
- Para K=C₃, el normalizador es S₃; su imagen en Aut(K) tiene orden dos y actúa por inversión. En caracteres intercambia χ y χ².

## Advertencia sobre la representación de los generadores

`bn_quotient` usa listas de longitud exactamente n, rellenando con el carácter trivial. En esta sección lo escribimos 0, según notación aditiva. [0,χ] representa el generador con una sola entrada no trivial. No se están admitiendo entradas triviales en la definición directa de símbolos que aprobó el usuario: es otra presentación de los bloques.

Los nombres de generadores de abajo corresponden a esta presentación por bloques. No se afirma que la equivalencia del Teorema 5.2 sea la identidad sobre todos los símbolos originales.

## Bloque C₂

Hay dos generadores, t=[0,σ] y u=[σ,σ]. Las relaciones son:

- Duplicado: u−t=0.
- V: u=0, porque σ tiene orden 2.

No hay relaciones de conjugación no nulas en este bloque. Su matriz, en columnas (t,u), es:

```text
-1  1
 0  1
```

El cociente es cero: u=0 y t=u.

## Bloque C₃

Generadores, en orden:

```text
a=[0,χ], b=[0,χ²], c=[χ,χ], d=[χ,χ²], e=[χ²,χ²].
```

La acción por inversión da a=b y c=e, junto con las relaciones inversas que el código conserva. Los repetidos dan c=a, e=b. V da d=0. La relación de bloques da d=c+e. No tiene un término que cambie H.

Las ocho filas, en columnas (a,b,c,d,e), son:

```text
 1 -1  0  0  0
-1  1  0  0  0
-1  0  1  0  0
 0  0  1  0 -1
 0  0  0  1  0
 0  0 -1  1 -1
 0 -1  0  0  1
 0  0 -1  0  1
```

Así a=b=c=e, d=0 y 2a=0. La aplicación a,b,c,e↦1 mod 2, d↦0 prueba que a no es cero; el bloque es ℤ/2.

## Ensamblado para el certificado

`bc` por defecto calcula los bloques por separado y suma sus resultados; no necesita construir una matriz global. El exportador del certificado sí los concatena diagonalmente para presentar el conjunto del cálculo. Las columnas son (t,u,a,b,c,d,e):

```text
-1  1  0  0  0  0  0
 0  1  0  0  0  0  0
 0  0  1 -1  0  0  0
 0  0 -1  1  0  0  0
 0  0 -1  0  1  0  0
 0  0  0  0  1  0 -1
 0  0  0  0  0  1  0
 0  0  0  0 -1  1 -1
 0  0  0 -1  0  0  1
 0  0  0  0 -1  0  1
```

Es la A de 10×7 del primer bloque de `certs/snf_certificates.txt`, distinta de la A directa 26×11. Su diagonal certificada tiene seis unos y un 2, con tres filas cero adicionales. El resultado total es 0⊕ℤ/2≅ℤ/2.

En este caso la reducción visible proviene de trabajar con una sola clase de pares de tipo C₂, en vez de mantener sus tres copias y conectarlas mediante relaciones C. En grupos mayores el teorema permite también separar bloques que la presentación directa conecta mediante Θ₂.

## Ejecución reproducible

`probe.jl` llama a `bc_structure`, reconstruye las presentaciones de cada bloque con `return_presentation=true`, comprueba igualdad exacta con la A publicada, y ejecuta `bc` para obtener sus sumandos y total. No ejecuta el script exportador existente, que escribiría archivos en el otro repositorio.

```bash
julia --project=/Users/juancagc/Groups/bc docs/reports/guided_bc_s3_2026_11_17/probe.jl
```

Salida: `probe.log`. Esta ejecución Julia es evidencia computacional, no una nueva prueba Lean. No se modifica código de producción ni se da por aprobado el ejemplo por el usuario.

Resultado observado: ejecución con código 0; dos clases de pares; bloques 2×2 y 8×5; comparación exacta de la matriz PASS; sumandos 0 y ℤ/2; total ℤ/2. Los índices de caracteres del log empiezan en 1, y el índice 1 corresponde al carácter trivial, cuyos valores son cero en notación aditiva.
