# Cómo crece la matriz directa al variar n y G

Fecha: 17 noviembre 2026. Ejemplo didáctico solicitado durante la revisión guiada. Se estudia la matriz directa `GTab.relationRows`, no una presentación reducida por Teorema 5.2. No se modifican fuentes de producción.

## Qué cuentan sus dimensiones

Escribimos A de tamaño M×N: N es el número de símbolos, M el número de filas tras normalización y eliminación de ceros/duplicados literales. El parámetro n es la cota de longitud de β; no es el número de columnas N ni el orden |G|.

Para cada H abeliano no trivial, sea y(H) el número de subgrupos Y entre H y Z_G(H), y g_H(r) el número de multisets de r caracteres no triviales que generan H dual. Entonces, por la definición del enumerador:

```text
N(G,n) = Σ_H y(H) Σ_{r=1}^n g_H(r).
```

Como H dual tiene |H| elementos, hay q=|H|−1 caracteres no triviales. Antes de filtrar generación hay binomial(q+r−1,r) multisets de longitud r. Por tanto:

```text
N(G,n) ≤ Σ_H y(H) [binomial(|H|+n−1,n) − 1].
```

Las repeticiones están permitidas y el orden interno se elimina mediante O. No son todas las listas ordenadas, cuyo número sería q^r.

## Variar n con G fijo

No cambian los subgrupos, opciones de Y ni caracteres; se incorporan multisets más largos. La cota anterior es polinómica en n para G fijo, con grado a lo sumo max_H(|H|−1). El grado puede ser alto y el cálculo resultar costoso. No es correcto describir sin más este número de columnas como exponencial en n para un grupo fijo.

En S₃, los tres subgrupos C₂ aportan 3n símbolos. El C₃ aporta Σ(r+1)=n(n+3)/2. Así:

```text
N(S3,n) = (n²+9n)/2.
```

Las filas potenciales aumentan también por los pares de posiciones i<j. Cada símbolo de longitud r genera |G| filas C antes de limpiar, a lo sumo una V y binomial(r,2) filas B2. En consecuencia:

```text
M(G,n) ≤ N(G,n) [|G| + 1 + n(n−1)/2].
```

Es una cota superior previa a todas las simplificaciones, no una fórmula exacta ni una predicción del tiempo. Para G fijo da también una cota polinómica en n para la cantidad de filas.

## Variar G con n fijo

Importan la cantidad y tamaño de subgrupos abelianos, las opciones de Y, las acciones de conjugación y las relaciones que resultan repetidas/cero. No existe una fórmula exacta que dependa solamente de |G| y n. Un grupo de mayor orden puede dar una matriz menor en este modelo.

Con n fijo y un único H de tamaño creciente, la cota binomial crece como un polinomio de grado n en |H|; a esto se suma la variación de todos los subgrupos y las opciones de Y. Esta observación no produce una cota pequeña uniforme para familias de grupos.

Comparación particularmente útil: C₄ y C₂×C₂ tienen el mismo orden 4. El primero tiene un subgrupo C₂ y el segundo tiene tres. Cada uno de esos C₂ admite dos Y (él mismo y el grupo entero). Además, sus duales completos tienen distinta estructura. Las cuentas exactas de columnas son:

```text
N(C4,n) = binomial(n+3,3) + n − 1
N(C2×C2,n) = binomial(n+3,3) + 3n − 1.
```

## Dimensiones medidas

`probe.lean` usa los enumeradores existentes de C₃, C₄ y S₃ y añade una enumeración de C₂×C₂ con completitud y ausencia de duplicados comprobadas por `decide +kernel`. Calcula las dimensiones para n=1,…,5 mediante `#eval`. Es medición del modelo, no prueba formal general de las fórmulas de crecimiento.

La salida íntegra se conserva en `probe.log`. Se reproduce desde la raíz con:

```bash
PATH="$HOME/.elan/bin:$PATH" lake env lean docs/reports/guided_matrix_growth_2026_11_17/probe.lean
```

## Tamaño no es tiempo ni tamaño del grupo resultado

La matriz A es dispersa: una fila C tiene como máximo dos términos, V uno y B2 cuatro, antes de combinar columnas repetidas. El coste de almacenarla densamente es M·N enteros; en formato disperso puede ser mucho menor. Las transformaciones U,V de un certificado pueden densificarse y las magnitudes de sus entradas también importan. No se deduce un tiempo de ejecución fiable solo de las dimensiones.

Una presentación mayor no implica un grupo cociente mayor. Por ejemplo, en C₂, n=1 deja el símbolo simple libre; para n≥2, V mata el duplicado y B2 lo iguala al simple, anulándolo. La presentación crece mientras el grupo pasa de ℤ a cero.

Estado de la prueba: el primer probe falló por inferencia de tipos en un bucle; se conserva `probe.initial.log`. Se corrigió usando una función `dumpSizes` con argumentos tipados. No se hizo un benchmark de tiempo ni se verificó toda la familia de grupos.

## Resultados de la ejecución corregida

El probe terminó con código 0. Las 20 cuentas de columnas coinciden con las fórmulas indicadas (para C₃: n(n+3)/2); las 20 cuentas de filas respetan la cota. Datos en `sizes.json`. Dimensiones como filas × columnas, para n=1,2,3,4,5 respectivamente:

- C3: 0×2, 4×5, 12×9, 24×14, 40×20.
- C4: 0×4, 10×11, 36×22, 85×38, 164×60.
- V4: 0×6, 15×15, 48×28, 105×46, 192×70.
- S3: 8×5, 26×11, 50×18, 78×26, 112×35.
