# Recomputación independiente de resultados

## Veinte certificados enteros

[independent_certificates.py](probes/independent_certificates.py) no importa código del proyecto, NumPy, SymPy, Julia ni OSCAR. Usa enteros Python de precisión arbitraria. Lee todos los bloques de `certs/*.txt` y `certs/dp/*.txt` (certificados reales, no fixtures deliberadamente inválidos).

Para cada uno comprueba dimensiones, `UAV=D`, diagonal no negativa, cadena de divisibilidad y ambos sentidos de las inversas cuando existen. Los certificados originales S₃/S₄ no contienen Uinv/Vinv; allí verifica unimodularidad mediante determinantes exactos Bareiss. El algoritmo incluye controles elementales y rechazo de un cambio de base no unimodular. Alterar `A[0,0]` en una unidad es rechazado en los veinte casos.

Resultado: **20/20 correctos; 20/20 mutaciones rechazadas**. [JSON detallado](evidence/independent_certificates.json), [log](evidence/independent_certificates.log). Los tiempos muy pequeños corresponden a multiplicación exacta dispersa fuera del kernel, no son comparables directamente con elaboraciones Lean.

## Valores comprobados

Los siguientes cocientes tienen rango libre cero:

- S₃: ℤ/2. Se comprobaron tanto la matriz por bloques 10×7 como la presentación directa 26×11.
- S₄: (ℤ/2)³. Matrices 54×32 y 542×107.
- C₂×S₃: (ℤ/2)⁵ × ℤ/4. Matrices 59×42 y 163×68.
- A₅: (ℤ/2)³, matriz 45×26.
- D₅: (ℤ/2)², matriz 26×16.
- D₇: (ℤ/2)² × ℤ/4, matriz 50×29.
- S₅: (ℤ/2)⁶ × ℤ/4, matriz 142×68.
- S₆: (ℤ/2)³¹ × (ℤ/4)³ × ℤ/8, matriz 591×259.

Estas etiquetas son las de los archivos. La verificación independiente de matrices no demuestra por sí sola la identificación con cada grupo BC: el alcance de los puentes se explica en [03](03_MATHEMATICS.md).

Para Q_p, los nueve primos son 5,7,11,13,17,19,23,29,31, con rangos libres respectivamente **0,0,1,2,5,7,12,22,26**. La torsión coincide en cada caso con `(ℤ/2)^((p−3)/2) × ℤ/((p²−1)/12)` después de normalizar factores. El JSON conserva la lista SNF exacta de cada archivo.

## Independencia adicional

- Cincuenta y ocho presentaciones cíclicas nuevas (37 interiores y 21 conos): constructores propios; SNF de OSCAR. [05](05_RESEARCH.md).
- Apartamentos sobre F₂ en dimensiones 2,3,4: solo Python estándar; todas las relaciones y rangos. [05](05_RESEARCH.md).
- Enumeración de subespacios de F₂³ y acción sobre Y: solo Python estándar; contraejemplo a la fórmula GL documentada. [03](03_MATHEMATICS.md).
- Quinientas matrices pequeñas contra SNF exacta y un caso adversario 2×2 de overflow: [06](06_JULIA.md).

Coincidir con una segunda implementación reduce el riesgo de un error local; no hace independientes todas las definiciones matemáticas de las que parten ambas. Por eso se contrastaron también las convenciones del artículo y los enunciados Lean.
