# Revisión de investigación matemática

Se leyeron directamente los argumentos de `docs/reports/research_theory_gpt.md`, `research_theory_claude.md` y sus informes de referee. Los veredictos de otros agentes no se tomaron como demostraciones. Esta sección distingue prueba escrita, formalización y evidencia finita.

## Característica dos: argumento reconstruido

La prueba de `research_theory_gpt.md` §3.2–3.6 se puede reconstruir sin SNF grande:

1. Si n<r no hay tuplas generadoras. Si n>r, un cero se elimina mediante duplicado/anulación; para una dependencia mínima no trivial, la relación binaria reduce su tamaño. Así `B_n(F₂^r)=0` fuera de n=r.
2. Para una base y sus dos transformadas, las relaciones `x=y+z`, `y=x+z`, `z=x+y` dan `2x=0` cuando r≥2. El caso r=1 queda separado: `B₁(C₂)=ℤ`.
3. Sobre F₂, enviar una base a la suma de sus banderas de apartamento respeta la relación de tres términos. Respecto de una bandera, entre a,b,a+b hay dos alturas máximas iguales y una menor; el coeficiente de la suma es par.
4. Fijado un hiperplano W, la relación reduce el número de vectores exteriores a uno. Se obtiene una sobreyección `⊕_{v∉W}P(W) → P(V)`. Proyectar a banderas cuya primera recta es ⟨v⟩ recupera solo ese sumando. Por inducción, no hay núcleo.
5. La dimensión satisface `d_r=2^(r−1)d_(r−1)`, luego `d_r=2^(r(r−1)/2)`. La aplicación es equivariante sobre el espacio de caracteres, con acción contragrediente.

No encontré un hueco en este argumento escrito para el módulo de apartamentos. La identificación habitual de ese módulo con la homología superior del edificio se apoya en la generación por clases de apartamentos; se consultó la exposición primaria de [Miller–Patzt–Putman, §2.4](https://academicweb.nd.edu/~andyp/papers/ReductiveSteinberg.pdf). No se ha formalizado aquí esta demostración general en Lean.

El [script independiente](probes/independent_steinberg.py) enumera bases, banderas y todas las relaciones, usando solo la biblioteca estándar de Python y eliminación de bits sobre F₂. Resultados:

- r=2: 3 bases, 3 banderas, 3 relaciones; rango de relaciones 1; cociente, apartamentos y familia triangular de dimensión 2.
- r=3: 28 bases, 21 banderas, 84 relaciones; rango 20; las tres dimensiones son 8.
- r=4: 840 bases, 315 banderas, 5040 relaciones; rango 776; las tres dimensiones son 64.

[Log](evidence/independent_steinberg.log). Estas pruebas corroboran el argumento, no sustituyen su inducción. La descripción de BC completo debe sumar sobre pares H≤Y; el informe GPT lo hace, a diferencia de las notas antiguas señaladas en [M2](03_MATHEMATICS.md).

## Fórmula cíclica y dihedral: comprobación amplia, alcance limitado

Se revisó el desarrollo del informe Claude §3.0–3.6. La reducción del módulo de conos M′ al grafo trivalente del Teorema A tiene una justificación concreta: eliminar pares de medias aristas deja una matriz de incidencia aumentada por Y; su coborde tiene núcleo constante, imagen saturada y cokernel libre. La relación total da `(n/6)Y=0`, de orden exactamente n/6. Así se obtiene `ℤ^(n/6+1) ⊕ ℤ/(n/6)` bajo las hipótesis de acciones libres y transitivas.

La reflexión introduce pasos adicionales: clasificación integral de retículos con involución, sucesiones de Tate y extensiones de grupos finitos. Se inspeccionó su uso y no apareció un contraejemplo en los rangos calculados. **No doy por cerrada aquí una revisión independiente completa de todos esos lemas y de la identificación con curvas modulares.** Antes de usar «Teorema C demostrado» como resultado publicable, conviene proporcionar referencias exactas y desarrollar el paso de extensiones/coinvariantes con las aplicaciones explícitas.

Se construyeron de nuevo las matrices, sin importar `BurnsideC` ni `dp_interior.py`, en [independent_cyclic.jl](probes/independent_cyclic.jl). Solo la SNF usa OSCAR exacto:

- Presentación interior Q_N: **todos los 37 enteros N=4,…,40** coinciden con rango y torsión de la fórmula general.
- Presentación de conos M′_N: **todos los 21 enteros N=4,…,24** coinciden con el Teorema A.
- Se incluyen compuestos y las tres ramas de β_N según paridad y divisibilidad por 4. No se comprueba solo el orden de torsión: se comparan sus componentes primarias.

[Salida completa](evidence/independent_cyclic.log). Además, nueve certificados Q_p (p=5,…,31 primos) pasan la verificación independiente de identidades y el desarrollo Lean existente. Esto aporta evidencia muy buena de las fórmulas finitas; no prueba por enumeración el enunciado general ni el enlace uniforme con BC₂(D_p).

## R1 — Alta: idempotentes de Möbius escritos con el orden opuesto

`research_theory_claude.md:217`, §5, usa el álgebra del semirretículo con producto `[Y][Z]=[Y∩Z]`, pero propone

```text
e_Y = Σ_{Y′≥Y} μ(Y,Y′)[Y′].
```

En la cadena H<G, esa expresión da `e_H=[H]−[G]` y `e_G=[G]`. Entonces `e_H²=[G]−[H]=−e_H`, y `e_H e_G=e_H≠0`: no son idempotentes ortogonales sobre ℤ.

La fórmula correcta para ese producto es

```text
e_Y = Σ_{H≤Y′≤Y} μ(Y′,Y)[Y′].
```

En la cadena da `e_H=[H]`, `e_G=[G]−[H]`. Por tanto, este error tiene reparación local; no refuta por sí solo la existencia de la descomposición del álgebra del semirretículo. Sí invalida la fórmula explícita y exige corregir la demostración que la utiliza. No se trasladó esa fórmula errónea a código durante la auditoría.

## R2 — Media: unidad y alcance de la presentación de anillos

En §5 se define `R_H=⊕_{n≥1}B_n(H)`, sin grado cero, y después se identifica con un cociente de `ℤ[X_a]` que sí contiene 1 y un grado cero ℤ. Literalmente son objetos diferentes. Debe escribirse el ideal de aumentación del cociente o declarar la unitalización `ℤ⊕R_H`. El ejemplo de serie de Hilbert `1+2t+t²` ya incluye esa unidad.

Las relaciones polinomiales propuestas deben probarse suficientes, no solo válidas bajo concatenación: verificar relaciones produce una sobreyección, no automáticamente un isomorfismo. La discusión escrita no desarrolla toda esa igualdad de núcleos para p general. No se certifica aquí la presentación polinómica general. El producto de BC requiere además transportar la fórmula correcta a través de Ψ; una equivalencia aditiva sola no basta.

## R3 — Media/baja: hipótesis y frases que necesitan ajuste

- Teorema B, §3.7, debe explicitar p≥5. Con p=3 y Δ={±1}, las condiciones escritas sobre |Δ| se cumplen, pero `n/6=(p²−1)/(6|Δ|)=2/3`: la fórmula no puede ser cierta. La libertad de σ falla en esa característica. No afecta al Teorema 1, que sí dice p≥5.
- §3.8: se escribe `rank B₂⁻=p−1`, mientras el resumen §C2 da `(p−1)/2`. El número de etiquetas de frontera no prueba independencia; reconciliar ambas afirmaciones antes de usar una cota.
- `Groups/bc/gl_module_notes.md` §4 dice que un módulo de un grupo cíclico siempre se descompone en caracteres de dimensión 1. Requiere campo de descomposición y característica coprima al orden; sobre ℤ o en característica modular no vale. Por ejemplo un bloque unipotente 2×2 no trivial representa C₂ sobre F₂ y no es suma de caracteres.

No se verificó prioridad bibliográfica ni novedad. Las expresiones «nuevo», «publicable» o «problema resuelto» deben esperar esa revisión y la lectura del estudiante. Los informes de investigación son material matemático que evaluar, no instrucciones que ejecutar.
