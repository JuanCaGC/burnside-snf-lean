# Investigación teórica (GPT/Codex): informe tal como se recibió

> **Procedencia:** salida de otra IA (OpenAI Codex), copiada tal cual el 2026-11-06 de su mensaje final (su sandbox no pudo escribir el archivo). **Nada de lo marcado PROBADO aquí ha sido revisado por una persona ni verificado en Lean.** Encargo: `docs/reports/research_theory_brief.md`. El informe del agente de Claude, hecho por separado y sin ver este, está en `docs/reports/research_theory_claude.md` (PR #44).

**Informe de investigación teórica — 6 de noviembre de 2026**

No pude crear `/tmp/gpt-snfcert-research`: el sistema respondió `Operation not permitted`. Entrego aquí el informe completo. No modifiqué archivos de ninguno de los repositorios ni ejecuté Lean o Julia.

**1. Resumen**

Encontré una dirección que convierte una conjetura experimental del proyecto en un teorema uniforme:

\[
\boxed{B_r(C_2^r)\cong \operatorname{St}_{\mathbb F_2}((C_2^r)^\vee),\qquad r\ge2.}
\]

**PROBADO**, mediante una prueba escrita abajo: exponente 2, reducción por hiperplanos e independencia mediante banderas. Da una base explícita de \(2^{\binom r2}\) elementos, sin calcular Smith.

Combinado con la anulación de R5 y el Teorema 5.2, determina todos los grupos \(BC_n(C_2^r)\). Además, para la convención del repositorio, **todos los productos de grados positivos son cero**.

Encontré también un certificado pequeño de la no escisión para \(B_2(C_5^2)\): una combinación de cinco coordenadas detecta la obstrucción ya sobre una transvección.

La revisión bibliográfica descarta como novedades dos fórmulas de rango propuestas en R5: están cubiertas por literatura anterior.

Recomiendo dedicar las cuatro semanas a la familia \(C_2^r\), su prueba conceptual y una formalización acotada. La prioridad bibliográfica de la identificación uniforme con Steinberg **no está establecida**; sí amplía lo que aparece demostrado en el material del proyecto.

**2. Candidatos de problema**

Las estimaciones siguientes son de trabajo matemático y revisión; no garantías de tiempo de formalización.

**Candidato 1. Demostrar la conjetura de Steinberg para todos los rangos en característica 2.**

- **Enunciado:** para \(r\ge2\), identificar \(B_r(C_2^r)\), como grupo abeliano con acción de automorfismos, con el módulo de Steinberg sobre \(\mathbb F_2\) construido sobre el espacio de caracteres.
- **Estado:** **PROBADO** en §3.2–3.5.
- **Ampliación:** `07_modulo_GL.md`, R6 y `~/Groups/bc/CODEX_LOG.md` lo consideran conjetural en rango general; los experimentos cubren \(r=2,3,4\).
- **Búsqueda de novedad:** revisé las secciones pertinentes de TYZ, Kontsevich–Pestun–Tschinkel, Hassett–Kresch–Tschinkel, Kresch–Tschinkel y Zhang; busqué combinaciones de “combinatorial Burnside”, “Steinberg”, “elementary abelian 2-groups” y la fórmula dimensional. No encontré el enunciado uniforme. Esto no demuestra prioridad.
- **Accesibilidad:** la prueba usa álgebra lineal sobre \(\mathbb F_2\), presentaciones y banderas; no necesita caracteres de Brauer.
- **Evidencia existente:** dimensiones \(2,8,64\), con verificaciones de acción y reconocimiento modular.
- **Verificación futura:** identidad local de relaciones, reducción terminante e independencia de una familia explícita.
- **Riesgo/esfuerzo:** bajo para revisar la prueba escrita; medio para formalizarla. Una semana de revisión matemática; varias semanas para una formalización general bien conectada al proyecto.

**Candidato 2. Determinar el anillo reducido de \(C_2^r\).**

- **Enunciado:** escribir \(I_r=\bigoplus_{n\ge1}BC_n(C_2^r)\), con la convención del repositorio que elimina \(H=1\). Entonces \(I_r^2=0\), y sus componentes aditivas tienen las fórmulas de §3.6.
- **Estado:** **PROBADO**, usando el Teorema 5.2 y la fórmula de producto de la versión arXiv de TYZ.
- **Ampliación:** responde al caso \(p=2\) del problema de estructura de anillo, para esta convención reducida.
- **Búsqueda:** revisé el Problema 6.1 y la Proposición 6.2 de arXiv v1, la versión de mayo de 2022 y las notas locales. No encontré esta consecuencia formulada.
- **Evidencia:** los grupos graduados calculados concuerdan con la fórmula; el repositorio no contiene cálculos de productos que sirvan como comprobación independiente.
- **Prueba/certificado:** no hace falta una tabla de multiplicación: basta la concentración de cada bloque en un único grado.
- **Riesgo/esfuerzo:** bajo matemáticamente; exige fijar la versión del objeto. Dos o tres días para una exposición revisada.

**Candidato 3. Certificar una clase de extensión integral no trivial para \(p=5\).**

- **Enunciado:** la sucesión
  \[
  0\longrightarrow (\mathbb Z/5)^2
  \longrightarrow B_2(C_5^2)
  \longrightarrow \mathbb Z^{46}
  \longrightarrow0
  \]
  no admite sección equivarante para \(GL_2(\mathbb F_5)\); basta restringir a una transvección.
- **Estado:** **NUMÉRICO exacto** para las matrices guardadas, con una prueba completa del criterio y un testigo explícito en §3.8.
- **Ampliación:** el resultado ya se afirma en Julia, pero el argumento registrado —presencia de bloques no diagonales— no lo demuestra. Aquí aparece una obstrucción que sí lo demuestra para esas matrices.
- **Búsqueda:** revisé `REPORT.md`, `gl_classify_p5.jl`, sus salidas y R6/R8; no encontré una sección resuelta ni un testigo de incompatibilidad.
- **Accesibilidad:** cinco filas de una matriz existente bastan.
- **Certificado:** verificar tres identidades de bloques y el orden de una coordenada de torsión.
- **Riesgo/esfuerzo:** bajo para el certificado matricial; el puente con el grupo abstracto sigue siendo una obligación separada. Días.

**Candidato 4. Determinar la torsión \(p\)-primaria como módulo para \(GL_2(\mathbb F_p)\).**

- **Enunciado conjetural:** para \(p\ge5\),
  \[
  B_2(C_p^2)[p^\infty]\cong
  \bigoplus_{i=0}^{(p-3)/2}\mathbb F_p(\det^{2i}).
  \]
- **Estado:** **CONJETURA** general. Demuestro en §3.9 que, una vez establecidos esos factores de composición y el exponente \(p\), la semisimplicidad es automática.
- **Ampliación:** elimina una pregunta adicional de R8: no hay que investigar extensiones entre esos caracteres por separado.
- **Búsqueda:** contrasté R8 con Zhang, cuyo objeto principal es \(M_n\), y con la comparación racional \(B_n\leftrightarrow M_n\). Esa comparación no determina esta torsión.
- **Evidencia:** datos de \(p=5,7\); no los convierto en una afirmación uniforme.
- **Prueba/certificado:** construir clases de torsión explícitas y demostrar sus órdenes, independencia y acción.
- **Riesgo/esfuerzo:** medio-alto. Buena continuación de investigación; varias semanas o meses.

**Candidato 5. Completar la fórmula integral de \(BC_2(D_p)\).**

- **Enunciado:** para \(p\ge5\),
  \[
  BC_2(D_p)\cong
  \mathbb Z^{(p-5)(p-7)/24}\oplus
  (\mathbb Z/2)^{(p-3)/2}\oplus
  \mathbb Z/\bigl((p^2-1)/12\bigr).
  \]
- **Estado:** la fórmula integral sigue **NO PROBADA aquí**.
- **Novedad:** es una conjetura explícita de TYZ, no una pregunta nueva. La aportación potencial sería una prueba integral.
- **Búsqueda:** revisé la reducción S1–S5 de R5 y el Teorema 2.1 de Kresch–Tschinkel. Este último proporciona un anulador para una clase relevante, pero no prueba su orden exacto ni que genere toda la torsión.
- **Evidencia:** R3/R5 registran numerosas comprobaciones exactas.
- **Prueba/certificado:** una presentación integral uniforme y un detector del orden exacto; los rangos racionales no bastan.
- **Riesgo/esfuerzo:** alto. No lo escogería como única apuesta para diciembre.

**Candidato 6. Explicar la pieza superior para \(p=3\).**

- **Enunciado de trabajo:**
  \[
  B_{r+1}(C_3^r)\otimes\mathbb F_3
  \stackrel{?}{\cong}
  \operatorname{St}_{\mathbb F_3}((C_3^r)^\vee)\otimes\det,
  \qquad
  B_n(C_3^r)\stackrel{?}=0\quad(n>r+1).
  \]
- **Estado:** **CONJETURA**. No afirmo una identificación de retículos integrales.
- **Búsqueda:** revisé R6/R8 y las referencias anteriores; no encontré una prueba uniforme.
- **Evidencia:** los casos \(r=1,2,3\) y los certificados de R6 apoyan el patrón.
- **Accesibilidad:** la solución para \(p=2\) indica qué buscar: una presentación que admita reducción y coordenadas independientes.
- **Obstáculo:** en característica 3, sumar dos vectores exteriores a un hiperplano no necesariamente produce uno interior; tampoco desaparecen las diferencias entre signos.
- **Riesgo/esfuerzo:** medio-alto, apropiado después de cerrar el caso binario.

**3. Desarrollo de los resultados**

**3.1. Convenciones y alcance**

Escribo \(E_r=C_2^r\) y \(V=E_r^\vee\), identificado con un espacio vectorial de dimensión \(r\) sobre \(\mathbb F_2\).

Para \(B_n(H)\) uso la presentación operativa del proyecto:

- símbolos de \(n\) caracteres que generan \(H^\vee\), permitiendo ceros;
- simetría por permutaciones;
- \([a,a,\gamma]=[0,a,\gamma]\);
- anulación de \([a,-a,\gamma]\), para \(a\ne0\);
- relación binaria de blow-up para dos caracteres distintos y no nulos.

La distinción entre caracteres iguales y distintos es esencial. La presentación binaria correcta y su equivalencia con las relaciones de mayor longitud aparecen en [Hassett–Kresch–Tschinkel, Proposición 2.1](https://arxiv.org/pdf/2010.08902).

Los enunciados sobre \(BC\) usan la convención del repositorio que anula los símbolos con \(H=1\). La versión de TYZ fechada el 3 de mayo de 2022 conserva esos símbolos y distingue el cociente \(BC_n(G)^{\mathrm{nontriv}}\). Por tanto, mis fórmulas corresponden a ese cociente cuando se utiliza dicha versión. [TYZ, §4](https://kaiqi-yang1994.github.io/files/bcn/bcn.pdf).

**PROBADO** significa aquí prueba matemática escrita y revisada en esta sesión. No significa formalizado en Lean.

**3.2. Concentración en un grado**

**Proposición.** Para \(r\ge1\),
\[
B_n(E_r)=0\quad\text{si }n\ne r,
\]
salvo que hay que recordar que \(B_1(E_1)=\mathbb Z\).

La anulación para \(n<r\) es inmediata: no existen \(n\) vectores que generen un espacio de dimensión \(r\).

Para \(n>r\), reproduzco el argumento de R5 para que la prueba posterior sea autocontenida; **este lema ya estaba demostrado en el repositorio**.

Si un símbolo contiene un cero, contiene también un carácter no nulo \(a\), y
\[
[0,a,\gamma]=[a,a,\gamma]=0,
\]
pues \(a=-a\).

Quedan símbolos de vectores no nulos. Como \(n>r\), existe una subcolección no vacía de posiciones cuya suma es cero. Procedemos por inducción en su tamaño \(s\).

Si \(s=2\), se aplica la anulación. Para \(s\ge3\), podemos suponer que la subcolección es mínima; sus entradas son distintas. Elegimos dos, \(a,b\), y usamos
\[
[a,b,\gamma]=[a+b,b,\gamma]+[a,a+b,\gamma].
\]
En cada término, sustituir dentro de la subcolección \(a,b\) por \(a+b\) produce una subcolección de suma cero y tamaño \(s-1\). Ambos términos son cero por inducción. Esto demuestra la anulación.

Cuando \(n=r\), todos los generadores son bases: no tienen ceros ni repeticiones. Por tanto, las únicas relaciones son simetría y
\[
[a,b,\gamma]=[a+b,b,\gamma]+[a,a+b,\gamma].
\tag{1}
\]

**3.3. El exponente 2 no necesita Smith**

**Lema.** Si \(r\ge2\), entonces \(2B_r(E_r)=0\).

Fijemos una base \((a,b,\gamma)\) y pongamos
\[
x=[a,b,\gamma],\qquad
y=[a+b,b,\gamma],\qquad
z=[a,a+b,\gamma].
\]
Aplicando (1) a las tres bases:
\[
x=y+z,\qquad y=x+z,\qquad z=x+y.
\]
Sumando las dos últimas igualdades y cancelando \(y+z\), obtenemos
\[
2x=0.
\]
Como \(x\) era cualquier generador, queda probado.

En particular, el grupo integral ya es un espacio sobre \(\mathbb F_2\). Su presentación pasa a ser
\[
[a,b,\gamma]+[a+b,b,\gamma]+[a,a+b,\gamma]=0.
\tag{2}
\]

Esto cierra de manera uniforme el hueco T7 de R6.

**3.4. Apartamentos e identidad binaria**

Sea \(P(V)\) el espacio sobre \(\mathbb F_2\) generado por las bases no ordenadas de \(V\), módulo (2). Para dimensión uno ponemos \(P(V)=\mathbb F_2\); este es un auxiliar para la inducción, no una identificación con el grupo integral \(B_1(C_2)\).

Sea \(\mathcal F(V)\) el conjunto de banderas completas propias:
\[
0<F_1<\cdots<F_{r-1}<V,\qquad \dim F_i=i.
\]
Para una base \(b=(b_1,\ldots,b_r)\), definimos su vector de apartamento
\[
A(b)=
\sum_{\sigma\in S_r}
[\langle b_{\sigma(1)}\rangle<
\langle b_{\sigma(1)},b_{\sigma(2)}\rangle<
\cdots<
\langle b_{\sigma(1)},\ldots,b_{\sigma(r-1)}\rangle]
\]
en \(\mathbb F_2[\mathcal F(V)]\).

Denotamos por \(\mathrm{St}_{\mathrm{apt}}(V)\) el subespacio generado por estos vectores. Es el modelo usual del módulo de Steinberg mediante apartamentos. Su relación con la definición homológica está recogida, por ejemplo, en [Miller–Patzt–Putman, §2.4](https://academicweb.nd.edu/~andyp/papers/ReductiveSteinberg.pdf).

**Lema.**
\[
A(a,b,\gamma)+A(a+b,b,\gamma)+A(a,a+b,\gamma)=0.
\tag{3}
\]

**Prueba completa por coeficientes.** Fijemos una bandera \(F\), incluyendo \(F_r=V\), y definamos
\[
h(v)=\min\{i:v\in F_i\}.
\]
Una base contribuye a \(F\) exactamente cuando las alturas de sus vectores son todas distintas. En tal caso contribuye una vez.

Para \(a,b,a+b\), dos alturas son iguales y máximas, y la tercera es menor:

- si \(h(a)\ne h(b)\), la altura de \(a+b\) es el máximo;
- si \(h(a)=h(b)=j\), sus imágenes no nulas en \(F_j/F_{j-1}\cong\mathbb F_2\) coinciden, y \(h(a+b)<j\).

Si las alturas de \(\gamma\) se repiten, ninguno de los tres apartamentos contribuye. Si no se repiten, quedan dos alturas disponibles. Entre los tres pares
\[
(a,b),\quad(a+b,b),\quad(a,a+b)
\]
hay exactamente cero o dos que ocupan esas dos alturas. La suma de coeficientes es cero en \(\mathbb F_2\). Esto prueba (3).

Así existe una aplicación sobreyectiva y equivarante
\[
\alpha_V:P(V)\longrightarrow \mathrm{St}_{\mathrm{apt}}(V).
\tag{4}
\]

**3.5. Reducción por hiperplanos e independencia**

**Teorema.** La aplicación (4) es un isomorfismo y
\[
\dim_{\mathbb F_2}P(V)=2^{\binom r2}.
\]

**Prueba.** Inducimos sobre \(r\). El caso \(r=1\) tiene dimensión uno.

Fijemos un hiperplano \(W<V\). Una base de \(V\) tiene al menos un vector fuera de \(W\). Si tiene dos, \(a,b\notin W\), entonces
\[
a+b\in W,
\]
porque \(V/W\cong\mathbb F_2\).

La relación (2) expresa esa base como suma de dos bases, cada una con un vector exterior menos. Repitiendo, toda clase queda expresada como suma de
\[
[v,c_1,\ldots,c_{r-1}],
\]
donde \(v\notin W\) y \((c_1,\ldots,c_{r-1})\) es una base de \(W\).

Añadir \(v\) respeta las relaciones internas de \(P(W)\). Tenemos una sobreyección
\[
F:\bigoplus_{v\in V\setminus W}P(W)\longrightarrow P(V).
\tag{5}
\]

Probemos que no introduce dependencias.

Para cada \(v\notin W\), proyectamos el espacio de banderas de \(V\) sobre las banderas cuya primera recta es \(\langle v\rangle\). Tomando cocientes por esa recta e identificando
\[
V/\langle v\rangle\cong W,
\]
obtenemos una aplicación lineal
\[
\pi_v:\mathbb F_2[\mathcal F(V)]
\longrightarrow \mathbb F_2[\mathcal F(W)].
\]

Para una base \(c\) de \(W\),
\[
\pi_v A(v',c)=
\begin{cases}
A(c),&v'=v,\\
0,&v'\ne v.
\end{cases}
\tag{6}
\]
La razón es que las primeras rectas de un apartamento son las rectas de sus vectores básicos. Los vectores de \(c\) están en \(W\), y sobre \(\mathbb F_2\) dos vectores no nulos generan la misma recta solo si son iguales.

Si \(z=(z_v)_v\) satisface \(\alpha_VF(z)=0\), aplicar \(\pi_v\) da
\[
\alpha_W(z_v)=0.
\]
Por inducción, \(\alpha_W\) es inyectiva; por tanto, todos los \(z_v\) son cero.

Como \(F\) es sobreyectiva, esto demuestra simultáneamente que \(F\) y \(\alpha_V\) son inyectivas. Finalmente,
\[
\dim P(V)
=|V\setminus W|\dim P(W)
=2^{r-1}2^{\binom{r-1}{2}}
=2^{\binom r2}.
\]
Queda probado.

**Conclusión integral y equivarante.**
\[
\boxed{
B_r(E_r)\cong
\mathrm{St}_{\mathbb F_2}(E_r^\vee)
\cong_{\mathrm{Ab}}
(\mathbb Z/2)^{\,2^{\binom r2}},
\qquad r\ge2.
}
\]

La primera identificación envía cada símbolo a su apartamento; por eso respeta la acción de automorfismos. Sobre caracteres, la acción es precisamente la contragrediente \(g^{-T}\) usada por Julia.

**Base explícita.** Elegida una base \(e_1,\ldots,e_r\), los símbolos
\[
[v_1,\ldots,v_r],\qquad
v_i=e_i+\sum_{j<i}\epsilon_{ji}e_j,\quad
\epsilon_{ji}\in\mathbb F_2,
\]
forman una base sobre \(\mathbb F_2\). Hay \(2^{\binom r2}\).

Además, el grupo unitriangular superior actúa simplemente transitivamente sobre esta base. Por tanto, la restricción a ese grupo es su representación regular. Esta afirmación también queda demostrada por la construcción, sin invocar irreducibilidad.

**NUMÉRICO, comprobación auxiliar.** Ejecuté un script breve e independiente, sin escribir archivos, que construye apartamentos y comprueba (3):

- \(r=2\): 3 bases, 3 banderas, 3 identidades; rango 2.
- \(r=3\): 28 bases, 21 banderas, 84 identidades; rango 8.
- \(r=4\): 840 bases, 315 banderas, 5040 identidades; rango 64.

La familia triangular tiene esos mismos rangos. Esta comprobación no sustituye la inducción.

**3.6. Todos los grupos graduados y su acción**

Pongamos
\[
S_2(k)=\sum_{j=0}^{k}{k\brack j}_2,
\]
el número de subespacios de \(\mathbb F_2^k\).

La descomposición del Teorema 5.2, para grupos abelianos, da un bloque por cada par \(H\le Y\le E_r\). [TYZ, §5–6](https://arxiv.org/pdf/2112.12801).

Solo contribuyen los \(H\) de dimensión \(n\). Hay \({r\brack n}_2\) elecciones de \(H\), y \(S_2(r-n)\) elecciones de \(Y\) para cada una. Por tanto:

\[
\boxed{BC_1(E_r)\cong
\mathbb Z^{(2^r-1)S_2(r-1)}}
\]

y, para \(2\le n\le r\),

\[
\boxed{
BC_n(E_r)\cong
(\mathbb Z/2)^{
\,2^{\binom n2}{r\brack n}_2S_2(r-n)
}.
}
\]

Para \(n>r\), el grupo es cero.

Estas fórmulas implican
\[
cd(E_r)=r,\qquad cd_{\mathbb Q}(E_r)=1
\quad(r\ge1).
\]

La igualdad integral, antes condicionada al patrón experimental en R3, queda demostrada para todo rango.

Como consecuencias no obtenidas mediante nuevas matrices:
\[
BC_5(E_5)\cong(\mathbb Z/2)^{1024},
\]
\[
BC_5(E_6)\cong(\mathbb Z/2)^{129024},
\qquad
BC_6(E_6)\cong(\mathbb Z/2)^{32768}.
\]

**Descripción equivarante completa.** Para \(n\ge2\), sea \(P_{n,d}\) el estabilizador de una bandera
\[
H_0\le Y_0\le E_r,\qquad \dim H_0=n,\quad\dim Y_0=d.
\]
Entonces
\[
BC_n(E_r)\cong
\bigoplus_{d=n}^{r}
\operatorname{Ind}_{P_{n,d}}^{GL_r(\mathbb F_2)}
\mathrm{St}_{\mathbb F_2}(H_0^\vee),
\tag{7}
\]
donde el estabilizador actúa en el módulo mediante su acción en \(H_0\).

La prueba es directa: el grupo actúa transitivamente sobre las banderas de dimensiones \((n,d)\), y transporta los bloques junto con sus caracteres. Es importante conservar el índice \(d\): al sumar también sobre \(Y\), no basta considerar únicamente el estabilizador de \(H\).

**3.7. El producto de grados positivos es cero**

**Teorema.** Para la convención reducida del proyecto,
\[
BC_a(E_r)\,BC_b(E_r)=0
\qquad(a,b\ge1).
\]

**Prueba.** En coordenadas \(BC'\), la fórmula de producto de la Proposición 6.2 de arXiv v1 anula los productos con subgrupos \(H\) distintos. Para el mismo \(H\), concatena los caracteres y reemplaza \(Y,Y'\) por \(Y\cap Y'\). [TYZ, Proposición 6.2](https://arxiv.org/pdf/2112.12801).

Si \(H\) tiene dimensión \(h\), su bloque solo puede ser no nulo en grado \(h\). Así, un producto potencialmente no nulo tendría ambos factores en grado \(h\), y tomaría valores en
\[
B_{2h}(H)=0.
\]
Como \(H\ne1\), tenemos \(h\ge1\), luego \(2h>h\). Esto prueba el resultado.

Por tanto, la estructura del anillo positivo reducido queda completamente determinada: su grupo graduado es el de §3.6 y su multiplicación es cero.

Si se desea una unidad formal en grado cero, su unitalización es
\[
\mathbb Z\oplus I_r,\qquad
(a,x)(b,y)=(ab,ay+bx).
\]
No identifico esta convención automáticamente con todos los tratamientos de grado cero de la literatura o del modelo Lean.

**3.8. Un certificado pequeño de no escisión para \(p=5\)**

Primero, una corrección lógica.

**PROBADO: bloques no diagonales no implican no escisión.** Consideremos
\[
M=\mathbb Ze\oplus(\mathbb Z/5)t,
\]
con una involución
\[
g(e)=e+2t,\qquad g(t)=-t.
\]
La matriz mezcla coordenadas libres y de torsión, pero
\[
g(e+t)=e+t.
\]
Así, \(\mathbb Z(e+t)\) es un complemento estable de la torsión.

Este contraejemplo invalida el criterio usado en la explicación de `gl_classify_p5_output.txt`; no refuta por sí mismo su conclusión.

**La conclusión para los datos de \(p=5\) sí es correcta.**

Leí las matrices `final_row_matrix` de `~/Groups/bc/gl_action_p5_output.txt`. En su convención de vectores fila, escribimos la acción de la transvección \(T\) como
\[
R_T=
\begin{pmatrix}
A&0\\
B&C
\end{pmatrix},
\]
con dos coordenadas de torsión \(t_1,t_2\) y 46 libres \(f_1,\ldots,f_{46}\).

Encontré el vector fila
\[
\lambda=e_1+e_{13}-e_{27}-e_{29}+e_{38}
\in\mathbb Z^{46}.
\]

**NUMÉRICO exacto:** las matrices guardadas satisfacen
\[
A=I_2,\qquad
\lambda C=\lambda,\qquad
\lambda B=(-4,0).
\tag{8}
\]
La segunda igualdad se comprobó sobre \(\mathbb Z\), no solo módulo 5.

Sea
\[
m=f_1+f_{13}-f_{27}-f_{29}+f_{38}.
\]
Su imagen \(\bar m\) en el cociente libre es fija por \(T\), pero
\[
T(m)-m=-4t_1=t_1\ne0.
\]
Como \(T\) actúa trivialmente sobre toda la torsión, cualquier otro levantamiento \(m+t\) satisface
\[
T(m+t)-(m+t)=t_1.
\]
Ningún levantamiento de \(\bar m\) es fijo. Una sección equivarante tendría que enviar \(\bar m\) a uno fijo: contradicción.

Así, **para el módulo descrito por las matrices guardadas, la extensión no se escinde ni siquiera al restringirla a \(\langle T\rangle\)**.

Para identificar exactamente el archivo comprobado, su SHA-256 fue:

```text
393cfe9a065806ea4d19750613b5a3f7617e6b186df05abd8c35d64ef2717820
```

Este certificado es mucho menor que una resolución de todas las ecuaciones de cambio de sección. La afirmación sobre el \(B_2(C_5^2)\) abstracto conserva la dependencia del puente entre estas matrices y su definición; no reconstruí ese puente ni revalidé todo el certificado de acción en esta sesión.

**3.9. La semisimplicidad de la torsión propuesta en R8 es automática**

**Lema — PROBADO.** Sea \(p\ge5\), y \(M\) un módulo finito dimensional sobre \(\mathbb F_p[GL_2(\mathbb F_p)]\). Si todos sus factores de composición son caracteres del determinante, entonces \(SL_2(\mathbb F_p)\) actúa trivialmente y \(M\) es semisimple.

**Prueba.** En una base adaptada a una serie de composición, la imagen de \(SL_2(\mathbb F_p)\) es unitriangular, pues actúa trivialmente sobre cada factor. Es, por tanto, un grupo resoluble.

Por otra parte, \(SL_2(\mathbb F_p)\) es perfecto. Para verlo en este caso, elijamos \(a\in\mathbb F_p^\times\) con \(a^2\ne1\), posible para \(p\ge5\). Si
\[
h=\operatorname{diag}(a,a^{-1}),\qquad
u(x)=\begin{pmatrix}1&x\\0&1\end{pmatrix},
\]
entonces
\[
[h,u(x)]=u((a^2-1)x).
\]
Todas las transvecciones superiores son conmutadores; lo mismo ocurre con las inferiores, y ambas familias generan \(SL_2\).

Su imagen es entonces perfecta y resoluble, por lo que es trivial. La acción de \(M\) factoriza por
\[
GL_2/SL_2\cong\mathbb F_p^\times.
\]
Un generador de este grupo actúa mediante un operador anulado por \(X^{p-1}-1\), que se descompone en factores lineales distintos sobre \(\mathbb F_p\). El operador es diagonalizable y el módulo es semisimple.

**Aplicación.** En la conjetura de torsión de R8, demostrar el exponente \(p\) y los factores \(\det^{2i}\) basta para obtener la descomposición directa propuesta. La semisimplicidad no constituye un obstáculo adicional.

Esto no implica que la torsión tenga un complemento en el módulo integral: §3.8 muestra precisamente la diferencia.

**4. Recomendación para las cuatro semanas**

Recomiendo un proyecto con título aproximado:

**«Símbolos binarios, apartamentos y grupos de Burnside combinatorios de \(C_2^r\)».**

El núcleo matemático sería:

1. Identificación uniforme \(B_r(C_2^r)\cong\mathrm{St}_{\mathbb F_2}\).
2. Fórmulas para todos los \(BC_n(C_2^r)\).
3. Anulación de la multiplicación positiva.
4. Base triangular explícita como mecanismo de verificación.

**Primera semana:** Juan revisa la prueba y fija las definiciones. Conviene comprobar especialmente el paso de grupo integral a módulo sobre \(\mathbb F_2\), la identidad de apartamentos y la proyección \(\pi_v\). Preparar una nota matemática breve que distinga claramente lo tomado de R5 de la ampliación uniforme.

**Segunda semana:** verificar la prioridad bibliográfica con Tschinkel, mostrando el enunciado y la prueba, no solo la fórmula dimensional. No envié ningún mensaje. Preparar una exposición en rango 3 donde se vea la reducción \(28\) generadores \(\to8\) elementos de la base.

**Tercera semana:** si se decide formalizar, comenzar por resultados pequeños pero generales:

- exponente 2;
- anulación por dependencia;
- reducción por hiperplanos;
- relaciones del mapa a banderas.

Es posible trabajar con el submódulo de apartamentos dentro del módulo libre de banderas, evitando desarrollar homología del edificio para obtener la fórmula cardinal.

**Cuarta semana:** integrar lo realmente completado y reservar tiempo para revisión del estudiante, compilación y redacción. No prometería una formalización completa del Teorema 5.2, la teoría de Steinberg y el anillo simultáneamente.

**Alternativa breve y verificable:** formalizar el criterio de no escisión de §3.8 y comprobar el testigo de cinco filas. Es una aportación distinta de certificar una SNF: demuestra información que el grupo abeliano subyacente no contiene.

**A más largo plazo:** la torsión para \(p\ge5\) y la pieza superior para \(p=3\). El caso binario aporta una técnica concreta; la fórmula integral dihedral requiere herramientas adicionales y no debería absorber el plazo del curso.

**5. Lo que no logré, límites y correcciones bibliográficas**

**5.1. Dos supuestas conjeturas de rango ya están cubiertas**

**LEÍDO.** Kresch–Tschinkel prueban que \(B_n(G)\otimes\mathbb Q\) y \(M_n(G)\otimes\mathbb Q\) son isomorfos. Es el Teorema 1.2 de [*Arithmetic properties of equivariant birational types*](https://arxiv.org/pdf/2012.04146).

**LEÍDO.** Zhang obtiene en §4 de *Modular Symbols and Equivariant Birational Invariants* fórmulas racionales para grupos abelianos. En particular, escribe explícitamente
\[
\dim_{\mathbb Q}M_2(C_p^2)_{\mathbb Q}
=\frac{(p-1)(p^3+6p^2-p+6)}{24}.
\]
Su introducción y §2 también explicitan la comparación racional con \(B_n\). Por tanto, la fórmula de rango de R5 no es una conjetura nueva pendiente. [Zhang, §2 y §4, p. 19](https://zhijiazhangz.github.io/mod.pdf).

Para \(C_p\), la fórmula
\[
\operatorname{rank}B_2(C_p)=\frac{p^2+23}{24}
\]
queda cubierta por esa comparación y el cálculo de KPT para \(M_2(C_p)\), desarrollado en su §11. [Kontsevich–Pestun–Tschinkel, Proposición 29](https://arxiv.org/pdf/1902.09894).

Estas referencias no resuelven automáticamente la torsión de \(B_2(C_p)\) ni la estructura integral de sus módulos.

**5.2. Parte de la información sobre torsión dihedral ya tiene una cota teórica**

**LEÍDO.** El Teorema 2.1 de Kresch–Tschinkel demuestra que
\[
[a,0]+[-a,0]
\]
es anulado por \((p^2-1)/24\) para \(p\ge7\). El Lema 2.3 demuestra su independencia de \(a\). [Kresch–Tschinkel, §2](https://arxiv.org/pdf/2012.04146).

Esto proporciona herramientas concretas para revisar S1–S5 de R5. No confundí ese anulador con un orden exacto: ese paso sigue faltando.

**5.3. \(B_4(C_{43})\) no debe presentarse como descubrimiento bibliográfico nuevo**

La introducción de KPT ya registra experimentalmente rango racional uno para \(B_4(C_{27})\) y \(B_4(C_{43})\). Una nueva comprobación exacta puede fortalecer la evidencia, pero no establece novedad del fenómeno. [KPT, introducción, p. 2](https://arxiv.org/pdf/1902.09894).

**5.4. Las versiones de TYZ no son intercambiables sin aclaración**

La versión arXiv v1 y la versión de mayo de 2022 usan convenciones distintas respecto de los símbolos triviales. Además, la Proposición 6.2 de v1 no aparece como tal en la copia posterior consultada.

Mis resultados de producto se han formulado para la convención reducida solicitada y la fórmula de v1. No afirmo que el anillo completo posterior, con su sector trivial, tenga multiplicación cero.

**5.5. Qué no está demostrado aquí**

- No establecí prioridad bibliográfica internacional de la identificación binaria.
- No probé la fórmula integral de \(BC_2(D_p)\).
- No construí generadores uniformes de la torsión para primos impares.
- No probé la conjetura para \(p=3\).
- No clasifiqué extensiones integrales para todos los primos.
- No ejecuté `lake build`; ningún resultado nuevo de este informe lleva la etiqueta **PROBADO-Lean**.
- No revalidé todos los certificados existentes ni leí íntegramente todos los archivos de las carpetas indicadas. Contrasté las secciones relevantes de los informes solicitados, el mapa de confianza, la presentación Julia y las salidas pertinentes.

**5.6. Balance de novedad**

La contribución defendible de este informe es una **prueba uniforme de una conjetura interna del proyecto**, con base explícita y consecuencias para toda una familia. El certificado de no escisión añade una prueba pequeña de una afirmación experimental previamente justificada de manera insuficiente.

La formulación prudente para el trabajo del curso es:

> «Demostramos el patrón de Steinberg observado experimentalmente para los grupos elementales abelianos de exponente 2, y deducimos las componentes graduadas y la multiplicación del anillo reducido correspondiente. No reclamamos prioridad bibliográfica sin revisión adicional».

Codex session ID: 01a1af4b-39be-7f40-bde9-b85bcb5e429e
Resume in Codex: codex resume 01a1af4b-39be-7f40-bde9-b85bcb5e429e
