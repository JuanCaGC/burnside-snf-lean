# Arbitraje de Codex (GPT) del informe teórico de Claude: informe tal como se recibió

> **Procedencia:** salida de otra IA (OpenAI Codex), copiada tal cual el 2026-11-06 de su mensaje final (su sandbox no escribe archivos). Arbitra `docs/reports/research_theory_claude.md`. **Revisión de una IA sobre el trabajo de otra IA: no hay revisión humana ni verificación en Lean.** La primera ejecución de esta tarea quedó colgada ~11 h y se reanudó sobre el mismo hilo (tarea `task-mw57m5tw-e1nl6r`).

# Informe de arbitraje del informe de Claude

**Veredicto global: SOBRE VIVE CON ARREGLOS.** Los Teoremas A, 1 y C sobreviven como resultados de matemática ordinaria para las convenciones operativas del repositorio. El Teorema B sobrevive añadiendo explícitamente \(p\ge5\). La reducción del anillo y el resultado de cuadrado cero sobreviven para la parte **no trivial**, corrigiendo los idempotentes. **No acepto como demostrada la presentación polinómica general de §5(b): falta probar que las relaciones propuestas generan todo el núcleo.**

La cota inferior de C6 sobrevive después de corregir los coeficientes y completar la identidad de apartamentos. Además, se puede cerrar el argumento de E2 para \(n\ge2\) usando los enunciados integrales precisos de Church–Putman y Miller–Patzt–Putman. **E2, escrito “para todo \(n\)”, es falso en \(n=1\).**

La investigación bibliográfica del informe es insuficiente: omite resultados pertinentes de Kresch–Tschinkel y Zhang. No encontré publicada la fórmula integral completa con la extensión cíclica conservada, pero **no certifico su novedad**.

No modifiqué archivos. Por las restricciones del entorno, entrego aquí el informe completo. «COMPLETO» significa que reconstruí el argumento matemático; **no significa revisión humana ni verificación en Lean**.

## 1. Convenciones: diferencias que cambian los resultados

### 1.1. El objeto efectivamente arbitrado

Uso \(B_n(H)\) con símbolos de longitud \(n\) que generan \(H^\vee\), permitiendo ceros, y relaciones:

- **(O):** permutar entradas.
- **(D):** sustituir una repetición no nula por un cero.
- **(V):** anular un símbolo con dos entradas no nulas opuestas, en posiciones distintas.
- **(B):** para dos entradas no nulas distintas, sumar los dos símbolos obtenidos por sustracción.

En particular, **(B) también se impone cuando las entradas son opuestas**. Imponer solamente (V) en esos casos produce otro grupo.

Para \(BC_n(G)\), la especificación del repositorio excluye \(H=1\), utiliza listas no vacías de caracteres no nulos y contiene el término correctivo \(\Theta_2\). El objeto \(BC'_n(G)\), utilizado después de la transformación de Möbius, tiene relaciones distintas. La identificación entre ambos debe citarse o demostrarse; no es una igualdad de presentaciones.

### 1.2. La versión de 2024 cambia la lectura de \(BC\)

La versión fechada el **15 de enero de 2024** separa correctamente el caso diagonal de (B) y admite símbolos con \(H=1\) y lista vacía. Distingue la contribución trivial de la no trivial. No es suficiente decir que es idéntica a arXiv v1 porque coincidan las frases sobre la fórmula experimental. [Tschinkel–Yang–Zhang, versión de 2024](https://zhijiazhangz.github.io/bcn.pdf).

Consecuencia concreta: para \(D_p\), \(p\) impar, hay cuatro clases de conjugación de subgrupos, representadas por
\[
1,\quad C_2,\quad C_p,\quad D_p.
\]
Por tanto, bajo la convención que conserva los símbolos triviales,
\[
BC_2^{\mathrm{completo}}(D_p)
\cong \mathbb Z^4\oplus BC_2^{\mathrm{no\ trivial}}(D_p).
\]

Así, para \(p=5\):

\[
BC_2^{\mathrm{repo}}(D_5)=(\mathbb Z/2)^2,
\qquad
BC_2^{\mathrm{completo}}(D_5)=\mathbb Z^4\oplus(\mathbb Z/2)^2.
\]

**La fórmula de Claude no vale para el objeto completo de esa versión sin añadir esos sumandos.**

También cambia la afirmación sobre el anillo: los símbolos \((1,G,())\) en grados positivos tienen productos no nulos. El cuadrado cero corresponde a la parte no trivial, no al anillo completo que los conserva.

### 1.3. Otras distinciones necesarias

1. En §3.0, para \(N\) compuesto, «no ambos cero» debe sustituirse por
   \[
   \gcd(a,b,N)=1.
   \]
   Por ejemplo, \((2,2)\) módulo \(4\) es no nulo pero no genera. Las construcciones posteriores de Claude sí utilizan primitividad.

2. \(M'\), \(Z=M'_\tau\) y \(Q=B_2(C_N)/(-1)\) son objetos distintos. En particular,
   \[
   x_{a,a}=2e_a\quad\text{en }Z,
   \qquad
   [a,a]=[a,0]\quad\text{en }B_2.
   \]
   Confundirlos pierde precisamente información integral de orden \(2\).

3. La parte negativa para la **negación simultánea** no debe identificarse sin explicación con los grupos \(B_n^-\) o \(M_n^-\) definidos mediante antisimetría en una coordenada.

4. \(R_H=\bigoplus_{n\ge1}B_n(H)\) no tiene el grado cero de un anillo polinómico unitario. Las presentaciones polinómicas de §5 deben referirse a \(\mathbb Z\oplus R_H\), o a su ideal de aumentación.

5. La presentación de Hassett–Kresch–Tschinkel exige generación y distingue expresamente el caso de entradas iguales. Su Proposición 2.1 reduce las relaciones de blow-up generales a las binarias; respalda estas convenciones, pero no autoriza a identificar cualquier cociente de símbolos con \(BC\). [Hassett–Kresch–Tschinkel, §2](https://arxiv.org/pdf/2010.08902).

## 2. Tabla de veredictos

Los veredictos siguientes se refieren al texto presentado. Cuando cierro un hueco, lo indico expresamente.

| Paso o afirmación | Veredicto | Motivo |
|---|---|---|
| §3.0: presentación para \(N\) compuesto | **ERROR de formulación** | «No ambos cero» no implica generación. Corregir por primitividad. |
| §3.1: reducción dihedral | **COMPLETO** | Para el modelo no trivial, usando Teorema 5.2/Lema 5.1 y clasificación de subgrupos. |
| Lema 3.1: \(Q\hookrightarrow Z\), cociente elemental | **COMPLETO** | Las relaciones nuevas tienen coeficientes \(-2\) independientes en los \(e_a\). |
| Lema 3.2: identidades, libertad y transitividad | **COMPLETO** | Verificado algebraicamente; \(N\ge4\) es esencial. |
| Teorema A | **COMPLETO** | El argumento del grafo determina exactamente el orden de \(Y\). |
| Resumen: signo de \(E-2F\) | **ERROR** | \(E-2F=-n/6\), no \(+n/6\). No cambia el grupo cíclico. |
| Lema 3.3: conteos de reflexión | **COMPLETO** | Incluidos los extremos distintos y disjuntos de las aristas \(\alpha\). |
| Lema 3.4: cálculo de Tate y tipos de retículos | **COMPLETO** | La aplicación de incidencia es inyectiva en los puntos fijos. |
| Proposición 3.5: inyección de \(\langle Y\rangle\) en coinvariantes | **COMPLETO** | \(H_1(C_2;L)=0\) para los tipos presentes. |
| Proposición 3.5: \(2e=Y\Rightarrow\operatorname{ord}(e)=2m\) | **HUECO, cerrado aquí** | Falta usar que \(\pi(e)\ne0\), especialmente cuando \(m\) es impar. |
| §3.6: tipo de \(\operatorname{tors}Q\) | **HUECO de exposición, cerrado aquí** | Requiere justificar la clasificación de la extensión y tratar \(N=4\). |
| Funcional de signos para \(N\) impar | **COMPLETO** | Respeta todas las relaciones interiores, incluidas las antipodales. |
| Raíz de \(Y\) para \(N\) par | **COMPLETO** | \(2y_{1,N/2}=Y\); el borde \(N=4\) se verifica aparte. |
| Teorema 1 | **COMPLETO con convención explícita** | Fórmula correcta para \(BC^{\mathrm{repo}}=BC^{\mathrm{no\ trivial}}\). |
| Teorema C | **COMPLETO con los arreglos anteriores** | Válido para todo \(N\ge4\). |
| Comparación con B2q | **COMPLETO** | La igualdad es algebraica para todo \(N\ge5\), no solo los 126 casos. |
| Teorema B, tal como está escrito | **ERROR de dominio** | Debe añadir \(p\ge5\). \(p=3,\Delta=\{\pm1\}\) cumple las condiciones escritas pero da parámetros fraccionarios. |
| Teorema B, con \(p\ge5\) | **COMPLETO** | Mismo argumento; el promedio impar preserva \(f(Y)=1\). |
| Comparación con KT Prop. 4.3 | **COMPLETO como comparación de estructuras** | Es necesario matar \(Y\). No verifiqué una identificación canónica completa de ambos cocientes. |
| C2: descomposición tras invertir \(2\) | **COMPLETO** | Proyectores \((1\pm\iota)/2\). |
| C2: rango negativo y ausencia de torsión impar | **HUECO en el informe, cerrado aquí para primos** | Se deduce de un lema publicado de Kresch–Tschinkel omitido en la búsqueda. |
| Proposición 5.1: descomposición del anillo | **COMPLETO con corrección** | Válida para la parte no trivial y el producto transportado. |
| Fórmula escrita de los idempotentes | **ERROR** | La inversión de Möbius está en la dirección equivocada. |
| §5(a): \(p=2\), cuadrado cero | **COMPLETO para la parte no trivial** | Argumento por grados. Falso para el anillo completo de 2024. |
| §5(b): presentación polinómica general | **HUECO** | Se prueban relaciones necesarias, no que generen todo el núcleo. |
| §5(b): ejemplo \(p=3\) | **COMPLETO tras corregir la unidad** | Presenta \(\mathbb Z\oplus R_{C_3}\). |
| §5(c): dimensión combinatoria y nilpotencia | **COMPLETO con convención de aumentación** | El ideal positivo está generado en grado uno para \(C_p\). |
| C6: epimorfismo integral escrito | **ERROR** | Debe tensorizarse con \(\mathbb C\); el carácter toma valores complejos. |
| C6: identidad de apartamentos | **HUECO, cerrado aquí** | La relación se verifica sobre el campo finito, sin transferirla por analogía desde \(\mathbb Q\). |
| C6: cota y multiplicidades complejas | **COMPLETO tras la corrección** | Suryecciones a irreducibles distintos y semisimplicidad. |
| C3/E2 «para todo \(n\)» | **ERROR** | \(B_1(C_2)=\mathbb Z\). |
| §6.2: E2 para \(n\ge2\) | **HUECO reconocido, cerrado aquí con fuentes precisas** | Presentación integral y coinvariantes, incluyendo orientación. |
| Apéndice A: «scripts pegados» | **ERROR documental** | Contiene descripciones, no los scripts anunciados. |
| «KPT ya demuestra \(B_4(C_{43})=\mathbb Z\)» | **ERROR** | El rango racional uno no excluye torsión integral. |
| Novedad de la fórmula integral completa | **NO PUDE VERIFICAR** | No encontré antecedente, pero la búsqueda no permite certificar prioridad. |

## 3. Reconstrucción de los Teoremas A, 1 y C

### 3.1. Teorema A: argumento integral completo

Supóngase \(H\ne\varnothing\), finito, con \(\sigma,J\) libres de órdenes \(3,2\), y acción conjunta transitiva. Sean
\[
F=|H|/3,\qquad E=|H|/2,\qquad m=|H|/6.
\]

Las relaciones originales equivalen a
\[
x_h+x_{Jh}=Y,\qquad
\sum_{h\in t}x_h=2Y
\]
para cada triángulo \(t\). La independencia de \(Y\) respecto del triángulo sigue de la conexidad del grafo.

Elegida una orientación por arista,
\[
M'=\operatorname{coker}\!\left(
\rho:\mathbb Z^F\longrightarrow\mathbb Z^E\oplus\mathbb Z
\right),
\]
con
\[
\rho(f)=(\delta f,\ell(f)),\qquad \ell(\mathbf1)=-m.
\]

Aquí \(\delta\) es el coborde de un grafo conexo. Un árbol generador demuestra que
\[
\ker\delta=\mathbb Z\mathbf1,\qquad
\operatorname{coker}\delta\cong\mathbb Z^{E-F+1}.
\]

La proyección a \(\operatorname{coker}\delta\) tiene núcleo generado por \(Y\). Una relación \(kY=0\) exige
\[
\rho(f)=(0,k).
\]
Entonces \(f=t\mathbf1\), y necesariamente \(k=-tm\). Recíprocamente, \(mY=0\).

Por tanto,
\[
0\longrightarrow\mathbb Z/m
\longrightarrow M'
\longrightarrow\mathbb Z^{E-F+1}
\longrightarrow0.
\]
El cociente libre permite escindir:
\[
\boxed{M'\cong\mathbb Z^{m+1}\oplus\mathbb Z/m.}
\]

Esto prueba el orden **exacto** de \(Y\), sin dejar implícito el argumento de saturación.

### 3.2. Acción y conteos

Sobre \(P_N/\{\pm1\}\),
\[
\sigma=\begin{pmatrix}0&1\\-1&1\end{pmatrix},
\quad
J=\begin{pmatrix}0&-1\\1&0\end{pmatrix},
\quad
J\sigma=\lambda,\quad J\sigma^{-1}=-\mu.
\]
El signo desaparece precisamente porque se trabaja módulo negación simultánea.

La libertad falla únicamente en los niveles pequeños pertinentes: los posibles puntos fijos de \(\sigma\) fuerzan \(N\mid3\), y los de \(J\), \(N\mid2\). Para \(N\ge4\) no existen. La transitividad procede de completar un vector primitivo a una matriz de determinante uno y de la generación por matrices elementales.

Para la reflexión:

\[
\alpha=\varphi(N)/2,\qquad
\beta=
\begin{cases}
\varphi(N)/2&N\text{ impar},\\
\varphi(N)&4\mid N,\\
3\varphi(N)/2&N\equiv2\pmod4.
\end{cases}
\]

Hay \(\varphi(N)\) vértices fijos. Cada uno contiene exactamente una media-arista fija, de modo que las aristas \(\alpha\) emparejan vértices fijos con soportes disjuntos. Los extremos son distintos: el triángulo de \((u,u)\) contiene \((u,u),(u,0),(0,-u)\), y no contiene su pareja antidiagonal para \(N\ge4\).

Esta última comprobación es necesaria para la inyectividad utilizada en Tate.

### 3.3. Tate y coinvariantes

Las sucesiones de cadenas del grafo dan
\[
\widehat H^0(B_0)\cong\mathbb F_2^{\varphi-1},
\qquad
\widehat H^1(B_0)=0.
\]

La incidencia de las \(\alpha\)-aristas es inyectiva sobre \(\mathbb F_2\), por sus soportes disjuntos. Así,
\[
\widehat H^0(H_1)=0,\qquad
\dim\widehat H^1(H_1)=b=\varphi/2-1+\beta.
\]

La clasificación de retículos de una involución da
\[
H_1\cong\mathbb Z_-^b\oplus\mathbb Z[C_2]^c,
\qquad
c=(m+1-b)/2.
\]
La dualización conserva estos tipos.

Como \(H_1(C_2;\mathbb Z_-)=H_1(C_2;\mathbb Z[C_2])=0\), el paso a coinvariantes conserva la inyección de \(\mathbb Z/m\). En consecuencia,
\[
0\longrightarrow\mathbb Z/m\langle Y\rangle
\longrightarrow \operatorname{tors}Z
\longrightarrow(\mathbb Z/2)^b
\longrightarrow0.
\]

**Arreglo del orden de \(e\).** Se tiene \(2e=Y\), y además \(\pi(e)\ne0\) en \(Z/Q\). Por ello \(\operatorname{ord}(e)\) es par. Junto con \(\operatorname{ord}(2e)=m\), esto fuerza \(\operatorname{ord}(e)=2m\).

Para cualquier \(t\in\operatorname{tors}Z\), \(2t=kY=2ke\). Entonces \(t-ke\) tiene orden divisor de \(2\). Se obtiene
\[
\operatorname{tors}Z\cong
\mathbb Z/(2m)\oplus(\mathbb Z/2)^{b-1}.
\]

No basta, en abstracto, afirmar que \(2e=Y\) y detenerse ahí.

### 3.4. Paso de \(Z\) a \(Q\)

La presentación del Lema 3.1 demuestra
\[
Q\hookrightarrow Z,\qquad Z/Q\cong(\mathbb Z/2)^{\varphi/2}.
\]
Los \(e_a\) son torsión y sus imágenes generan ese cociente. Por tanto,
\[
|\operatorname{tors}Q|=m\,2^{b-\varphi/2}.
\]

Para \(N\ge5\), \(m\) es par. La clasificación de grupos abelianos finitos, aplicada a
\[
\operatorname{tors}Q/\langle Y\rangle
\]
elemental, reduce la estructura a decidir si \(Y\) es divisible por \(2\) en \(Q\).

- **\(N\) impar:** el funcional de signos del informe está bien definido y toma valor \(1\) en \(Y\). Luego \(Y\notin2Q\); el factor generado por \(Y\) se separa.
- **\(N\) par:** \(2y_{1,N/2}=Y\), por lo que aparece un factor de orden \(2m\).

El nivel \(N=4\), donde \(m=1\), requiere separarse del argumento anterior. La presentación se reduce a un generador \(y_{1,2}\) con relación \(2y_{1,2}=0\); una asignación no nula a \(\mathbb F_2\) muestra que no desaparece. Así \(Q_4=\mathbb Z/2\), como predice C.

Queda demostrado:
\[
\boxed{
Q_N\cong
\begin{cases}
\mathbb Z^{r_N}\oplus\mathbb Z/m\oplus(\mathbb Z/2)^{\beta-1},
&N\text{ impar},\\
\mathbb Z^{r_N}\oplus\mathbb Z/(2m)\oplus(\mathbb Z/2)^{\beta-2},
&N\text{ par},
\end{cases}}
\]
donde
\[
m=\frac{N^2}{12}\prod_{\ell\mid N}(1-\ell^{-2}),
\qquad
r_N=\frac{m+2-\varphi(N)/2-\beta}{2}.
\]

### 3.5. Teorema 1 y comparación de rangos

Para \(N=p\ge5\) primo,
\[
m=\frac{p^2-1}{12},\quad b=p-2,\quad
r_p=\frac{(p-5)(p-7)}{24}.
\]
Por tanto,
\[
\boxed{
BC_2^{\mathrm{repo}}(D_p)
\cong
\mathbb Z^{(p-5)(p-7)/24}
\oplus(\mathbb Z/2)^{(p-3)/2}
\oplus\mathbb Z/((p^2-1)/12).}
\]

También sobreviven \(y_{a,a}=Y\) y el orden exacto de esta clase.

La comparación con B2q puede escribirse como identidad general. Para \(N\ge5\), usando
\[
g(X_1(N))=1+\frac{|P_N|}{24}-\frac{c(N)}2,
\]
se obtiene
\[
r_N=g(X_1(N))+\frac{c(N)-\varphi(N)}2-\delta(N),
\]
con los tres valores de \(\delta\) de R3. El cálculo de 126 casos es un control de esta identidad, no su demostración.

## 4. Teorema B

Debe comenzar:

> Sea \(p\ge5\) primo y \(\Delta\le\mathbb F_p^\times\), con \(-1\in\Delta\), \(3\nmid|\Delta|\) y \(4\nmid|\Delta|\).

Sin \(p\ge5\), \(p=3,\Delta=\{\pm1\}\) es un contraejemplo a la formulación: satisface las condiciones escritas y produce \(n/6=2/3\).

Con la corrección, sean
\[
d=|\Delta|,\quad k=(p-1)/d,\quad
m_\Delta=(p^2-1)/(6d).
\]
Los conteos dan \(\alpha=\beta=k\), \(2k\) vértices fijos y \(b=2k-1\).

El funcional necesario se construye explícitamente:
\[
F=\sum_{u\in\Delta/\{\pm1\}} f\circ u.
\]
Es \(\Delta\)-invariante y
\[
F(Y)=|\Delta/\{\pm1\}|\equiv1\pmod2.
\]
No hace falta invocar Maschke sin mostrar este paso.

Resulta
\[
B_2(C_p)/\Delta\cong
\mathbb Z^{\,1+(p^2-1)/(12d)-(p-1)/d}
\oplus\mathbb Z/m_\Delta
\oplus(\mathbb Z/2)^{k-1}.
\]

La comparación con Kresch–Tschinkel debe hacerse **después de matar \(Y\)**. Su Proposición 4.3 trata un cociente diferente; la coincidencia de grupos obtenidos no identifica automáticamente las presentaciones originales. [Kresch–Tschinkel, *Birational types of algebraic orbifolds*](https://arxiv.org/pdf/1910.07922).

## 5. Parte impar: una omisión bibliográfica que permite cerrar C2 para primos

La descomposición por negación simultánea sobre \(R=\mathbb Z[1/2]\) es correcta:
\[
B_2(C_p)_R=Q_{p,R}\oplus B_{2,R}^{\iota=-1}.
\]

El Lema 2.2 de Kresch–Tschinkel demuestra
\[
[a,b]+[a,-b]=[a,0]
\]
para \(a,b\ne0\) módulo \(p\). Su prueba es una inducción corta usando dos relaciones binarias; no es una conjetura. [Kresch–Tschinkel, *Arithmetic properties of equivariant birational types*](https://arxiv.org/pdf/2012.04146).

En la parte negativa, escribiendo \(x_a=[a,0]\), la simetría y la negación simultánea dan
\[
2[a,b]=x_a+x_b,\qquad x_{-a}=-x_a.
\]
Así, las \(x_a\), con un representante por pareja \(\{\pm a\}\), generan sobre \(R\).

Son independientes: para cualquier función impar \(h\), la asignación
\[
[a,b]\longmapsto h(a)+h(b)\quad(a,b\ne0),
\qquad
[a,0]\longmapsto2h(a)
\]
respeta (D), (V) y (B). Estas aplicaciones separan los generadores.

Por tanto,
\[
\boxed{B_{2,R}^{\iota=-1}\cong R^{(p-1)/2}.}
\]

En combinación con el Teorema 1, esto demuestra que la torsión impar de \(B_2(C_p)\) es cíclica de orden
\[
\operatorname{odd}\!\left(\frac{p^2-1}{24}\right).
\]

El informe deja abierto un punto que se cierra con una fuente de 2020 y su propio teorema. No extiendo este argumento a \(N\) compuesto: allí la identidad utilizada necesita otra justificación.

## 6. Problema 6.1: anillo

### 6.1. Descomposición e idempotentes

La fórmula de producto que Claude cita como Proposición 6.2 corresponde a la versión antigua; no debe citarse con ese número como si permaneciera igual en la versión de 2024. Para el modelo no trivial, la fórmula puede reconstruirse transportando el producto mediante la inversión de Möbius: componentes con distinto \(H\) se anulan; con el mismo \(H\), se intersectan los \(Y\) y se concatenan caracteres.

Así se obtiene
\[
BC'_{>0}(G)\cong
\bigoplus_{0\ne H\le G}
\mathbb Z[\operatorname{Sub}_{\ge H}(G),\cap]\otimes R_H.
\]

**La fórmula de los idempotentes del informe es falsa.** En una cadena \(H<G\), propone
\[
e_H=[H]-[G].
\]
Pero
\[
e_H^2=[G]-[H]=-e_H\ne e_H.
\]

La corrección es
\[
\boxed{e_Y=\sum_{H\le X\le Y}\mu(X,Y)[X].}
\]
En efecto, la aplicación
\[
[Y]\longmapsto\bigl(\mathbf1_{K\le Y}\bigr)_{K\ge H}
\]
es multiplicativa para la intersección y su matriz es triangular unipotente. Identifica el álgebra con \(\prod_{Y\ge H}\mathbb Z\).

La descomposición final de Claude sobrevive.

### 6.2. Cuadrado cero para \(p=2\)

Para \(H=\mathbb F_2^m\), \(m>0\):

- \(B_a(H)=0\) si \(a<m\), por generación.
- \(B_a(H)=0\) si \(a>m\), por el argumento de dependencias de R5 en característica \(2\).

Todo producto potencialmente no nulo tiene factores de grados \(a,b\ge m\), y cae en grado
\[
a+b\ge2m>m.
\]
Por tanto, \(R_H^2=0\) y la suma de estos anillos tiene producto cero.

**Aceptado para la parte no trivial.** No vale para la contribución \(H=1\) de la versión de 2024.

### 6.3. Presentación polinómica: hueco pendiente

Las relaciones cuadráticas y cúbicas escritas por Claude sí se cumplen. También hay sobreyectividad: usando (D), cada cero puede sustituirse por una repetición de alguna entrada no nula.

Falta demostrar la inyectividad de la aplicación desde el cociente polinómico. En particular, hay que controlar las relaciones de blow-up con ceros adicionales después de eliminarlos mediante (D).

Un ejemplo de relación que debe probarse consecuencia del ideal propuesto es
\[
X_a^2X_b-
X_{a-b}^2X_b-
X_a^2X_{b-a}=0,
\qquad a,b\ne0,\ a\ne b,
\]
procedente de aplicar (B) a \((0,a,b)\) y rellenar el cero de cada término.

El informe no demuestra esa estabilidad del procedimiento, ni su versión con más ceros. Los controles finitos no sustituyen ese argumento.

**Arreglo seguro:** afirmar por ahora una sobreyección; o añadir explícitamente todas las relaciones obtenidas al rellenar ceros, demostrando la independencia de la elección. La presentación finita anunciada sigue siendo **HUECO**, no ERROR demostrado.

Para \(p=3\), sí se verifica directamente
\[
\mathbb Z\oplus R_{C_3}\cong\mathbb Z[x,y]/(xy,x^2+y^2).
\]
Las relaciones implican \(x^3=y^3=0\), con grados \(1,2,1\).

La igualdad entre dimensión combinatoria más uno e índice de nilpotencia sobrevive: para \(C_p\), el ideal positivo está generado en grado uno, luego
\[
I^k=\bigoplus_{n\ge k}R_n.
\]
Este argumento no necesita la presentación polinómica finita pendiente.

## 7. C6: cota inferior, y §6.2: E2

El informe sitúa la cota inferior desarrollada en §6.1, aunque C6 remite a §6.2. Revisé ambos argumentos.

### 7.1. Cota inferior corregida

El enunciado correcto es una suryección de representaciones complejas:
\[
B_n(\mathbb F_p^n)\otimes\mathbb C
\twoheadrightarrow
\operatorname{St}_n(\mathbb F_p)_\mathbb C
\otimes(\chi\circ\det).
\]

En grado igual al rango, todos los generadores son bases. No aparecen relaciones (D) o (V).

Para una base \(v\), sea \(A(v)\) su ciclo de apartamento orientado. La identidad necesaria se obtiene subdividiendo en el plano generado por \(v_1,v_2\), introduciendo la recta de \(v_1-v_2\). En rango dos es literalmente
\[
[\langle v_1\rangle]-[\langle v_2\rangle]
=
([\langle v_1\rangle]-[\langle v_1-v_2\rangle])
+
([\langle v_1-v_2\rangle]-[\langle v_2\rangle]).
\]
En rango mayor, la expansión alternada de las banderas cancela los términos interiores de la misma subdivisión. Así,
\[
A(v)=A(v_1-v_2,v_2,\ldots)+A(v_1,v_2-v_1,\ldots).
\]

Los tres determinantes coinciden. Además, una permutación multiplica el apartamento por su signo y el factor \(\chi(\det v)\) por el mismo signo cuando \(\chi(-1)=-1\). La aplicación respeta (O) y (B). Es sobreyectiva porque los apartamentos generan Steinberg.

Usando irreducibilidad y no isomorfía de los distintos giros de Steinberg, junto con semisimplicidad sobre \(\mathbb C\), se obtiene
\[
\boxed{
\operatorname{rank}B_n(\mathbb F_p^n)
\ge\frac{p-1}{2}\,p^{n(n-1)/2}.}
\]

Debe fijarse la acción sobre el espacio de **caracteres**. Si se utiliza la acción contragrediente procedente del grupo original, el giro por determinante se invierte.

### 7.2. E2: cierre para \(n\ge2\)

No es correcto deducir información integral de torsión de una identificación meramente racional de KPT.

La presentación integral de Church–Putman tiene generadores dados por bases de \(\mathbb Z^n\), con relación de tres términos, invariancia por cambios individuales de signo y antisimetría por permutaciones. [Church–Putman, Teorema B](https://msp.org/gt/2017/21-2/gt-v21-n2-p07-s.pdf).

Sean
\[
K=\ker(GL_n(\mathbb Z)\to GL_n(\mathbb F_2)),
\quad
K^+=\Gamma_n(2),
\quad
E=(\operatorname{St}_n(\mathbb Q)\otimes\mathrm{or})_K.
\]

Normalizando el generador de una base integral \(v\) por
\[
s(v)=\det(v)\,A(v)\otimes1,
\]
la acción de \(K\) identifica exactamente bases con la misma reducción módulo \(2\). Las relaciones se transforman en:

- simetría por permutaciones;
- relación binaria de blow-up;
- \(2s=0\), por cambiar el signo de una columna.

La última ya vale en \(B_n(\mathbb F_2^n)\), \(n\ge2\). Para los tres símbolos asociados a \(a,b,a+b\), las relaciones dan
\[
x=y+z,\quad y=x+z,\quad z=x+y,
\]
y por tanto \(2x=2y=2z=0\). Se identifica \(E\) con \(B_n(\mathbb F_2^n)\).

El Teorema A de Miller–Patzt–Putman es un resultado **integral sobre coinvariantes de Steinberg**, y es isomorfismo para \(p\le5\). Su Proposición 3.16 identifica el edificio cociente; para \(p=2\), las orientaciones adicionales desaparecen. [Miller–Patzt–Putman](https://academicweb.nd.edu/~andyp/papers/LeeSzczarba.pdf).

En consecuencia,
\[
(\operatorname{St}_n(\mathbb Q))_{K^+}
\cong\operatorname{St}_n(\mathbb F_2).
\]
El elemento \(\operatorname{diag}(-1,1,\ldots,1)\) actúa trivialmente en el edificio reducido y por \(-1\) en \(\mathrm{or}\). Sus coinvariantes imponen precisamente módulo \(2\). Resulta
\[
\boxed{
B_n(\mathbb F_2^n)
\cong(\mathbb Z/2)^{2^{n(n-1)/2}},
\qquad n\ge2.}
\]

En cambio,
\[
\boxed{B_1(C_2)=\mathbb Z.}
\]
Por ello, la fórmula de C3 para \(BC_n(C_2^r)\) debe separar \(n=1\):
\[
BC_1^{\mathrm{repo}}(C_2^r)
\cong\mathbb Z^{(2^r-1)S_2(r-1)}.
\]
Para \(n\ge2\), la fórmula elemental propuesta sobrevive.

## 8. Recálculos independientes y auditoría de datos

### 8.1. Método

Construí las presentaciones desde las relaciones operativas, incluyendo ceros, generación y todos los pares de posiciones. Para \(Q_N\), tomé además coinvariantes por negación simultánea. **No generé matrices a partir de las fórmulas que se estaban comprobando.**

La reducción de Smith utilizó únicamente operaciones enteras elementales: eliminación de pivotes unitarios, algoritmo euclídeo y un paso de divisibilidad del bloque restante. No utilicé rangos flotantes.

Estas ejecuciones son comprobaciones independientes, **no certificados Lean**. La implementación del algoritmo tampoco ha sido formalmente verificada.

### 8.2. Resultados para \(Q_N\)

Recalculé \(Q_N\), \(M'_N\) y \(Z_N\) en \(4\le N\le31\). No hubo discrepancias con las fórmulas corregidas. Incluyo fronteras y muestras que distinguen las tres paridades:

| \(N\) | \(Q_N=B_2(C_N)/(-1)\) |
|---:|---|
| 2 | \(0\) |
| 3 | \(\mathbb Z/2\) |
| 4 | \(\mathbb Z/2\) |
| 5 | \((\mathbb Z/2)^2\) |
| 6 | \(\mathbb Z/2\oplus\mathbb Z/4\) |
| 7 | \((\mathbb Z/2)^2\oplus\mathbb Z/4\) |
| 8 | \((\mathbb Z/2)^2\oplus\mathbb Z/8\) |
| 9 | \(\mathbb Z\oplus(\mathbb Z/2)^2\oplus\mathbb Z/6\) |
| 10 | \((\mathbb Z/2)^4\oplus\mathbb Z/12\) |
| 11 | \(\mathbb Z\oplus(\mathbb Z/2)^4\oplus\mathbb Z/10\) |
| 12 | \(\mathbb Z^2\oplus(\mathbb Z/2)^2\oplus\mathbb Z/16\) |
| 13 | \(\mathbb Z^2\oplus(\mathbb Z/2)^5\oplus\mathbb Z/14\) |
| 16 | \(\mathbb Z^3\oplus(\mathbb Z/2)^6\oplus\mathbb Z/32\) |
| 18 | \(\mathbb Z^4\oplus(\mathbb Z/2)^7\oplus\mathbb Z/36\) |
| 23 | \(\mathbb Z^{12}\oplus(\mathbb Z/2)^{10}\oplus\mathbb Z/44\) |
| 26 | \(\mathbb Z^{10}\oplus(\mathbb Z/2)^{16}\oplus\mathbb Z/84\) |
| 31 | \(\mathbb Z^{26}\oplus(\mathbb Z/2)^{14}\oplus\mathbb Z/80\) |

También comprobé por enumeración:

- libertad, transitividad y conteos del grafo para \(4\le N\le60\);
- el funcional de signos para todos los \(N\) impares entre \(5\) y \(199\);
- las 126 identidades aritméticas de B2q para \(5\le N\le130\), con fracciones exactas;
- el módulo ordenado \(M_{\mathrm{ord}}(N)\) para \(5\le N\le25\), coincidiendo con el patrón declarado.

### 8.3. Teorema B

| \((p,d)\) | Smith independiente de \(B_2(C_p)/\Delta\) |
|---|---|
| \((11,10)\) | \(\mathbb Z\oplus\mathbb Z/2\) |
| \((23,22)\) | \(\mathbb Z^2\oplus\mathbb Z/4\) |
| \((29,14)\) | \(\mathbb Z^4\oplus\mathbb Z/2\oplus\mathbb Z/10\) |
| \((31,10)\) | \(\mathbb Z^6\oplus(\mathbb Z/2)^2\oplus\mathbb Z/16\) |

Los cuatro casos coinciden.

### 8.4. Grados mayores y relaciones de suma cero

Añadir todas las anulaciones por subsuma no nula de caracteres de suma cero no cambió los grupos siguientes:

| \(N\) | \(B_3(C_N)\) |
|---:|---|
| 5 | \(0\) |
| 7 | \(\mathbb Z/2\) |
| 8 | \(\mathbb Z/2\) |
| 9 | \(\mathbb Z\) |
| 11 | \(\mathbb Z\oplus\mathbb Z/5\) |
| 12 | \(\mathbb Z^2\oplus(\mathbb Z/2)^2\) |
| 13 | \(\mathbb Z^2\oplus\mathbb Z/7\) |
| 15 | \(\mathbb Z^5\oplus\mathbb Z/2\) |

Esto reproduce A.5. **No demuestra C5 para todos los grupos y grados.**

Otros controles desde las relaciones:
\[
\begin{aligned}
B_1(C_2)&=\mathbb Z,&B_2(C_2)&=0,\\
B_2(C_2^2)&=(\mathbb Z/2)^2,&B_3(C_2^2)&=0,\\
B_3(C_2^3)&=(\mathbb Z/2)^8,&B_4(C_2^3)&=0,\\
B_2(C_3^2)&=\mathbb Z^7,&B_3(C_3^2)&=\mathbb Z^3.
\end{aligned}
\]

Comparé también las piezas homogéneas del cociente polinómico propuesto con \(B_n(C_p)\) para \(p=2,3,5,7,11\) y \(1\le n\le4\). Coinciden. Eso favorece la presentación, pero deja pendiente su prueba general.

### 8.5. Qué respaldan los archivos

- Las **13 filas dihedrales primas entre \(5\) y \(47\)** presentes en `data/bc_table.csv` coinciden con el rango y todos los factores de torsión del Teorema 1.
- R3 informa de **28 primos hasta \(113\)**. Esa cobertura está declarada en el informe; no toda ella está presente en ese CSV.
- R3 contiene los 126 controles aritméticos de B2q. Los reproduje, pero no son 126 cálculos nuevos de Smith.
- Las entradas de característica \(2\) en grado uno respaldan la excepción a E2: para \(r=1,2,3\), los rangos son \(1,6,35\), respectivamente.
- El dato integral \(B_4(C_{43})=\mathbb Z\) aparece en R5, pero no queda respaldado por una entrada completa correspondiente en el CSV inspeccionado. Tampoco lo recalculé.
- El Apéndice A de Claude **no proporciona el código anunciado**. No pude auditar sus ejecuciones originales ni acceder a su carpeta temporal. Mis cálculos reproducen resultados, no la procedencia de sus logs.

## 9. Novedad y bibliografía

### 9.1. Zhang: antecedente integral directamente pertinente

El trabajo de Zhang, iniciado en arXiv en 2024 y publicado en *Journal of Number Theory* en 2025, calcula \(M_2^-(C_N)\), incluidos sus factores de torsión, y estudia los rangos de grupos de símbolos. Es una omisión relevante en el informe. [Zhang, *Modular symbols and equivariant birational invariants*](https://zhijiazhangz.github.io/mod.pdf).

En la notación arbitrada,
\[
Z_N/\langle Y\rangle\cong M_2^-(C_N).
\]
La identificación sale de las relaciones: al matar \(Y\), \(x_{Jh}=-x_h\); combinada con la simetría, esta es la antisimetría en una coordenada. Recíprocamente, esa antisimetría impone negación simultánea trivial y mata \(Y\).

Por ello, **el cálculo de ese cociente y sus rangos no debe presentarse como nuevo**. Lo que la prueba de Claude añade potencialmente es conservar \(Y\), determinar su orden exacto y resolver la extensión y el subgrupo \(Q_N\).

### 9.2. Kresch–Tschinkel y KPT

El trabajo arXiv:2012.04146 ya resuelve comparaciones racionales \(B\to M\), aporta la identidad usada en §5 de este arbitraje y controla la anulación de clases de frontera. Debe incorporarse a la discusión de problemas abiertos. Su cota de anulación no es, por sí sola, una prueba del orden exacto obtenido aquí.

KPT ya registra torsión de órdenes \(3\) y \(19\) para \(p=37\), y rango racional uno para \(B_4(C_{43})\). **La segunda afirmación no implica \(B_4(C_{43})=\mathbb Z\)**: podría existir torsión adicional. La descalificación de la novedad del dato integral de R5 es injustificada. [Kontsevich–Pestun–Tschinkel](https://arxiv.org/pdf/1902.09894).

### 9.3. Búsqueda realizada y límites

Busqué combinaciones de:

- fórmula dihedral y su demostración;
- torsión integral de \(B_2(C_N)\);
- símbolos de Manin, Farey y característica de Euler;
- trabajos posteriores sobre grupos de Burnside combinatorios;
- citas y títulos relacionados con Tschinkel–Yang–Zhang y Zhang;
- tesis sobre estos grupos.

Examiné las fuentes anteriores y resultados posteriores, incluyendo *Atoms meet symbols*. Localicé la tesis de Nicholas Priebe, *Burnside groups in equivariant birational geometry* (UBC, 2025), pero el acceso al contenido completo quedó bloqueado; solo pude verificar sus metadatos. [Registro de la tesis](https://open.library.ubc.ca/soa/cIRcle/collections/ubctheses/24/items/1.0450034).

**Conclusión de prioridad:** no encontré una publicación que contenga exactamente la estructura integral completa de \(Q_N\) de C, con la extensión cíclica conservada. Eso la deja como **candidata a novedad**, no como novedad certificada. Antes de atribuir prioridad, habría que revisar la tesis completa y contrastar el resultado con los autores pertinentes.

## 10. Qué haría falta para Lean

No basta certificar las matrices de algunos primos.

Para instancias concretas:

1. Fijar el enunciado revisado por el estudiante: parte no trivial, primitividad y todas las relaciones.
2. Demostrar que el enumerador genera exactamente la presentación elegida.
3. Producir y comprobar certificados SNF.
4. Para concluir \(BC_2(D_p)\), justificar el puente desde esa presentación al grupo dihedral.

Para el resultado general:

- Teorema A: grafo conexo, árbol generador, núcleo de incidencia y cálculo integral del orden de \(Y\).
- Lemas de acción y conteo para todo \(N\).
- Descomposición de retículos con involución y sucesiones de homología, o una sustitución explícita por operaciones enteras.
- Funcional de signos y clasificación de las extensiones.
- Transformación de Möbius compatible con el producto, usando los idempotentes corregidos.

Los certificados existentes no prueban automáticamente la fórmula general, ni cierran por sí solos la correspondencia entre matriz y definición matemática. **No ejecuté `lake build` y no atribuyo a Lean ninguno de los resultados reconstruidos aquí.**

## 11. Código mínimo reproducible del control cíclico

Este núcleo construye la presentación desde (O), (D), (V), (B), con ceros y generación. `delta=[1,N-1]` calcula \(Q_N\). Se ejecutó en memoria; no se creó un archivo.

```python
from itertools import combinations_with_replacement
from math import gcd

def snf(A, n):
    A = [r[:] for r in A if any(r)]
    nr, k, ds = len(A), 0, []
    while k < min(nr, n):
        pos = next(((i,j) for i in range(k,nr)
                    for j in range(k,n) if A[i][j]), None)
        if pos is None:
            break
        i,j = pos
        A[k],A[i] = A[i],A[k]
        for row in A:
            row[k],row[j] = row[j],row[k]
        while True:
            restart = False
            for i in range(k+1,nr):
                if A[i][k]:
                    q = A[i][k] // A[k][k]
                    A[i] = [x-q*y for x,y in zip(A[i],A[k])]
                    if A[i][k]:
                        A[k],A[i] = A[i],A[k]
                    restart = True
                    break
            if restart:
                continue
            for j in range(k+1,n):
                if A[k][j]:
                    q = A[k][j] // A[k][k]
                    for row in A:
                        row[j] -= q*row[k]
                    if A[k][j]:
                        for row in A:
                            row[j],row[k] = row[k],row[j]
                    restart = True
                    break
            if restart:
                continue
            bad = next(((i,j) for i in range(k+1,nr)
                        for j in range(k+1,n)
                        if A[i][j] % A[k][k]), None)
            if bad is None:
                break
            i,j = bad
            A[k] = [x+y for x,y in zip(A[k],A[i])]
        ds.append(abs(A[k][k]))
        k += 1
    assert all(ds[i+1] % ds[i] == 0 for i in range(len(ds)-1))
    return n-k, [d for d in ds if d > 1]

def cyclic(N, degree=2, delta=None):
    delta = delta or [1]
    def canon(t):
        return min(tuple(sorted(u*a % N for a in t)) for u in delta)
    S = sorted({canon(t)
                for t in combinations_with_replacement(range(N), degree)
                if gcd(N, *t) == 1})
    ix = {t:i for i,t in enumerate(S)}
    A = []
    def rel(terms):
        row = [0]*len(S)
        for c,t in terms:
            row[ix[canon(t)]] += c
        if any(row):
            A.append(row)
    for t in S:
        for i in range(degree):
            for j in range(i+1, degree):
                a,b = t[i],t[j]
                if a == 0 or b == 0:
                    continue
                if (a+b) % N == 0:
                    rel([(1,t)])
                if a == b:
                    v = list(t)
                    v[i] = 0
                    rel([(1,t),(-1,v)])
                else:
                    v,w = list(t),list(t)
                    v[i],w[j] = (a-b) % N,(b-a) % N
                    rel([(1,t),(-1,v),(-1,w)])
    return snf(A, len(S))

for N in range(2,14):
    print(N, cyclic(N, delta=[1,N-1]))
```

Para los controles mayores utilicé además eliminación previa de pivotes \(\pm1\) en representación dispersa. No cambia el cociente: cada paso resuelve una relación para un generador y lo sustituye en las restantes. El núcleo anterior basta para reproducir las fronteras y los primeros casos sin dependencias externas.

## 12. Lo que queda sin comprobar o sin demostrar

- La generación del núcleo de la presentación polinómica general de §5(b).
- La prioridad bibliográfica de la fórmula integral completa.
- El contenido completo de la tesis de Priebe y una revisión exhaustiva de todos los trabajos citantes.
- Los scripts y logs originales de Claude, ausentes del Apéndice A.
- Una identificación canónica completa con el cociente de KT Prop. 4.3.
- C5 en toda generalidad.
- Los casos con puntos elípticos excluidos por B.
- El cálculo integral \(B_4(C_{43})=\mathbb Z\).
- Las multiplicidades excepcionales sugeridas en §6.3.
- La formalización o certificación Lean de cualquiera de las pruebas generales.

**Decisión editorial:** aceptar el núcleo de §3 tras las correcciones indicadas; reescribir la discusión de convenciones y novedad; corregir §5 y retirar «PROBADO» de su presentación polinómica general; sustituir C6 y E2 por sus enunciados corregidos. El informe contiene resultados que sobreviven al arbitraje, pero no debe aprobarse íntegramente en su forma actual.

Codex session ID: 01a1af6c-8852-71d3-9269-71939eaca393
Resume in Codex: codex resume 01a1af6c-8852-71d3-9269-71939eaca393
