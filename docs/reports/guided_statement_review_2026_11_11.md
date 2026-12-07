# Revisión guiada de definiciones y enunciados con Juan Camilo

Inicio: 11 noviembre 2026. Base: `52765307236a32f4a66724a1c243ff4196fd9251`.
Rama: `codex/review-statements-2026-11-11`.

## Instrucción para futuras sesiones

El usuario pidió asistencia para revisar personalmente definiciones y enunciados Lean y dejar evidencia. Este registro documenta la conversación, NO sustituye la aprobación del estudiante. No inferir aprobación por silencio, por un build exitoso ni por la auditoría anterior. Registrar respuestas y desacuerdos fielmente; diferenciar comprensión de una definición de aceptar que representa el objeto deseado.

No se modificó código Lean. No se ejecutó build: este inicio es lectura y documentación. Se preservan archivos locales preexistentes sin subir. La auditoría previa está en `codex_audit_2026_11_10/README.md`.

## Método

Para cada bloque: leer código actual, traducirlo a matemáticas, distinguir condiciones del tipo de condiciones del enumerador, estudiar ejemplo y frontera, contrastar fuente cuando corresponda, resolver dudas y pedir un veredicto explícito. Estados: pendiente / explicación presentada / discutido / aprobado por el usuario / requiere corrección. Aprobación siempre con fecha y alcance concreto.

Orden previsto: símbolos; relaciones C/V; blow-up y Θ₂; cociente; representación de grupos y caracteres; símbolos y relaciones abstractos; puente general; certificados y resultados concretos. El packet antiguo orienta, pero sus líneas y cobertura están desactualizadas: identificar por archivo y nombre cualificado.

## Bloque 1 — símbolos del modelo

Código leído: `SNFCert/BC/Model.lean`, `SNFCert.BC.Sym`, `GTab.generates`, `GTab.symbolsOfH`, `GTab.symbols` (líneas 22–77 en la base).

Contenido preparado para la primera explicación:

- `Sym` contiene tres listas H, Y, β; no contiene pruebas de que sean subgrupos, estén ordenadas o cumplan condiciones matemáticas. El comentario expresa la intención; el tipo solo almacena datos.
- `symbols` filtra H no trivial y abeliano. `[T.one]` representa el subgrupo trivial mediante el índice del elemento identidad, no necesariamente el numeral 1.
- `symbolsOfH` usa `ysOf H`, caracteres no triviales, longitudes 1,…,n y `generates`; `msets` permite repeticiones. La comprobación detallada de `chars`, `ysOf`, `charSpan` y sus puentes queda para otro bloque.
- Matemáticamente se intenta enumerar triples (H,Y,β), con H abeliano no trivial, H≤Y≤Z_G(H), β una lista sin orden de 1 a n caracteres no triviales que generan H dual.
- Pertenecer a la lista de generadores no significa sobrevivir al cociente por las relaciones.
- Para n=0 no se enumeran símbolos. La convención matemática externa y su aceptación por el usuario están pendientes; no se adopta silenciosamente la del paper posterior.

Estado: explicación inicial preparada; **ningún enunciado aprobado por el usuario**. Falta su primera respuesta.

Ejercicio propuesto: G=H=Y=C₂, n=2, χ el único carácter no trivial. Determinar si β=[χ,χ] se incluye como generador y si se admite β vacía, justificando con las condiciones del enumerador. No confundir todavía con el valor de esas clases tras imponer relaciones.

## Decisiones y aprobaciones

Ninguna todavía. La única decisión expresada por el usuario es iniciar esta revisión asistida y guardar evidencia para otras sesiones.

## Intercambio 1 — qué contiene β

El usuario identifica el carácter no trivial de C₂ como el signo y escribe «β=[χ,χ] = 1», indicando que no comprende bien qué entra en β. Identificación del carácter correcta; hay que distinguir la lista de su producto. No se registra aprobación del bloque.

Explicación de seguimiento: β almacena caracteres completos, no sus valores ni su producto. Para C₂={e,s}, χ(e)=1 y χ(s)=−1 en notación multiplicativa. [χ,χ] tiene dos entradas aunque χ·χ sea el carácter trivial. Con n=2, [χ] y [χ,χ] cumplen la condición de generación; la lista vacía se excluye por longitud. Después, la relación V mata la clase del símbolo con [χ,χ], porque dos posiciones contienen caracteres cuyo producto es trivial (suma cero en notación aditiva). Eso no identifica la lista β con 1. Pendiente comprobar comprensión mediante el ejemplo de C₃.

## Intercambio 2 — dual de un grupo abeliano finito

El usuario recuerda correctamente que un grupo abeliano finito es isomorfo a su grupo de caracteres y concluye que [χ,χ²] se incluye en el ejemplo C₃. Respuesta correcta para χ de orden 3 y n=2. Se precisa que el isomorfismo con el dual complejo/Circle no es en general canónico y que las entradas siguen siendo funciones. La razón concreta de admisibilidad es: dos entradas no triviales, longitud permitida y generación del dual. Su producto trivial no impide enumerar el símbolo; V anula después su clase.

Progreso: respuesta correcta al ejemplo C₃; no equivale todavía a aprobación explícita de las definiciones Lean. Siguiente comprobación propuesta: C₂×C₂ y la diferencia entre un carácter no trivial y una familia que genera todo el dual.

## Intercambio 3 — generación de todo el dual

El usuario responde correctamente que [χ₁,χ₂] genera todo el dual de C₂×C₂. Se explica que [χ₁,χ₁] solo genera {1,χ₁}, mientras [χ₁,χ₂] genera {1,χ₁,χ₂,χ₁χ₂}. Esto muestra comprensión en el ejemplo de la condición de generación, además de no trivialidad y longitud.

Siguiente lectura presentada: `GTab.generates` calcula `S := charSpan D H β` y exige `allChars.all S.contains`. Interpretación: todos los caracteres enumerados deben pertenecer al subgrupo generado por β. La corrección/completitud de `charSpan` y `allChars` sigue pendiente de su bloque específico. No se registra aún aprobación global ni formal de los enunciados.

## Intercambio 4 — procedencia de allChars

El usuario pregunta de dónde sale `allChars`. Se lee directamente `BC/Char.lean` y el llamador `symbolsOfH` en `BC/Model.lean`: `allChars` es un parámetro de `generates`; recibe `allC := T.chars D H`. `chars` escoge generadores de H, enumera asignaciones de valores mod D compatibles con sus órdenes, extiende las asignaciones, filtra con `isHom`, ordena y elimina duplicados. D proviene de `T.exponent` en `symbols`. Se distingue `allC` (incluye trivial) de `nz` (excluye trivial y suministra las entradas de β). Ejemplo pedagógico preparado: para C₂ ordenado como [e,s], D=2, `allC=[[0,0],[0,1]]`, `nz=[[0,1]]`; los números codifican exponentes de raíces de unidad. La demostración formal de completitud no se da por revisada con esta explicación del algoritmo.

## Intercambio 5 — conformidad con la explicación

Respuesta literal del usuario: «entendido looks good». Se registra comprensión y conformidad con la explicación de la procedencia de `allChars`, la diferencia `allC`/`nz` y la codificación presentada. No se interpreta como revisión de la prueba de completitud, de `charSpan`, ni aprobación global de Model.lean. Siguiente tema: H≤Y≤Z_G(H), lectura de `GTab.cent` y `GTab.ysOf`, y distinción entre centralizar y normalizar.

## Intercambio 6 — centralizador frente a normalizador

El usuario concluye correctamente que para G=S₃ y H=⟨(123)⟩ no se puede elegir Y=S₃, argumentando falta de conmutatividad. Su expresión repite (123)(12) a ambos lados del signo ≠. Se corrige la escritura y se explicita la convención: componiendo de derecha a izquierda, (123)(12)=(13) y (12)(123)=(23); conjugación por (12) envía (123) a (132). Conclusión pedagógica: H es normal, pero (12) no centraliza H. En este caso Z_G(H)=H, por lo que el único Y admisible es H. Respuesta conceptual correcta; no se atribuye al usuario una comprobación formal del código ni aprobación general de `ysOf`.

## Aprobación explícita 1 — descripción matemática de los símbolos

Fecha: 11 noviembre 2026. Respuesta literal: «considero correcto la descripcion de los simbolos».

**Aprobado por el usuario:** la descripción de los símbolos (H,Y,β) con H abeliano no trivial, H≤Y≤Z_G(H), y β un multiset de longitud entre 1 y n de caracteres no triviales que generan H dual; las repeticiones están permitidas y la lista no es el producto de sus entradas. Esta aprobación sigue a los ejemplos C₂, C₃, C₂×C₂ y S₃ discutidos arriba.

**Fuera del alcance de esta aprobación:** corrección/completitud de los algoritmos de enumeración, prueba de `charSpan`, fidelidad a todas las versiones del artículo, convención externa de grado cero, relaciones C/V/B2, puentes y teoremas finales. No interpretar esta aprobación matemática como revisión integral de los archivos Lean.

Siguiente bloque iniciado: relación de conjugación (C), `SNFCert/BC/Model.lean`, `GTab.relC`. Pendiente de discusión y aprobación.

## Intercambio 7 — transporte de caracteres por conjugación

Se presentó (C): (H,Y,β)=(gHg⁻¹,gYg⁻¹,βᵍ), con bᵍ(h′)=b(g⁻¹h′g), y la fila de relación con coeficientes +1 y −1. Para G=S₃, H=Y=⟨(123)⟩, g=(12), χ((123))=ζ₃, el usuario calcula correctamente χᵍ((123))=χ((132))=ζ₃² y concluye que el transportado es χ². Al estar H generado por (123), ese valor determina el carácter completo.

Seguimiento explicado: (C) identifica las clases de (H,H,[χ]) y (H,H,[χ²]) para n≥1, pero no declara iguales los caracteres como funciones. No es anulación por (V): cada lista tiene una sola entrada. Todos los caracteres de una misma β se transportan simultáneamente por el mismo g. Estado: ejemplo resuelto correctamente; aprobación explícita de (C) todavía pendiente.

## Intercambio 8 — comprensión de (C) y paso a (V)

El usuario resume: «la relacion basicamente es que los conjugados no cambian la clase». Tras precisar la conjugación simultánea de H, Y y todos los caracteres por el mismo g, responde «si entendido, continuemos». Se registra comprensión expresada y conformidad para avanzar con la descripción matemática de (C); no se atribuye una revisión formal de su implementación o pruebas.

Siguiente explicación: (V) anula la clase del símbolo cuando existen dos posiciones distintas cuyos caracteres son inversos (suma cero en la notación aditiva de Lean). Las entradas pueden ser iguales si el carácter tiene orden 2. Se lee `GTab.relV`: recorre i<j y compara `cadd` con `czero`; emite una fila con coeficiente 1 en la columna del símbolo. Ejemplos: [χ,χ] para C₂ y [χ,χ²] para C₃ se anulan directamente; [χ,χ] para C₃ no satisface por sí misma (V). Esto último no afirma que sobreviva a las demás relaciones. Estado de (V): explicación presentada, comprensión/aprobación pendientes.

## Intercambio 9 — parejas frente al producto total

Ante el ejemplo χ de orden 3 y β=[χ,χ,χ], el usuario responde «si es admitible, porque la relacion es solo para parejas». Se precisa: admisible para H=C₃ y n≥3, y no activa directamente V, pues cada pareja tiene producto χ²≠1 aunque el producto total sea 1. Su admisibilidad procede de las condiciones del símbolo; no satisfacer V no garantiza clase no nula en el cociente. Se registra comprensión del carácter binario de V, sin atribuir aprobación formal de la implementación.

Siguiente explicación preparada: rama de caracteres iguales de `relB2` (4.1), que elimina una ocurrencia cuando bi=bj; [χ,χ,χ] se identifica con [χ,χ] y luego con [χ], manteniendo H,Y y el mismo n≥3. La longitud disminuye, no el parámetro n. Comprensión/aprobación de esta nueva relación pendientes.

## Intercambio 10 — simultaneidad de las relaciones

El usuario expresa que entiende la relación de repetidos y pregunta cuál se aplica primero, V o C. Se explica que el grupo es el cociente del grupo libre por el subgrupo generado simultáneamente por C,V,B2; `relC ++ relV ++ relB2` concatena filas, sin transformar secuencialmente el símbolo. C preserva V porque el transporte preserva la suma de caracteres. Ejemplo: para H=C₂ y n≥2, V mata [χ,χ] y (4.1) lo iguala a [χ], por tanto también esta última clase es cero. El usuario responde «entiendo continuamos». Se registra comprensión de repetidos y simultaneidad; no aprobación general del checker.

Siguiente bloque preparado: rama bi≠bj de `relB2`. En notación multiplicativa δ=bi bj⁻¹; β₁ reemplaza bi por δ, β₂ reemplaza bj por δ⁻¹; la relación es s=s₁+s₂+Θ₂. Se comienza por los dos términos principales, aclarando que no se puede omitir Θ₂ en general. La condición exacta y restricción al núcleo se revisarán a continuación. Estado: pendiente de respuesta del usuario.

## Intercambio 11 — sustituciones B2 y primer caso de Θ₂ (16 noviembre 2026)

El usuario calcula correctamente δ=χ(χ²)⁻¹=χ² para χ de orden 3, y da β₁=[χ²,χ²], β₂=[χ,χ] (la notación del mensaje tiene escapes incompletos, pero las entradas son claras). Se registra comprensión de estas sustituciones.

Explicación siguiente: Θ₂ es cero si alguna entrada original de β pertenece a ⟨δ⟩. Aquí ⟨χ²⟩={1,χ,χ²}, de modo que la condición se cumple. `charSpan D H [δ]` y `s.β.any span.contains` implementan esa prueba. Combinando B2, V y eliminación de repetidos se obtiene cl(H,Y,[χ²])+cl(H,Y,[χ])=0 para n≥2. No se concluye que ambas clases sean cero o iguales. El caso Θ₂ no nulo sigue pendiente, así como la revisión formal del algoritmo y la aprobación general de B2.

## Intercambio 12 — comprensión de la condición y término de restricción

El usuario responde «si queda clara» a la condición de omisión de Θ₂. Se registra comprensión de esa condición, no aprobación de toda B2.

Siguiente ejemplo preparado: G=H=Y=C₃×C₃, n=2; χ₁(a,b)=ζ₃ᵃ, χ₂(a,b)=ζ₃ᵇ. Para β=[χ₁,χ₂], δ=χ₁χ₂⁻¹ y ninguna entrada pertenece a ⟨δ⟩. Hbar=ker δ={(a,a)}. Se conserva Y=H y se restringen ambas entradas, que se convierten en el mismo carácter η(a,a)=ζ₃ᵃ. El término es cl(Hbar,H,[η,η]), igual a cl(Hbar,H,[η]) por repetidos. Añadir este término no es afirmar que su clase sea no nula. Próxima comprobación de comprensión: distinguir Hbar de Y, que no se reemplaza. Implementación leída en `relB2`: filtrar por valor aditivo cero de δ, conservar `s.Y`, restringir todos los caracteres y añadir coeficiente −1 a la fila.

## Intercambio 13 — papel de Θ₂ frente a validez del símbolo

Al preguntar por qué se conserva Y, el usuario propone que Θ₂ es lo que falta sumar para completar. Se distingue esa descripción de su papel en B2 de la justificación de admisibilidad. La condición sobre subgrupos se conserva porque Hbar≤H≤Y y Y≤Z_G(H)≤Z_G(Hbar): quien conmuta con todo H conmuta con su subgrupo. En el ejemplo G abeliano, Z_G(Hbar)=G. Esto justifica mantener Y, sin demostrar por sí solo el resto de condiciones sobre los caracteres. No se registra aún comprensión confirmada de esta justificación ni aprobación completa de B2.

## Intercambio 14 — comprensión de la conservación de Y

El usuario reformula correctamente: «osea es porque sigue cumpliendo Hbar≤Y≤Z_G(Hbar)». Se registra comprensión de esta condición de admisibilidad del término de restricción. Siguen pendientes las condiciones sobre los caracteres restringidos (no trivialidad y generación del dual de Hbar), la no trivialidad de Hbar y la aprobación global de B2. La comprensión de estas inclusiones no se presenta como prueba completa de validez del símbolo.

## Intercambio 15 — justificación general de la restricción

Ante «continuemos», se presentan las obligaciones generales, bajo la condición de que ningún b de β pertenezca a ⟨δ⟩. Hecho explicado: b es trivial sobre ker δ si y solo si b∈⟨δ⟩; se justifica factorizando por H/ker δ≅im δ, un grupo cíclico finito cuyas funciones carácter son potencias de su inclusión en Circle. Esto asegura que las restricciones no sean triviales y, por β no vacía, que ker δ no sea trivial. La abelianidad se hereda y la longitud se conserva.

Para generación se introduce el criterio finito «generan el dual si y solo si su núcleo común es trivial». Las restricciones tienen núcleo común trivial porque un elemento de ker δ anulado por todas ellas también es anulado por toda β en H. Se verificaron los nombres actuales `commonKernel_trivial_iff_closure_eq_top`, `gen_iff_closure_eq_top` en `Roadmap/Pontryagin.lean` y la explicación de `Sym.restr` en `Roadmap/Thm52Sym.lean`. Esto es lectura del enunciado/estructura y explicación matemática; no revisión por el usuario de las pruebas Lean de esos lemas. Comprensión de estos argumentos generales pendiente de respuesta.

## Intercambio 16 — equivalencia de trivialidad comprendida

El usuario dice explícitamente que entiende b|ker δ=1 si y solo si b∈⟨δ⟩ y pide continuar. Se registra comprensión de ese hecho matemático. Sigue la explicación del núcleo común Kβ={h: b(h)=1 para toda entrada b}; se distingue el teorema de dualidad finita que equivale Kβ={e} a generación del dual de su aplicación directa a restricciones. La revisión de la prueba Lean de dualidad y la aprobación global de B2 siguen pendientes.

## Intercambio 17 — hipótesis del criterio y conservación del núcleo

El usuario propone que la generación se conserva porque un subgrupo de un abeliano finito sigue siendo abeliano finito y se dispone del criterio. Se reconoce que eso justifica aplicar el criterio a Hbar, pero falta verificar su premisa: si x∈Hbar es anulado por todas las restricciones, los caracteres originales también valen 1 en x; como su núcleo común en H era trivial, x=e. La finitud y abelianidad por sí solas no dicen que una familia concreta genere el dual. Pendiente confirmar comprensión de esta conservación del núcleo, sin atribuir todavía aprobación completa de B2.

## Intercambio 18 — precisar qué trivialidad se conserva

El usuario reformula que al restringir no aparecen nuevos elementos que afecten la no trivialidad. Se precisa que se conserva la trivialidad del núcleo común, NO necesariamente la no trivialidad de cada carácter. Contraejemplo pedagógico: en C₂×C₂, al restringir χ₁(a,b)=(-1)^a a K={(0,b)}, χ₁ se vuelve trivial, mientras χ₂(a,b)=(-1)^b sigue detectando el elemento no identidad. Para el término Θ₂, la condición separada b∉⟨δ⟩ garantiza precisamente que ninguna entrada se vuelva trivial sobre ker δ. Pendiente confirmar esta distinción.

## Intercambio 19 — distinción de los dos requisitos comprendida

El usuario distingue que la generación del dual viene del núcleo común y la no trivialidad de la segunda condición. Se confirma, precisando que restringir es cambiar el dominio: la familia restringida genera por conservación del núcleo común trivial, mientras la condición de que ninguna entrada pertenezca a ⟨δ⟩ impide entradas triviales en ker δ. Se registra comprensión de esa separación tras el contraejemplo del intercambio 18. Se solicita a continuación un veredicto sobre la descripción matemática completa de B2; su aprobación explícita aún no se ha recibido. Las pruebas Lean y algoritmos permanecen fuera del alcance de esa solicitud.

## Aprobación explícita 2 — descripción matemática de B2

Fecha: 16 noviembre 2026. Respuesta literal del usuario a la recapitulación completa: «considero correcta la descripcion».

**Aprobado por el usuario:** la descripción matemática de B2, incluida la eliminación de una ocurrencia cuando bi=bj; para bi≠bj, δ=bi bj⁻¹ y las dos sustituciones; el signo positivo del término Θ₂ en la igualdad; su omisión si alguna entrada original pertenece a ⟨δ⟩; y, en caso contrario, el símbolo (ker δ,Y,β|ker δ). Se discutieron las condiciones que hacen admisible ese símbolo y la distinción entre generación del dual y no trivialidad de cada entrada.

**Fuera del alcance:** revisión de las pruebas Lean y algoritmos de enumeración/operaciones, aprobación global de los módulos, y contraste completo con versiones del artículo. No ampliar esta aprobación a esos puntos.

Siguiente bloque: `relationRows` y `BCModel`, es decir, cómo las relaciones generan un submódulo entero y definen el cociente. Pendiente de explicación/discusión y aprobación.

## Intercambio 20 — presentación entera y torsión

Se explicó `BCModel=ℤ^N/rowSpan_ℤ(A)`: una columna por símbolo, una fila por relación y combinaciones enteras de filas. Se leyó `relationRows`, `BCModel` y `PresentedGroup` en Model.lean/Presentation.lean. Para dos generadores x,y y relaciones x−y=0, x+y=0, el usuario responde correctamente «ese el el grupo C_2».

Seguimiento: y=x y 2x=0; el homomorfismo que envía ambos generadores a 1 mod 2 respeta las relaciones y prueba que la clase de x no es cero. Se destaca que dividir la suma de filas por 2 no es una operación permitida en el retículo entero. Respuesta correcta al ejemplo; aprobación explícita de la definición general del cociente todavía pendiente.

## Aprobación explícita 3 — definición matemática del cociente

Fecha: 16 noviembre 2026. Respuesta literal: «se ve correcta la definicion», tras preguntar por la definición matemática del cociente.

**Aprobado por el usuario:** el grupo abeliano libre sobre los símbolos, cocientado por el subgrupo generado mediante combinaciones enteras por C,V,B2; representación como ℤ^N/rowSpan_ℤ(A), con símbolos en columnas y relaciones en filas.

**Fuera del alcance:** corrección de la enumeración y de la matriz concreta, pruebas Lean de los puentes y certificado SNF. Ejemplo x−y=x+y=0 resuelto por el usuario como C₂.

Siguiente bloque: enunciado de `Certificate.sound`, identidad UAV=D, cambios de base enteros invertibles certificados por inversas derechas y lectura del cociente diagonal. Pendiente de discusión/aprobación. Aclarar que `check` exige diagonalización, mientras `checkSmith` añade divisibilidad.

## Intercambio 21 — cero diagonal y factor libre

Se presentó la identidad UAV=D y el papel de cambios de base enteros invertibles, con inversas derechas verificadas en `Certificate.check`. Para D=diag(1,2,0), el usuario responde ℤ/2: identifica la torsión, pero omite el factor libre. Se explica que las relaciones son x₁=0, 2x₂=0 y 0x₃=0; la última no restringe x₃, por lo que el cociente es ℤ/2⊕ℤ. Pendiente confirmar comprensión de cero diagonal frente a diagonal ±1; no se registra aprobación de `Certificate.sound`.

## Intercambio 22 — lectura rectangular y enunciado sound

El usuario pide «continua» tras la corrección del factor libre; no se interpreta como resolución de otro ejemplo ni aprobación de sound. Se leen `IsDiagRect`, `diagEntry`, `freeRank`, `torsionInvariants` en Core.lean. Se explica que `diagEntry` tiene una entrada por columna y añade ceros para columnas sin fila diagonal, que `freeRank` cuenta esos ceros y que `torsionInvariants` conserva valores absolutos mayores que uno. Ejemplo preparado: matriz 2×3 diagonal con valores 2,3, que da ℤ⊕ℤ/2⊕ℤ/3. Se distingue diagonalización (`check`) de cadena de divisibilidad (`checkSmith`): 2,3 no forman cadena, pero el cociente sigue correctamente descrito. Se presenta el alcance condicional de `Certificate.sound`, sin identificar por sí solo A con la matriz de BC. Comprensión/aprobación pendientes.

## Intercambio 23 — matriz certificada frente a matriz de relaciones

El usuario expresa que le queda claro cómo la diagonal describe el grupo y propone correctamente que certificar que A es la matriz de relaciones no depende de la diagonal. Se confirma la independencia lógica de las obligaciones: construcción de las relaciones desde los símbolos/definición; igualdad exacta hA entre c.A y la matriz construida; identidades del certificado que describen su cociente. Se muestra la hipótesis `(hA : c.A = relMatrix m n rows)` de `PresentedGroup.equiv_of_check`. La coincidencia de diagonales solo compara tipos de grupos, no identifica generadores/relaciones ni establece esa igualdad de matrices. Se registra comprensión expresada de la lectura diagonal y de esta separación; no se registra aún aprobación explícita de Certificate.sound ni de los puentes generales.

## Intercambio 24 — coste de reconstruir la matriz

El usuario pregunta si verificar que A sea la matriz correcta implica volver a calcularla. Se verifica `Lib/BCCert.lean`: `bc_table_dense`/`bc_table_sparse` requieren igualdad de A con `denseRows (relationRows n)` y las dimensiones; el comando produce pruebas comprobadas por kernel. Respuesta: sí, ese camino reconstruye/evalúa la matriz desde la tabla de grupo y la definición; no vuelve a buscar la diagonalización SNF. Se distingue construir A de buscar U,V,D; Lean comprueba las transformaciones propuestas mediante productos e inversas enteras. No prometer que construir A sea barato: puede dominar. Un `#snf_cert` sin enlace a target/modelo solo certifica el cociente de la matriz suministrada. El teorema genérico admite también una prueba de igualdad por otros medios, sin exigir siempre una reconstrucción literal; se explica el camino concreto del comando.

## Idea solicitada por el usuario — certificar sin reconstruir toda la matriz

Fecha: 16 noviembre 2026. Petición literal: «entiendo, sigamos por ahora deja anotado en algun lado la idea de certificar sin calcular».

**Objetivo exploratorio:** evitar la reconstrucción íntegra de `relationRows` en el kernel para enlazar un certificado externo con el BC abstracto, manteniendo una conclusión kernel-checked sin confiar en el productor. No confundir con omitir toda computación o aceptar una matriz por su hash. Estado: idea pendiente; no implementada, sin garantía de mejora de rendimiento.

Posibles vías para estudiar posteriormente (propuestas del asistente, no decisiones del usuario):

- Certificar enumeraciones de símbolos y relaciones mediante testigos de validez y completitud, evitando repetir la búsqueda que las produjo. Comprobar validez de cada fila por sí sola no asegura que no falten relaciones o generadores.
- Certificar directamente que una presentación externa es equivalente al cociente abstracto: mapas sobre generadores, preservación de relaciones e inversas en el cociente. Esto podría evitar exigir igualdad literal de matrices.
- Certificar cambios de presentación por bloques u operaciones elementales con una prueba genérica de preservación del retículo/cociente; evaluar si los testigos se verifican más barato que reconstruir todo.

Antes de adoptar una vía: especificar formato de testigos, enunciado de soundness y cobertura/completitud; comparar costes medidos con el camino actual. El usuario pidió anotarlo para después y continuar la revisión, no implementarlo ahora.

## Intercambio 25 — continuación hacia el puente general

El usuario expresa comprensión de la reconstrucción de A y pide continuar. Siguiente enunciado a explicar: `Roadmap.BridgeGeneral.abstractEquivGeneral`, equivalencia entre el cociente abstracto `FreeSym G n / relBC true` y `BCModel n E` para una enumeración válida E. Diferenciar el tipo abstracto con condiciones incorporadas del registro de listas del modelo; el puente prueba correspondencia de símbolos y del submódulo de relaciones. Aprobación del puente pendiente.

## Intercambio 26 — ejemplo completo solicitado: A para S₃

El usuario solicita el ejemplo más sencillo, posiblemente S₃, de todo el proceso de creación de A. Se prepara [el ejemplo de BC₂(S₃)](guided_s3_n2_2026_11_16/README.md): cuatro subgrupos abelianos no triviales, Y=H en cada caso, caracteres mod 6, once símbolos con diccionario exacto de columnas, procedencia de las 26 filas (C=16, V=4, B2=6), matriz completa y resolución del cociente como ℤ/2. No hay Θ₂ adicional en este ejemplo. Se distingue la matriz original de una presentación reducida posterior.

Verificación ejecutada: probe Lean corregido finaliza con exit 0, imprime la traza e incluye igualdad de la matriz por `decide +kernel`. El primer intento falló por nombres sin cualificar en la traza; se conserva su log. Python verifica las 11 columnas, las 26 filas en orden y una aplicación no nula del cociente a ℤ/2. Todo queda en la carpeta del ejemplo; no se modificó producción. Este material está presentado para revisión del usuario, no aprobado todavía. La pregunta sobre completitud del puente se retoma después del ejemplo si hace falta.

## Intercambio 27 — matriz explícita, redundancia y diagonalización (17 noviembre 2026)

El usuario pidió ver A explícitamente y se mostraron las 26×11 entradas del certificado, con el orden de columnas t23,u23,t12,u12,a,b,c,d,e,t13,u13. Preguntó después por filas repetidas: se explicó que repetir una relación no cambia el retículo, que `dropTrivialRows` elimina duplicados idénticos pero no toda dependencia y que reemplazar dos copias de r por una sola fila 2r no es equivalente en general.

Ahora pide la diagonalización. Se lee D del certificado: 26×11, diez unos y un 2 en la diagonal, quince filas finales cero. Se presenta D en bloques y se enfatiza que las filas cero adicionales no generan factores libres: las once columnas tienen pivote. El cambio UAV=D usa U de 26×26 y V de 11×11 invertibles sobre ℤ; los generadores diagonales son coordenadas transformadas por V y no deben identificarse automáticamente con las columnas originales. Comprensión/aprobación de este paso pendientes.

## Intercambio 28 — O y orden de la matriz

Tras distinguir A del cociente y recapitular el estado de revisión, el usuario pregunta por (O). Se explica que reordenar β no cambia la clase, sin signo, conservando multiplicidades; el modelo incorpora O mediante listas ordenadas y la definición abstracta mediante Multiset. Por ello no hay filas O separadas en A; eliminar repetidos pertenece a B2, no a O.

El usuario pregunta si Lean reconocerá una matriz ordenada de otra manera. Se distingue reordenamiento interno de β de permutación de filas/columnas. Matemáticamente, permutar filas conserva el retículo y permutar columnas da un cambio de coordenadas y un cociente isomorfo. El camino concreto `#bc_cert` compara matrices en el orden del modelo, sin buscar automáticamente equivalencia por permutaciones. Una matriz distinta entrada a entrada no pasa esa igualdad aunque presente un grupo isomorfo. Se puede reordenar a la convención del modelo ajustando el certificado, o proporcionar/probar un transporte mediante las permutaciones. `#snf_cert` sin target comprueba el certificado para su propia A, pero no establece el enlace semántico con BC. Explicación presentada; comprensión del usuario pendiente.

## Intercambio 29 — cómo se fija el orden; mejora propuesta

El usuario pregunta si se podría arreglar y cómo se decide el orden. Se consulta `Groups.s3els`, `GroupEnum`, `joinStep`, `symbolsOfH` y `symbols`: el orden inicial de elementos es una elección explícita; en S₃ se usa orden lexicográfico de listas de imágenes. Los subgrupos se ordenan lexicográficamente como listas de índices, los caracteres por sus tablas de valores; para cada H se recorren longitudes crecientes de β, multisets en el orden generado y después Y. Las columnas siguen esa lista de símbolos. Para cada símbolo las filas se concatenan C,V,B2 y se conservan primeras apariciones tras limpieza. No es un orden intrínseco del grupo.

Mejora pendiente anotada: aceptar testigos de permutación de filas y columnas y comprobar A_ext=P A_model Q, con P,Q permutaciones válidas, transportando el cociente/certificado. No se implementa ahora ni se afirma que cubra presentaciones con distintas cantidades de filas o relaciones redundantes; esas requieren una equivalencia más general de retículos/presentaciones. La independencia de enumeración del grupo ya está formalizada como isomorfismo abstracto; no implica que el comando actual busque permutaciones automáticamente.

## Intercambio 30 — signo frente a caracteres de K=C₃

El usuario pregunta por qué se usa χ y no el signo en K=⟨(123)⟩. Se explica que χ es un nombre convencional para un carácter, mientras signo es una función específica. Todos los elementos de K son permutaciones pares, por lo que la restricción del signo es trivial y no puede ser una entrada de β. Si r=(123), un carácter debe satisfacer χ(r)³=1; sus posibilidades son 1,ζ₃,ζ₃². Los dos no triviales se denominan χ y χ². En un subgrupo de orden 2 generado por una transposición, en cambio, la restricción del signo sí es el carácter no trivial. Comprensión del usuario pendiente; no se registra aprobación adicional.

## Intercambio 31 — caracteres para un grupo finito general

El usuario pregunta cómo comprobar los caracteres y cuáles usar para un grupo arbitrario. Se mantiene el alcance de grupos finitos: G puede no ser abeliano, pero los caracteres de los símbolos son homomorfismos unidimensionales de los subgrupos abelianos H, no caracteres irreducibles generales de G.

Se relee `BC/Char.lean`: `greedyGens` escoge generadores de H; `valueTuples` enumera sus valores mod D sujetos a ord(g)v=0 mod D; `extendVals` extiende candidatos; `isHom` comprueba longitud, rango y ley de homomorfismo para todos los pares; `chars` filtra, ordena y elimina duplicados. D es el exponente de G. Las restricciones de orden por sí solas no bastan: las relaciones entre generadores también importan, y el filtro `isHom` las controla. Después se excluye el carácter trivial y se enumeran multisets de longitudes 1,…,n que generan todo el dual.

Ejemplo matemático preparado: H=C₂×C₄, caracteres χ_(u,v)(a,b)=(-1)^(ua)i^(vb), u∈{0,1}, v∈{0,1,2,3}; ocho caracteres, siete no triviales. β=[χ_(1,0),χ_(0,1)] genera el dual, mientras [χ_(1,0),χ_(0,2)] no lo genera. Explicación del algoritmo y criterio, sin atribuir al usuario revisión de las pruebas de completitud.

## Intercambio 32 — crecimiento con n frente al orden del grupo

El usuario solicita comparar el tamaño de A al crecer n y al crecer |G|. Se prepara [explicación y medición](guided_matrix_growth_2026_11_17/README.md), con veinte casos de C₃,C₄,C₂×C₂,S₃ para n=1,…,5. Probe Lean corregido exitoso; error inicial de inferencia de tipos conservado. Las columnas coinciden con las fórmulas combinatorias y las filas respetan la cota derivada. Se distingue matriz directa de presentaciones reducidas, dimensión de tiempo, y n de número de columnas. Ejemplos: S₃ n=2:26×11, n=5:112×35; para n=2 C₄:10×11 frente a C₂×C₂:15×15, mismo orden. La estructura de subgrupos y las opciones Y importan, no solo |G|. Material explicado por el asistente, sin aprobación adicional del usuario ni benchmark de tiempos.

## Intercambio 33 — costes y representación densa/dispersa

El usuario pregunta si la combinatoria es siempre lo más lento. Se distinguen enumeración, álgebra entera/SNF y comprobación kernel; las mediciones de dimensiones no identifican cuellos de botella. Se cita la medición puntual previa S₄ denso/disperso con importaciones, sin presentarla como benchmark general.

Pregunta siguiente: cuándo una matriz es densa o dispersa. Se distingue propiedad matemática (proporción de entradas no nulas) de representación computacional (guardar todas las posiciones o solo coeficientes no nulos y sus índices). La misma A de S₃ puede usarse en ambos formatos sin cambiar sus valores ni el cociente. Se explica la fila [1,0,0,0,0,0,0,0,0,-1,0] como [(0,1),(9,-1)] con índices desde cero. No hay umbral universal; el coste depende también de tamaños y algoritmos. El significado conceptual queda pendiente de respuesta del usuario.

## Intercambio 34 — procedencia del algoritmo

El usuario pregunta si el algoritmo viene literalmente del artículo o es adaptación. Se distingue la definición matemática (símbolos y relaciones O,C,V,B2, con la convención no trivial revisada) de su implementación ejecutable: tablas de grupos, enumeradores, valores de caracteres mod D, listas ordenadas para O, filas enteras, limpieza y representación dispersa. El modelo directo construye la presentación de esas relaciones; Julia también dispone del camino de descomposición por pares (H,Y) motivado por el Teorema 5.2. No confundir sus matrices con las directas. La búsqueda de Smith mediante OSCAR/FLINT y los checkers Lean son infraestructura adicional, no pseudocódigo transcrito del artículo. Se enfatiza que la fidelidad de la traducción requiere revisión de definiciones y puentes, no se garantiza solamente por un build. No se atribuye aprobación nueva del usuario.

## Intercambio 35 — bc frente a bc_direct y ejemplo ejecutado

Se explicó que bc está diseñado para escalar mejor mediante Teorema 5.2, sin garantizar menor tiempo en todas las entradas. La comparación S₃ 10×7 frente a 26×11 era de tamaños, no de timings. El usuario pidió un ejemplo usando bc.

Se crea [ejemplo por bloques para S₃,n=2](guided_bc_s3_2026_11_17/README.md) y se ejecuta `probe.jl` con OSCAR. Resultado exit 0: dos clases de pares, C₂/C₂ con presentación 2×2 y valor 0; C₃/C₃ con presentación 8×5 y valor ℤ/2. El bloque C₃ conserva la acción por inversión del normalizador. La matriz ensamblada 10×7 coincide exactamente con `certs/snf_certificates.txt`; total ℤ/2.

Se distingue la representación con ceros de relleno de longitud exactamente n en `bn_quotient` de los símbolos directos sin entradas triviales; también se explica que `bc` calcula sumandos por separado y el ensamblado global es para exportar el certificado. No se atribuye a la equivalencia del Teorema 5.2 identidad sobre los generadores. El ejemplo queda presentado, no aprobado todavía por el usuario.

## Idea pendiente solicitada por el usuario — certificar sin reconstrucción completa

Fecha: 16 noviembre 2026. El usuario entiende el mecanismo actual y solicita conservar la idea de «certificar sin calcular», preguntando si ello supondría P=NP.

Objetivo a investigar, NO resultado obtenido: evitar la evaluación completa de `relationRows` dentro del kernel, conservando una garantía formal de que la presentación certificada representa BC. Posibles vías: constructor externo con certificados de exhaustividad y corrección; correspondencias verificables entre símbolos/relaciones; presentación reducida acompañada de mapas y pruebas de igualdad de retículos o equivalencia de cocientes; demostraciones estructurales por familias. No basta certificar que las filas incluidas son válidas: hay que justificar también que no faltan relaciones necesarias ni generadores pertinentes, o demostrar directamente una presentación equivalente.

La propuesta no significa ausencia de cómputo: el kernel comprueba una prueba/certificado alternativo. Tampoco implica P=NP: verificar un testigo eficientemente es distinto de encontrarlo eficientemente, y un resultado para este problema no resolvería todos los problemas de NP. Antes de una afirmación de complejidad hay que fijar entrada (tabla de grupo, n y su codificación), tamaño de la presentación/certificado y tamaño en bits de los coeficientes. Una presentación enumerada puede ser mucho mayor que la descripción inicial. No se afirma aquí que exista un certificado pequeño o una mejora asintótica para todos los casos.

Estado: idea conservada para investigación posterior; no se implementa durante la revisión guiada. La explicación conceptual de esta distinción está pendiente de respuesta del usuario.

## Aprobación explícita 4 — relaciones (C) y (V) del modelo (bloque M2, R027 y R028)

Fecha: 2 diciembre 2026. Respuesta literal del usuario: «Sí, apruebo R027 y R028».

**Aprobado por el usuario:** la descripción matemática de `relC` (para cada símbolo y cada `g` del grupo, la fila `s − s^g`, con `conjSub` = `{g h g⁻¹}` y `conjChr` = `h' ↦ b(g⁻¹ h' g)` transportando consistentemente los caracteres a `gHg⁻¹`) y de `relV` (la fila `s = 0` exactamente cuando existen **posiciones** `i<j` con `b_i + b_j` igual al carácter trivial; lectura por posiciones, apoyada en `docs/reports/R4_formal_roadmap.md` E3 y en §6.5 del artículo).

**Verificación ejecutada antes de la aprobación** (sesión de Claude del 2 dic 2026, evaluando `relC` y `relV` del modelo sobre S₃ con n=2; el script no se guardó en el repositorio): 11 símbolos, 6 elementos, 66 filas (C) = 11×6, todas las columnas dentro del rango. (C) identifica 4↔5 y 6↔8 (los de H=C₃, por la transposición que invierte C₃), 0↔{2,9} y 1↔{3,10} (los tres subgrupos de orden 2 son conjugados) y deja fijo el 7. (V) anula 1, 3, 10 (`[χ,χ]` con χ de orden 2) y 7 (`[χ,χ²]`), y no anula el 6 (`[χ,χ]` con χ de orden 3, pues 2χ=χ²≠0).

**Fuera del alcance:** las pruebas de Lean, la corrección de los enumeradores (bloque M5), que `colOf` no salga de rango en general (se comprueba por grupo) y el contraste con versiones posteriores del artículo. No ampliar esta aprobación a esos puntos.

## Aprobaciones explícitas del 2 de diciembre de 2026 — bloques M6, M7, M11, Lema 5.1, M10, M5 y M8

(La aprobación de M2 consta arriba como «Aprobación explícita 4».) En cada bloque Claude explicó el código línea por línea, contrastó con el paper y, cuando se indica, ejecutó las funciones del modelo sobre S₃ con n=2; después el usuario respondió con la frase literal de la tabla. El veredicto por entrada, con el alcance, está en `docs/guide/research/review_packet.md` (línea `Veredicto` de cada entrada; filas del Apéndice A). Todas las aprobaciones son sobre la **descripción matemática** del enunciado o definición, **no** sobre las pruebas de Lean.

| Bloque | Entradas | Respuesta literal del usuario | Evidencia ejecutada antes de aprobar |
|---|---|---|---|
| M6: carácter y símbolo abstractos | R127, R128, R129 | «Sí, apruebo R127, R128 y R129» | ninguna (definiciones abstractas, no ejecutables) |
| M7: relaciones abstractas | R121–R126 | «Sí, apruebo R121 a R126» | `relB2` y `relV` del modelo sobre el símbolo `[χ,χ²]` de C₃ en S₃: fila `7 − 8 − 6` y `7 = 0`, igual que el cálculo a mano |
| M11: `Certificate.sound` y tipos | R132, R133 y cuatro filas del Apéndice A | «Sí, apruebo R132, R133 y las cuatro filas» | `diag(1,2,0)` → rango libre 1, torsión [2]; `[[2,0]]` → ℤ/2×ℤ; certificado con U=[[2]] → `check = false` |
| Lema 5.1 | R152, R153, R157–R160 | «Sí, apruebo R152, R153, R157, R158, R159 y R160» | comprobación a mano con S₃ (`[C₃,C₃]` → ℤ/2, `[C₂,C₂]` → 0) |
| M10: puente general | R066, R067, R068, R095, R096 | «Sí, apruebo R066, R067, R068, R095 y R096» | `#print axioms` de las cinco y de `BC2_S3_abstract_general`: solo `propext`, `Classical.choice`, `Quot.sound` |
| M5: enumeradores | R001–R003, R016–R022 | «Sí, apruebo R001, R002, R003 y R016 a R022» | tabla 6×6 de S₃, `D = 6`, 6 subgrupos, centralizadores, `ysOf`, `|H^∨| = |H|` con el trivial primero |
| M8: diccionario modelo ↔ abstracto | R119, R120, R093 y la fila `symbolsEquiv` | «Sí, apruebo R119, R120, R093 y symbolsEquiv» | `#print axioms` de `symOfModel`, `symbolsEquiv`, `colEquiv`, `rel_fun`; firmas de `exists_rel`, `exists_model`, `rel_inj` |

**Fuera del alcance de todas estas aprobaciones:** las pruebas de Lean; los bloques M9 (lemas que igualan (4.2) con `relB2`), M12–M14 (comandos y grupo desde tabla), M15 (completitud de caracteres y subgrupos); ocho filas del Apéndice A; las entradas por archivo; la identificación de las matrices por bloques de Julia con `B_n(H)/(C_{(H,Y)})` (L12); `n = 0`; y la comparación con las relaciones `k ≥ 3` de KPT. Los scripts de verificación se ejecutaron en una sesión de Claude y no se guardaron en el repositorio.

**Consolidación (2 dic 2026).** Por petición del estudiante, durante esta serie de revisiones solo se escribió en el packet; al terminar se actualizaron `docs/STATUS.md`, `TRUST.md`, `REVIEWING.md`, `README.md`, `NOTES.md` y `paper/writeup.tex`. Recuento final: 47 de 160 entradas numeradas y 5 de 13 filas del Apéndice A con aprobación escrita.

## Continuación del 2 de diciembre de 2026 — bloques M15 y M9, M12–M14 y entradas agrupadas por archivo (ocho lotes); revisión terminada

Mismo método que arriba: explicación guiada de Claude (código línea por línea, contraste con el paper, ejecución de funciones o impresión de axiomas cuando se indica) y respuesta literal del usuario. El veredicto por entrada, con alcance y fecha, está en `docs/guide/research/review_packet.md`. Todas las aprobaciones son sobre la **descripción matemática**, **no** sobre las pruebas de Lean.

| Bloque o lote | Entradas | Respuesta literal del usuario | Evidencia ejecutada antes de aprobar |
|---|---|---|---|
| M15: completitud de caracteres y subgrupos | R079, R080, R081, R084, R088, R118 | «Sí, apruebo R079, R080, R081, R084, R088 y R118» | `#print axioms` de las cuatro completitudes; S₃: 6 subgrupos y `|H^∨| = |H|` (de M5) |
| M9: lemas de (4.2) | R097–R100, R102–R106, R111–R114 y cuatro filas del Apéndice A | «Sí, apruebo las 13 entradas de M9 y las 4 filas» | `C₃×C₃`, `β = ((1,0),(0,1))`: `δ = (1,2)`, `s₁ = {(1,2),(0,1)}`, `s₂ = {(1,0),(2,1)}`, `Θ₂` con `H̄ = {(0,0),(1,1),(2,2)}` y `β|_{H̄} = (ψ,ψ)`, signo positivo |
| M12–M14: comandos y grupo desde una tabla | R035, R040–R043, R045–R047, R049–R052, R054–R056 | «Sí, apruebo las 15 entradas de M12 a M14» | `demo/Demo2_target.lean` y `demo/Demo3_bc_cert.lean` (aceptados y rechazados); `tests/golden/bad_nonassoc.group` y `bad_truncated.group` rechazadas |
| Lote 1: lectura declarativa | R004–R015, R032–R034 | «Sí, apruebo las 15 entradas de este lote» | `#print axioms GTab.lattice_decl` |
| Lote 2: lemas de `#snf_cert`, `strict`, comandos | R036–R039, R044, R048, R053 | «Sí, apruebo las 7 entradas de este lote» | `#print axioms` de `sparse_group`, `dense_group`, `strictify` |
| Lote 3: caracteres y Pontryagin | R078, R082, R083, R085–R087, R089–R091 | «Sí, apruebo las 9 entradas de este lote» | `#print axioms` de cinco teoremas |
| Lote 4: puentes de (C), (V), (4.1) | R092, R094, R101, R107–R110, R115–R117 | «Sí, apruebo las 10 entradas de este lote» | `#print axioms` de ocho teoremas |
| Lote 5: `Ψ`, `Φ`, `theorem52` y herramientas | R130, R131, R147, R148 y cinco filas del Apéndice A | «Sí, apruebo R130, R131, R147, R148 y las cinco filas» | `#print axioms` de `theorem52`, `theorem52_mk`, `theorem52_symm_mk`, `abstract_of_model`, `BCModel_enum_independent` |
| Lote 6: ejemplos concretos | R069–R077, R134–R139, R149–R151 | «Sí, apruebo las 18 entradas de este lote» | `#check` de los enunciados y `#print axioms` de ocho teoremas |
| Lote 7: fórmula de `D_p` | R140–R146 | «Sí, apruebo las 7 entradas de este lote» | fórmula evaluada para `p = 5…31` (`p = 5`: `[2,2]`; `p = 7`: `[2,2,4]`, como las matrices certificadas de D₅ y D₇); `#print axioms` de `dp5` y `dp31` |
| Lote 8: parte modular | R057–R065 | «Sí, apruebo las 9 entradas modulares» | ninguna (descripción de la dirección modular) |

**Hallazgo anotado durante la revisión.** En `Phi`, `μ` es la función de Möbius del retículo de subgrupos de `G`, no del de `H`; que ambas coinciden sobre `[K,H]` no está formalizado (lo dice el docstring de `Phi`). No afecta a la prueba de `Ψ∘Φ = Φ∘Ψ = id`, pero sí a si esa `μ` es literalmente la del artículo.

**Estado final (2 dic 2026).** Las 160 entradas numeradas del packet y las 14 filas de su Apéndice A tienen la aprobación escrita del usuario, sobre la descripción matemática. **Fuera del alcance de todas ellas:** las pruebas de Lean; el código del elaborador de los comandos (parseo, caché, procesos externos) y los archivos de datos; que `Q_p` sea `BC₂(D_p)` (no probado) y que la presentación `Q_p`, que viene de un informe de IA sin revisar, sea la correcta; que la parte modular describa `B_n(𝔽_p^r)`; la identificación de las matrices por bloques de Julia con `B_n(H)/(C_{(H,Y)})` (L12); `n = 0`; y la comparación con las relaciones `k ≥ 3` de KPT. Los scripts de verificación se ejecutaron en una sesión de Claude y no se guardaron en el repositorio.

**Consolidación.** Por petición del usuario se escribió solo en el packet mientras duró la revisión; al terminar se actualizaron `docs/STATUS.md` §4, `TRUST.md`, `REVIEWING.md`, `README.md`, `NOTES.md`, `paper/writeup.tex` y la cabecera del packet.

## Aprobación explícita 5 — explicación documental de `RelB` (2 dic 2026, registrada aparte)

No sustituye la aprobación de R154–R156 del 22 nov, que se conserva. Contexto: el comentario de `RelB` en `Lemma51Def.lean` dejó de decir que el (B) impreso «contradice el Lema 5.1» y pasó a describir (1) la (B) con casos de los PDFs de 3 may 2022 y 15 ene 2024 (p. 5), (2) su equivalencia manual con `RelB` y (3) el ejemplo `C₃`, `n = 2`.

Guía de la revisión (Claude): el usuario explicó con sus palabras que el factor 2 sale de aplicar la fórmula única de v1 a `(1,1)` (dos sumandos iguales tras reordenar, `c = 2a`) frente a `c = a` con casos; resolvió el caso `(1,0)` en `C₃` (`a = a + d`, luego `d = 0`, es decir el constructor `V`). Respuesta literal de aprobación: «Sí, apruebo; me apoyo en tu lectura».

Alcance: la descripción de lo que imprimen v1 y los dos PDFs sobre (B), la equivalencia manual con `RelB` y el ejemplo. **Base:** lectura de Claude de los textos impresos, no del estudiante. **No cubre** pruebas de Lean ni la intención de los autores. Anotado en el packet (R154, §8) y en `docs/STATUS.md` §4.

## Nota de procedencia (2 dic 2026, declaración del estudiante)

Al preparar el write-up el estudiante declaró que, además de las explicaciones guiadas, **abrió los archivos Lean en los que están escritas las definiciones revisadas** (entre ellos `BC/Model.lean`, `Roadmap/Thm52Sym.lean`, `Thm52Rel.lean`, `Thm52Conj.lean` y `Lemma51Def.lean`) y leyó cada definición en su lugar, **sobre todo para compararla con el paper**. No declaró haber ejecutado nada por su cuenta. Es una declaración suya, no verificada por Claude; no cambia el alcance de las aprobaciones (descripción matemática, no pruebas de Lean). Quedó incorporada, en primera persona, a `paper/writeup_merged.tex` (apartado «What I have read and approved»).

**Texto del paper leído por el estudiante (declaración, 2 dic 2026).** Declaró haber leído a conciencia los PDFs de 2022 (Tschinkel) y de 2024 (Zhang) en septiembre de 2026, cuando propuso el proyecto de Julia a Tschinkel (el repositorio de Julia se creó el 23 sep 2026: consistente), y haber leído también arXiv v1. No dio fecha para v1. Declaración suya, no verificada por Claude; no cambia las aprobaciones ni su base (la explicación documental de `RelB` se apoyó en la lectura de Claude, según lo que el estudiante dijo ese día). Incorporada, en primera persona, a `paper/writeup_merged.tex` (párrafo «Versions of the paper»).

**Definición de `BC_n(G)` con palabras del estudiante (2 dic 2026).** En la primera explicación el estudiante dijo bien la terna `(H,Y,β)` y (C), (B2) en sus dos casos; se corrigieron tres imprecisiones (la condición sobre `Y`, que `β` genera el dual y tiene entre 1 y `n` caracteres, y que (V) habla de caracteres que *suman* cero) y la descripción de `Θ₂`. Tras la corrección explicó bien `Θ₂`: `δ = b₁ − b₂`, `H̄ = ker δ`, se restringen los caracteres a `H̄` y se añade el símbolo restringido solo si ninguna restricción es trivial. Esto es una comprobación de comprensión, no una aprobación nueva; el párrafo «In my own words» de `paper/writeup_merged.tex` lo recoge, con el contenido ya corregido, y el estudiante lo confirmó.
