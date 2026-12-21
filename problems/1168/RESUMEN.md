# Una red infinita que esquiva los triángulos

Imagina una red en la que cada dos personas están conectadas. Puedes dejar la conexión en gris o pintarla con un color de una lista infinita numerada. Quieres que se cumplan dos reglas.

* En cualquier grupo tan grande como la red entera debe haber al menos una conexión de color.
* Ningún trío de personas puede tener sus tres conexiones pintadas del mismo color distinto del gris.

Si el tamaño de la red es $\aleph_{\omega+1}$, ¿se puede hacer usando los axiomas habituales de la teoría de conjuntos? Esta es la [pregunta 5, publicada en 1971](https://users.renyi.hu/~p_erdos/1971-28.pdf#page=5), que hoy figura como [Erdős #1168](https://www.erdosproblems.com/1168).

**El problema general sigue abierto en nuestro trabajo.** Lo que hemos obtenido son dos condiciones que permiten construir la red y respuestas a dos preguntas relacionadas. Las tres piezas tienen alcances distintos.

El 20 de diciembre de 2026 [Erdős Problem a Day](https://erdosproblemaday.com/problem/1168) confirmó la entrada en cola del [envío parcial](https://github.com/dotcsv/ErdosProblems/tree/e55e35675b7fb6daad933ed3481658705c70502a/problems/1168) con referencia **6dts3p**. La revisión por IA del 21 de diciembre lo calificó como [PARTIAL](https://erdosproblemaday.com/submission/6dts3p). Comprobó el teorema 1 en Lean. Quedan sin revisar el teorema 2 y los dos artículos complementarios.

## 1. Cuándo sabemos construir la red

Llamemos $\mu$ a $\aleph_\omega$, el límite de la sucesión $\aleph_0,\aleph_1,\aleph_2,\ldots$ El tamaño de la red es el cardinal siguiente, $\mu^+$. Ya se conocía una construcción si el número de subconjuntos de $\mu$ es exactamente $\mu^+$.

El [primer artículo](paper.pdf) usa un criterio diferente. Un ultrafiltro uniforme decide, en cada división de un conjunto de tamaño $\mu$ en dos partes, cuál de las dos cuenta como grande. Sus decisiones son compatibles al tomar intersecciones finitas y todas las partes grandes tienen tamaño $\mu$. Una base es un catálogo de conjuntos grandes que permite reconocer cualquier otro conjunto grande porque contiene alguno del catálogo.

El teorema 1 dice que basta un catálogo con a lo sumo $\mu^+$ entradas, incluso si toleramos menos de $\mu$ excepciones en cada inclusión. La idea es extraer de ese catálogo cotas para funciones en distintos niveles de infinito. Cada nivel aporta un grafo sin triángulos. Si un grupo del tamaño de la red quedara enteramente gris, daría unas funciones que las cotas del catálogo obligarían a superar en el propio grupo. Aparecería una arista de color.

El teorema 2 usa una familia de conjuntos que ninguna división en dos corta simultáneamente en dos partes de tamaño $\mu$. Se pide además que cada conjunto llene, en cardinalidad, infinitos niveles. Nos falta demostrar que siempre se cumple alguna condición suficiente o encontrar un universo en el que la red sea imposible.

## 2. ¿Ahorra espacio permitir errores?

En el [segundo artículo](character/paper.pdf) demostramos que para cada ultrafiltro uniforme sobre un conjunto infinito el tamaño mínimo del catálogo es el mismo con excepciones y sin ellas. Se puede tener que cambiar el catálogo entero. Así se responde a la [pregunta 4 de Gitik](https://www.math.tau.ac.il/~gitik/str-spectrum2.pdf#page=6) sobre esos tamaños. Hay un [resumen del argumento](character/RESUMEN.md). La igualdad por sí sola deja pendiente cuánto vale ese mínimo.

## 3. ¿Qué fuerza tiene construir la red cuando falla una hipótesis clásica?

El [tercer artículo](forcing/paper.pdf) estudia la [pregunta 2.9 de Garti, Hayut y Shelah, segundo apartado](https://arxiv.org/pdf/2502.16625v2#page=19). Pedimos simultáneamente que exista la red, que todo conjunto de tamaño menor que $\mu$ tenga menos de $\mu$ subconjuntos y que el propio $\mu$ tenga más de $\mu^+$ subconjuntos.

Demostramos que la consistencia de ese escenario equivale a la de un cardinal medible $\rho$ de orden de Mitchell $\rho^{++}$. Esto compara la fuerza de dos teorías. No asegura que ese escenario se dé en todo universo. Una de las implicaciones ya se desprendía del trabajo de Gitik. Para la otra damos una construcción directa en la que se pueden variar las longitudes de unos bloques finitos. El [apartado sobre antecedentes](forcing/) explica también cómo combinar resultados anteriores para obtener la conclusión de consistencia.

## Qué se ha comprobado

Lean 4 comprueba [el primer criterio de la red](Erdos1168.lean) y [la igualdad de tamaños y un corolario sobre ideales](character/FilterCharacter.lean). Seis verificadores locales aceptaron cada exportación. El segundo criterio y la prueba de consistencia tienen demostraciones escritas y revisión de IA. Los tres artículos están pendientes de revisión humana especializada. La prioridad bibliográfica sigue abierta.

DotCSV impulsó la investigación y aportó la computación. OpenAI Codex desarrolló los argumentos, escribió los manuscritos y formalizó los resultados indicados.
