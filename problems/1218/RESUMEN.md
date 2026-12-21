# Erdős #1218 · Colorear ternas sin formar tetraedros

[Pregunta de Bloom](https://www.erdosproblems.com/1218) · [Original de 1965](https://users.renyi.hu/~p_erdos/1965-14.pdf#page=39) · [Versión de 1971](https://users.renyi.hu/~p_erdos/1971-28.pdf#page=4) · [Artículo en inglés](paper.pdf) · [Fuente LaTeX](paper.tex)

**20 de diciembre de 2026 · Avance parcial.** Hemos obtenido la coloración pedida con una hipótesis adicional sobre cómo se organizan ciertos conjuntos infinitos. Queda abierta la pregunta de si basta con la hipótesis generalizada del continuo, abreviada GCH.

El 21 de diciembre de 2026, Erdős Problem a Day calificó este envío como [PARTIAL](https://erdosproblemaday.com/submission/wzv9xk). Su revisión por IA verificó en Lean las dos implicaciones condicionales. El teorema 6 y los corolarios 7 y 8 quedaron fuera de esa comprobación.

## El reto

Imagina una colección de puntos tan grande que hay varios tamaños de infinito en juego. Cada tres puntos forman una cara. Puedes dejarla en blanco o pintarla de uno de los colores de una lista numerada. Hay dos reglas.

1. En todo grupo de puntos del tamaño fijado por el problema debe aparecer alguna cara pintada.
2. Cada cuatro puntos forman un tetraedro. Sus cuatro caras nunca pueden estar pintadas del mismo color. Sí pueden quedar todas en blanco.

Si pintamos pocas caras, cuesta cumplir la primera regla. Si pintamos muchas, cuesta evitar los tetraedros de un solo color. Erdős, Hajnal y Rado ya plantearon esta dificultad en 1965.

El tamaño importa. Hay $\lambda^+$ puntos y hay que encontrar una cara pintada en **cada** grupo de $\lambda$ puntos, donde $\lambda=\aleph_{\omega_{\omega+1}}$. El signo $+$ indica el siguiente tamaño de infinito. En algunas transcripciones se pedía comprobar sólo los grupos del máximo tamaño. Esa variante más débil tenía solución previa. Aquí usamos el tamaño menor del original.

## La idea de la prueba

Ordenamos los puntos. A cada pareja le asignamos un número de orden, su rango, calculado mediante un recorrido que salta hacia atrás hasta llegar al primer punto. Cada salto examina una lista de destinos. Su coste mide cuántas opciones quedan por debajo de la meta. El salto más costoso determina el rango.

En una terna comparamos primero los rangos de las dos parejas que comparten el punto inicial. También comparamos los de las parejas que comparten el punto final. Es una regla propuesta en las [notas de Svyable](https://github.com/Svyable/erdos-1218-palomar/blob/5c9206a6beba3cfcb5aa749a6cde6359222a909f/research/SEPARATED-LIST-COMPACTNESS.md), basada en una coloración de parejas de Erdős, Hajnal y Rado. Si cuatro puntos tuvieran todas las caras de un solo color positivo, tres de ellas producirían un triángulo prohibido en esa coloración de parejas.

El paso difícil es excluir un grupo muy grande con todas las caras en blanco. En tal grupo, los rangos forman una tabla. Una consecuencia de la regla anterior es que ciertas columnas de la tabla no pueden repetir indefinidamente los mismos valores en muchas filas a la vez. Nuestra contribución es elegir los recorridos y un punto de corte en el que **esa repetición resulta inevitable**. La coherencia de las listas de destinos permite que los recorridos compartan la última parte del camino o que sus rangos se calculen con una misma fórmula en todo un tramo final. Esto produce la contradicción.

## Qué se ha demostrado

El [teorema 1](paper.pdf#page=1) se aplica a cualquier cardinal singular $\mu$, con $\kappa=\mu^+=\operatorname{cf}\lambda<\lambda$, $2^\mu=\kappa$ y $\theta=\operatorname{cf}\mu$. La cofinalidad de un ordinal límite es el menor tamaño de una sucesión que se acerca a él sin quedar acotada por debajo. Si se cumple el principio de cuadrado de anchura a lo sumo $\mu$ en $\lambda$, o el cuadrado indexado especificado en el artículo, entonces

$$
\lambda^+\nrightarrow(\lambda,(4)_\theta)^3.
$$

Esta es la notación para las dos reglas anteriores con $\theta$ colores positivos. En el problema de Erdős, $\mu=\aleph_\omega$ y $\theta=\aleph_0$. El [teorema 5](paper.pdf#page=3) usa una condición local sobre las listas llamada (T).

## Dónde se detiene el argumento

* El [teorema 6](paper.pdf#page=5) demuestra que, si $\lambda$ es límite fuerte, la condición (T) implica el cuadrado débil. Combinado con un [resultado de Shelah y Väisänen](https://shelah.logic.at/files/95393/787.pdf#page=25), da una barrera concreta. Partiendo de GCH y de un cardinal supercompacto se puede obtener un modelo con GCH en el que falla (T) justo en el cardinal que interesa. En ese modelo podría funcionar otra construcción.
* El [corolario 8](paper.pdf#page=7) va en la otra dirección. Un contraejemplo a la conjetura de Erdős bajo GCH obligaría a que fallase el cuadrado de Jensen. Por [un teorema de Sargsyan](https://sites.math.rutgers.edu/~gs481/square.pdf#page=2), esto implica la existencia de un objeto de gran fuerza lógica conocido como *non-tame mouse*. La consistencia de ese posible contraejemplo queda pendiente.

El trabajo matemático y la redacción se realizaron con OpenAI Codex. DotCSV inició la investigación y aportó los recursos de cómputo. La prueba escrita pasó revisiones adversariales de IA. Falta el arbitraje científico de especialistas. La revisión bibliográfica no garantiza prioridad. La [ficha del trabajo](README.md) detalla el alcance de las verificaciones.
