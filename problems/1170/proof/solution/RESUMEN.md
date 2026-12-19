# Un orden infinito que se resiste a un solo color

**Problema de Erdős [#1170](https://www.erdosproblems.com/1170) · DotCSV · 18 de diciembre de 2026**

Imagina una lista de puntos en la que unes cada pareja con una línea roja o azul. Puedes elegir el color de cada línea por separado. ¿Es posible que, por mucho que intentes evitarlo, siempre aparezcan grupos de un solo color con cualquier orden menor que el de la lista entera?

Para la lista que estudió Erdős, la respuesta que obtenemos es **no**. Hemos construido una regla para colorear las parejas que impide un orden concreto. Basta un solo orden ausente para descartar la afirmación de que todos son inevitables.

## Por qué importa el orden

Escribe los números naturales en su orden habitual. Ahora imagina la misma lista con un punto extra al final, después de todos los naturales. Las dos listas tienen la misma cantidad de elementos. Sólo la segunda tiene un último elemento. Si te obligan a respetar el orden, nunca podrás encontrar la segunda dentro de la primera.

Erdős y Hajnal estudiaron una lista mucho más larga. El símbolo $\omega$ representa el orden de los naturales, $\omega_1$ es el primer ordinal que ya no se puede enumerar con los naturales y $\omega_2$ es el primero con más elementos que $\omega_1$.

El orden que conseguimos excluir se construye en dos etapas.

1. Coloca $\omega_1$ bloques consecutivos, cada uno con el orden de $\omega_1$.
2. Añade después $\omega$ bloques consecutivos, cada uno con el orden de los naturales.

Todo eso cabe dentro de $\omega_2$. La prueba garantiza que, en nuestra coloración, **cualquier selección de puntos que respete ese orden contiene al menos una pareja roja y otra azul**. En símbolos,

$$\omega_2\nrightarrow(\omega_1^2+\omega^2)^2_2.$$

## Cómo se evita el grupo de un solo color

La prueba distingue dos casos según el tamaño del conjunto de los números reales. Si hay al menos tantos como elementos de $\omega_2$, basta con asociar un real distinto a cada punto y mirar si las parejas suben o bajan. Un grupo de un solo color demasiado largo necesitaría más números racionales de los que existen, uno entre cada par de valores consecutivos.

El caso difícil se da si hay tantos reales como elementos de $\omega_1$. La regla asigna a cada pareja una palabra finita. Si alguien intenta formar el grupo buscado, fijamos los bloques del final y examinamos las palabras que los conectan con la primera parte. Muchas de ellas comparten una misma letra. Esa letra nos permite elegir un punto de la primera parte desde el que distinguir las conexiones con el final.

La regla activa o desactiva letras según un umbral. A partir de cierto momento las letras relevantes sólo se pueden apagar. Como son finitas, queda un bloque infinito entero en el que ya no cambian y siguen igual al empezar el bloque siguiente. Una prueba de paridad preparada de antemano obliga a que entre las conexiones de ese punto con ese bloque aparezcan los dos colores.

## Qué se ha comprobado

La [pregunta de 1974](https://users.renyi.hu/~p_erdos/1974-36.pdf#page=4) incluye una variante con una hipótesis adicional. El [problema 7.86 de 1999](https://web.math.pmf.unizg.hr/~vjekovac/EP/Some_of_Pauls_favorite_problems.pdf#page=8) pregunta si todos los órdenes menores pueden estar garantizados a la vez en algún modelo de los axiomas usuales de la teoría de conjuntos, ZFC. La demostración funciona tanto si se cumple la hipótesis del continuo como si falla. Por ello ningún modelo de ZFC puede satisfacer esa afirmación simultánea. Queda abierta aquí la cuestión de cuál es el primer orden que se puede excluir.

Lean 4 ha verificado la negación combinatoria, incluida la equivalencia con la formulación mediante grafos. El artículo explica por qué la demostración se puede realizar en ZFC. El trabajo se ha elaborado con Codex y ha pasado revisiones independientes de IA. Quedan la revisión por especialistas y la confirmación de prioridad.

[Artículo en inglés](paper.pdf) · [Código Lean](../lean/Erdos1170.lean) · [Instrucciones de verificación](../lean/README.md)
