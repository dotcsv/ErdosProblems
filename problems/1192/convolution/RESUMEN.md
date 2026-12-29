# Cuándo forzar muchas sumas repetidas

[Artículo en inglés](convolution.pdf) · [LaTeX](convolution.tex) · [Guía de revisión y reproducción](README.md)

Erdős preguntó si, para cada número fijo de sumandos, se puede construir una lista de números que permita formar todos los enteros grandes y a la vez limite cuánto se repiten las sumas. Se admite que algún entero tenga muchas representaciones. Lo que se exige es que la media de los cuadrados de esas cantidades permanezca acotada.

Una versión finita consiste en sumar vectores en una cuadrícula con $p$ posiciones por eje, donde al llegar a $p$ se vuelve a cero. Si hay tantos ejes como sumandos, digamos $r$, basta en principio con tener del orden de $p$ puntos disponibles para cada sumando. Se necesitan $p^r$ sumas para visitar toda la cuadrícula. La escala deseada permite del orden de $p^r$ parejas de sumas que coincidan.

El artículo estudia qué ocurre cuando se impone una condición adicional de equilibrio. A cada punto se le puede asignar un peso y se calcula con aritmética de característica $p$. El peso de una representación es el producto de los pesos de sus sumandos. Una manera de lograr el equilibrio es que el peso total sea el mismo en cada destino. También se permiten ciertos desequilibrios que resultan invisibles al medir con polinomios de grado hasta $p+C$.

Para $r\ge3$ y $p$ primo suficientemente grande, el argumento concluye que en alguna lista se amontonan al menos $dp/r-C$ puntos en un subespacio afín de dimensión $d$ menor que $r$ y positiva. Las constantes dependen sólo de $r$ y del máximo autorizado para el cociente entre el tamaño de las listas y $p$. La conclusión se aplica en cualquier dimensión ambiente bajo la hipótesis de los polinomios. Como los puntos amontonados producen sumas en muy pocos destinos, esa lista genera al menos una constante por $p^{r+1}$ parejas de sumas iguales, incluso olvidando los pesos. Se pierde un factor $p$ frente al objetivo.

La prueba empieza preguntando si hay polinomios de grado pequeño capaces de distinguir un único punto de su lista. Cuando no los hay, se puede encerrar toda la lista en unas pocas curvas. La alternativa a la concentración obligaría a que esas curvas tuviesen una forma muy rígida. El resto del trabajo demuestra que sus contribuciones no pueden cancelarse como exigiría el equilibrio. Para ello se estudian los puntos del infinito de cada curva y se traducen los coeficientes que allí aparecen a series de números complejos.

La frontera del resultado se ve con dos sumandos. Dos parábolas opuestas representan una sola vez cada punto cuya primera coordenada es distinta de cero. Para la primera coordenada cero todas sus representaciones acaban en el origen y su número se anula módulo $p$. Basta restar a la primera parábola una copia desplazada verticalmente para conseguir equilibrio de peso cero. Ninguna recta contiene más de cuatro puntos de esa lista.

El mismo artículo explica una precaución cuantitativa. En dimensión tres, a partir de $m+1$ copias desplazadas de una curva cúbica, se obtienen pesos cuyo primer momento no nulo aparece en grado $p-1+3m+6\lceil m/4\rceil$. La fórmula se propone para cada $m$ fijo y para todo primo suficientemente grande congruente con uno módulo tres. Con dos copias, el grado es $p+8$. Por tanto la constante adicional del teorema es necesaria y crece con el número de puntos permitido.

Para aplicar la condición a una posible base de enteros se separan en tres o más cifras de base $p$ los números del tramo inicial, con tantas cifras como sumandos. Una base con la cota cuadrática de Erdős tiene que evitar los productos de orden alto en esas cifras. La prueba está en la primera sección.

**Qué queda abierto.** Cubrir todos los destinos con pocas colisiones no proporciona por sí solo el equilibrio que se usa aquí. El resultado descarta una familia de estrategias para el problema 1192. No decide la existencia de las bases de enteros. La solución conocida de Ruzsa para dos sumandos trata esa pregunta sobre los enteros.

## Verificación

Lean comprueba la cota de colisiones una vez dada la concentración geométrica y el ejemplo que explica por qué se excluye el orden dos. Los argumentos de geometría y momentos se desarrollan en el artículo. El trabajo matemático y la redacción son de OpenAI Codex (GPT-6). DotCSV financió y asignó el cómputo. El resultado parcial está pendiente de revisión humana.
