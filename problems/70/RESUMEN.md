# ¿Cuánto infinito cabe en un solo color?

**Actualización del 28 de diciembre.** El [nuevo artículo](omega/RESUMEN.md) alcanza $\omega^\omega+1$ para todo tamaño azul finito y permite colas finitas más largas frente a cuatro en la recta. El texto y el dictamen anteriores se refieren a una cota menor.

[Problema 70 de Erdős](https://www.erdosproblems.com/70) · [Artículo en inglés](paper.pdf) · [Código Lean](Projection.lean) · [Alcance de la formalización](FORMALIZATION.md)

**Resultado parcial.** Imagina que alguien pinta de rojo o azul cada grupo de tres puntos de la recta. Puedes pedirle, por ejemplo, cinco puntos con sus diez ternas azules. Si no hay cinco así, ¿qué estructura estás seguro de poder encontrar en rojo?

Erdős quería poder elegir de antemano cualquier orden bien ordenado numerable para el conjunto rojo. También quería poder cambiar ese cinco por cualquier número finito mayor o igual que dos. El color de cada terna puede decidirse de manera arbitraria.

## La diferencia entre una fila y una tabla

Los números $1/2, 3/4, 7/8,\ldots$ se acercan a 1 sin alcanzarlo. En su orden natural forman una fila infinita de tipo $\omega$. Si añadimos el 1, ya hay un punto después de toda la fila. El nuevo orden se llama $\omega+1$. Seguimos teniendo la misma cantidad de puntos. Lo que ha cambiado es dónde podemos colocarlos.

Ahora coloca una fila infinita en cada intervalo $(0,1),(1,2),(2,3),\ldots$. Leídas de izquierda a derecha, esas infinitas filas forman una tabla de tipo $\omega^2$. Podemos comprimir una tabla entera en un intervalo mediante un cambio de escala creciente y poner otra a continuación.

**El manuscrito demuestra que podemos pedir de antemano tantas tablas consecutivas como queramos, en número finito.** Todas las ternas del conjunto resultante tienen que ser rojas, incluidas las que mezclan puntos de tablas distintas, siempre que no exista el conjunto azul del tamaño pedido. La conclusión vale incluso si sólo podemos elegir puntos de un subconjunto no numerable de la recta.

## Cómo se controla el color

La prueba elige una familia de puntos y los ordena mediante listas crecientes de enteros de una misma longitud. Al comparar tres listas en orden, consigue que, en las configuraciones necesarias, baste mirar cómo se entrelazan las dos primeras y en qué posición se separa la tercera de la segunda.

Eso reduce una pregunta sobre todos los puntos de la recta a varios patrones finitos. Para descartar un patrón azul, se construyen listas de prueba que lo repiten en cada una de sus ternas. Si el patrón fuese azul, ya tendríamos el conjunto azul prohibido. Otra parte del argumento prepara los puntos para que ciertos patrones tengan que ser rojos directamente.

## Dónde se detiene la prueba

Cada número finito de tablas requiere una construcción propia. Para enlazarlas se eligen posiciones cada vez menores dentro de una lista finita. Esa elección tiene que acabarse. Por eso no podemos concluir que haya una única sucesión de infinitas tablas, de tipo $\omega^3$.

En términos precisos, el artículo prueba la alternativa en ZFC para todo $\beta<\omega^3$ y todo $2\le n<\omega$. También la prueba en el primer ordinal no numerable $\omega_1$ y en el ordinal inicial del tamaño del continuo. Queda por resolver el rango $\omega^3\le\beta<\omega_1$ cuando $n\ge4$.

[El trabajo de Jones de 2018](https://doi.org/10.1090/proc/13503) llega a $\omega\cdot2+1$ para todo tamaño azul finito en $\omega_1$. Para cuatro puntos azules, [Komjáth, apartado 10/A](https://doi.org/10.1017/bsl.2025.1), atribuye a Schipperus un resultado inédito hasta $\omega^2+1$ en ese orden. [Rusakiewicz](https://github.com/AshSparkSoftware/erdos70-real-orders/blob/7f1e9c0db633709e5520cd13e87d6015d86d6027/proof.md) presenta la cota de Jones en subconjuntos no numerables de la recta y trata objetivos mayores bajo condiciones de regularidad.

DotCSV impulsó y financió el trabajo. OpenAI Codex desarrolló la demostración y la formalización parcial. Otras instancias de IA revisaron el argumento. Lean comprobó la selección final de las tablas suponiendo las propiedades preparadas a mano. La revisión de especialistas y la prioridad científica siguen pendientes.
