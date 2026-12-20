# ¿Cuánto cuesta eliminar todas las excepciones?

Imagina un conjunto infinito de puntos y una regla que califica ciertos subconjuntos como grandes. La intersección de dos conjuntos grandes también debe ser grande. Si divides el universo en dos partes, exactamente una de ellas se considera grande. Además, exigimos que cada conjunto grande tenga tantos puntos como el universo entero. Los matemáticos llaman a esta regla **ultrafiltro uniforme**.

Queremos una lista de conjuntos grandes que permita reconocerlos a todos. En la versión estricta, dentro de cada conjunto grande debe caber por completo algún miembro de la lista. En la versión tolerante, se permite que se salgan algunos puntos, siempre que sean menos, en sentido cardinal, que el tamaño del universo.

En 2019 Moti Gitik [preguntó si se puede pasar de una versión a la otra](https://www.math.tau.ac.il/~gitik/str-spectrum2.pdf#page=6) en los cardinales singulares. La dificultad aparece porque en ciertos infinitos muy grandes bastan, por ejemplo, una cantidad numerable de excepciones para llegar tan lejos como se quiera. Eliminar todo lo que hay al principio no consigue eliminarlas.

**El resultado es que las listas mínimas de las dos versiones tienen el mismo tamaño.** Hay que permitir cambiar la lista. Una familia que funciona con excepciones puede fallar en la versión estricta.

## La idea

Para entender el caso difícil fijamos una cota para el número de excepciones. Dividimos los puntos en bloques. Si un conjunto grande se puede repartir entre pocos colores de modo que ningún color llene, en tamaño, uno de los bloques, dividimos cada bloque en trozos según los colores. Los puntos elegidos pasan a bloques estrictamente menores.

Un punto sólo puede pasar por un número finito de reducciones estrictas. De otro modo tendríamos una sucesión infinita de tamaños cardinales cada vez menores, algo imposible. El historial de cada punto es, por tanto, finito. Esta observación mantiene bajo control el número de bloques aun cuando repetimos la operación muchas veces.

Si el proceso sigue durante tantas etapas como puntos hay, los conjuntos grandes elegidos ya permiten esquivar cualquier conjunto pequeño. Si se detiene, los bloques finales tienen una propiedad especial. Podemos ordenar cada bloque y marcar todo lo que precede a una excepción. La zona marcada no puede ser grande, pues cada punto marcado podría colorearse por la excepción que lo hizo entrar en esa zona. Sería otra división válida, contradiciendo que el proceso terminó.

Ahora la lista tolerante permite encontrar un miembro que apenas entra en la zona marcada. Recortando el principio de ese miembro en cada bloque eliminamos todas las excepciones. Aunque parece que harían falta tantas instrucciones como posibles conjuntos de excepciones, basta guardar el tamaño del corte, una cota inicial y el miembro de la lista. La cuenta total no supera el tamaño de la lista original.

## Qué se ha comprobado

* [El manuscrito](paper.pdf) demuestra la igualdad para cada ultrafiltro uniforme sobre cualquier conjunto infinito. También da una fórmula sobre ideales maximales que prescinde de una condición aritmética de [Marton y Repický, proposición 6.4(c)](https://arxiv.org/pdf/2502.08506#page=15).
* [La formalización en Lean 4](FilterCharacter.lean) cubre ambos resultados. Los [seis verificadores locales](checks/kernels.json) aceptaron la exportación. La prueba depende de los tres axiomas estándar de Lean.
* Este trabajo surgió al estudiar el [problema de Erdős 1168](https://www.erdosproblems.com/1168). Aclara qué significa pedir una base pequeña. La existencia de esa base sigue siendo una hipótesis adicional en el criterio para la coloración.
* DotCSV impulsó el proyecto y aportó los recursos de cómputo. OpenAI Codex desarrolló los argumentos y las pruebas formales. El manuscrito queda abierto a revisión matemática independiente. La verificación formal no establece prioridad bibliográfica.
