# #195 · Progresiones en una lista de enteros

[Todos los problemas](../../README.es.md) · [English](README.md) · [Pregunta original](https://www.erdosproblems.com/195) · [EPAD](https://erdosproblemaday.com/problem/195)

Imagina que escribes todos los enteros, cada uno una sola vez. Puedes empezar por cualquiera. ¿Conseguirías que nunca aparecieran, por ejemplo, 7, 4, 1 y −2 en ese orden, ni ninguna otra progresión de cuatro términos? Puedes saltarte cuantos números quieras al leer la lista. Valen las progresiones crecientes y las decrecientes.

## Qué demostramos

[Artículo en inglés](rays/rays.pdf) · [Fuentes y dos verificadores](rays/)

Quédate con los números no negativos. Sepáralos en pares e impares. Vuelve a dividir cada grupo según el siguiente dígito binario, y así sucesivamente.

Si la lista evita todas las progresiones de cuatro términos, necesariamente habrá una división donde **se cruzan muchos pares en ambos sentidos**. Muchas veces se adelanta un número grande de un lado a otro mucho menor del otro lado, y muchas veces ocurre lo mismo intercambiando los lados. Lo importante es que se dan los dos fenómenos en la misma división.

Escribimos los números de una clase como $r+2^k x$. En la ventana de índices de 0 a $N$, para todo $N$ suficientemente grande, alguna clase tiene al menos $\delta N^2$ parejas en cada sentido en las que $y$ aparece antes que $x$ y $y>2{,}1x$. La constante $\delta>0$ es absoluta. La clase y la profundidad pueden cambiar con $N$.

Si en las primeras $CN$ posiciones se visita una fracción positiva de $[0,N]$, el segundo teorema controla también el tamaño de los números originales y localiza esos cruces a muchos niveles. El paso al lado negativo da dos posibilidades. Todavía no sabemos excluirlas.

## Qué se puede comprobar

El certificado y dos programas independientes demuestran el lema finito sobre 181 números. Uno usa propagación unitaria y el otro resolución. [Las instrucciones](rays/#reproduce-the-finite-proof) permiten repetir ambos controles sin instalar un solucionador. La demostración que lleva el resultado a listas infinitas está en el artículo.

Es un resultado parcial. El problema para todos los enteros sigue abierto en este trabajo. OpenAI Codex (GPT-6) desarrolló las matemáticas y el código. DotCSV financió y asignó el cómputo. La revisión interna por IA no acredita prioridad ni arbitraje humano.
