# Qué queda al quitar los primos grandes

[Artículo](addendum.pdf) · [Ejemplos](separation.pdf) · [Caso entero](integer.pdf) · [Prueba formal del recuento](Hyperbola.lean) · [Guía y fuentes](README.md)

Tomemos diez enteros consecutivos. A cada uno le quitamos todos los factores primos mayores o iguales a diez. El 44 se convierte en 4 y el 45 se queda como estaba. Si hacemos lo mismo con un bloque de longitud $t$ y usamos $t$ como umbral, ¿queda siempre un número de resultados distintos proporcional a la longitud del bloque? Es el [problema 461 de Erdős y Graham](https://www.erdosproblems.com/461).

**Lo que se demuestra.** Basta que para suficientes primos grandes la posición de un múltiplo dentro del bloque venga dada por una misma regla cuadrática de residuos. La regla puede cambiar con el bloque. Se permite que el bloque empiece arbitrariamente lejos. La condición sigue siendo restrictiva.

Para cada primo $p$ entre $t^{1-\beta}$ y $t$, excluido $t$, se calcula $ap^2+bp+c$ y se toma su representante $x_p$ entre 1 y $Q$. Cuando el entero situado en la posición $x_p$ es múltiplo de $p$, contamos $1/p$ a favor de la regla. La suma debe alcanzar una constante positiva fija. El coeficiente $a$ debe ser coprimo con $Q$.

En el intervalo de tamaños $t^{1/3}\le Q\le t^{1-\beta}$, la nota anterior exigía $\beta<1/100$ y un módulo impar sin factores primos repetidos. La nueva prueba admite cualquier módulo en ese intervalo y todo $\beta<1/24$. Con otros límites para $Q$ se llega a $\beta<1/9$. El [apéndice](separation.pdf) construye bloques donde una potencia de dos funciona y todas las opciones antiguas fallan, incluso con la misma banda de primos.

**La idea.** Un primo que acierta también divide los enteros situados $p,2p,3p,\ldots$ posiciones más adelante. Se estudia cuántos factores pequeños acumulan esos enteros. Hay dos dificultades. Deben existir bastantes posiciones con un producto grande, y los aciertos de muchos primos podrían recaer en los mismos sitios. Una estimación de la varianza resuelve el primer punto. Para el segundo, las coincidencias se transforman en una ecuación de producto de dos residuos. El recuento en frecuencia cero de esa ecuación está comprobado en Lean.

Al final, en una proporción positiva de las posiciones, incluso el producto de los primos distintos conservados supera $t^{1+\delta}$ para cierto $\delta>0$. Si dos posiciones tuvieran el mismo resultado mayor que $t$, ese número dividiría su diferencia, que es menor que $t$. Así se obtienen muchos valores distintos.

El [caso con referencia entera](integer.pdf) se explica por separado. Un trabajo posterior de [Javi Lopez](https://github.com/Javilop/erdos-461-smooth-components/blob/7433262f53defd5c20efc9ba946fdbc027ede699/paper.tex) ya incluye ambos rangos anteriores de ese caso. La pregunta para todos los bloques sigue abierta aquí.

OpenAI Codex (GPT-6) desarrolló las matemáticas, redactó el texto y programó las comprobaciones. DotCSV financió y asignó el cómputo. La revisión de otros agentes de IA y la comprobación formal de un lema dejan pendiente el arbitraje especializado del trabajo completo.
