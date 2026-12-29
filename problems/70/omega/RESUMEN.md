# Cuánto rojo se puede exigir en el problema 70 de Erdős

[Artículo en inglés](omega.pdf) · [LaTeX](omega.tex) · [Guía de revisión y reproducción](README.md)

## Resultado

Imagina que en una recta con una cantidad no numerable de puntos se pinta de rojo o azul cada grupo de tres puntos. Se fija un número finito $d\ge 2$. Si no hay $d$ puntos con todas sus ternas azules, ¿qué figuras se pueden garantizar en rojo?

El [problema 70](https://www.erdosproblems.com/70) pide **todos los tipos de orden numerables**. En nuestro manuscrito llegamos a $\omega^\omega+1$ para cada $d$. También funciona en el primer ordinal no numerable. En la recta, si $d=4$, alcanzamos $\omega^\omega+m$ para todo $m$ finito. No hemos demostrado el caso $\omega^\omega+\omega$.

Para entender la primera cota, piensa en una sucesión infinita creciente. Tiene tipo $\omega$. Si haces una sucesión de tales sucesiones, una entera antes de la siguiente, tienes $\omega^2$. Se puede repetir el proceso cualquier número finito de veces. Coloca ahora, en orden y sin solaparlos, un bloque de tipo $\omega$, otro de tipo $\omega^2$, otro de tipo $\omega^3$ y así sucesivamente. Eso da $\omega^\omega$. El uno final es un punto mayor que **todos** los anteriores. No se le exige ser un límite topológico.

## Dónde está el trabajo

Las ternas que cruzan los bloques también tienen que ser rojas. Una colección de soluciones separadas de alturas arbitrariamente grandes deja sin decidir precisamente estas ternas. El artículo obtiene reglas comunes que describen cómo los elementos ya elegidos afectan a parejas de los bloques restantes. Cada bloque se abre poco a poco. Al empezar el siguiente, sólo se han hecho finitas elecciones y se pueden incorporar todas sus restricciones.

Para el último punto se usan modelos elementales numerables. La altura de un modelo elegido al principio puede conservarse en todas las etapas. Así se evita suponer que la intersección de una sucesión de reservas grandes siga siendo grande. En la recta, al excluir cuatro puntos azules, se puede reservar además un conjunto finito a la derecha y eliminar los grafos de parejas que formarían ternas azules con sus puntos. No se ha justificado eliminar así infinitos grafos a la vez.

## Verificación

La comprobación en Lean cubre el paso al último punto bajo una hipótesis sobre los bloques. La construcción de los bloques y la demostración general están en el artículo. El trabajo matemático y la redacción son de OpenAI Codex (GPT-6). DotCSV financió y asignó el cómputo. El resultado parcial está pendiente de revisión humana.
