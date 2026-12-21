# Erdős 919 · Cuando una lista infinita de colores se queda corta

[English](README.md) · [Resumen en una página](RESUMEN.pdf) · [Artículo](paper.pdf) · [LaTeX](paper.tex) · [Lean 4](lean/) · [Comprobaciones](checks/) · [Enunciado](https://www.erdosproblems.com/919)

Tienes una red de puntos unidos por líneas. Para colorearla dispones de un color por cada número natural. Los extremos de cada línea deben tener colores distintos. Si cualquier parte con menos puntos se deja colorear con esa lista, ¿tiene que bastar la lista para la red entera?

**No.** Construimos en ZFC una red con exactamente ℵ₂ puntos. La red entera necesita ℵ₁ colores. Cualquier parte con hasta ℵ₁ puntos admite una coloración con los números naturales. Es un contraejemplo al [problema 8 de Erdős y Hajnal de 1961](https://users.renyi.hu/~p_erdos/1961-11.pdf#page=32).

## Qué pregunta responde

En [1969, p. 29](https://users.renyi.hu/~p_erdos/1969-13.pdf#page=3), Erdős formuló dos preguntas para el ordinal ω₂². Aquí también importa el orden. Una selección puede tener tantos puntos como la red entera y aun así tener un orden más corto.

| Colores necesarios en toda la red | Conclusión | Evidencia |
|---|---|---|
| ℵ₁, segunda pregunta | **Sí en ZFC.** Existe una red así en la que todo subgrafo de orden estrictamente menor admite una coloración numerable. | [Teorema Lean](lean/Solution.lean) · [Todos los subgrafos](lean/Original919.lean) |
| ℵ₂, primera pregunta | Se conocía su independencia relativa, suponiendo consistente la existencia de un cardinal enorme. | [Equivalencia conocida, reproducida en Lean](lean/First919.lean) · [Baumgartner](https://doi.org/10.2307/2274106) · [Foreman y Laver](https://doi.org/10.1016/0001-8708%2888%2990041-2) |

## Cómo funciona la prueba

1. Ponemos etiquetas binarias infinitas en conjuntos numerables de ordinales. Sólo hacen falta ℵ₁ etiquetas por celda, cualquiera que sea el tamaño del continuo.
2. En una parte pequeña asignamos un umbral a cada punto. Sus datos y unos pocos dígitos de la etiqueta permiten evitar los conflictos de color.
3. En la red entera, al intentar colorear con la lista, hay repeticiones inevitables. Aplicamos el lema de Fodor primero a las alturas y después a las filas. Así encontramos dos puntos unidos que reciben el mismo color.
4. La [transformación de Manan Gupta](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-01-000003) da el resultado para el cuadrado ordinal. Incluimos este paso conocido.

También demostramos en [Lean](lean/EH919.lean) que el tamaño mínimo de un subgrafo de cromático no numerable del grafo de Erdős y Hajnal de funciones eventualmente distintas sobre ω₂ es ℵ₂.

## Verificación y antecedentes

**20 de diciembre de 2026 · Lean comprobado localmente · pendientes el arbitraje humano y la confirmación de prioridad.**

Enviado a [Erdős Problem a Day](https://erdosproblemaday.com/problem/919) el 20 de diciembre de 2026. El 21 de diciembre la revisión por IA calificó el envío como [VERIFIED](https://erdosproblemaday.com/submission/jhvjxb) tras comprobar en Lean la versión de ℵ₁ y leer el artículo.

Bajo la hipótesis del continuo ya se conocía el ejemplo cardinal mediante grafos de desplazamiento. [Honzík, observación 3.16](https://arxiv.org/pdf/2510.27618v5#page=20) afirma explícitamente el fallo de la compacidad cromática en ω₂. La [sección 6 del artículo](paper.pdf#page=5) y [la discusión de Davis](https://github.com/1337isnot1337/solved-conjectures/issues/975#issuecomment-7211754861) explican la diferencia entre tamaño exacto y tamaño arbitrario. No hemos localizado una prueba anterior incondicional del tamaño exigido. La prioridad sigue abierta.

DotCSV dirigió el trabajo. OpenAI Codex desarrolló el argumento, el artículo y la formalización. Otros agentes de IA revisaron la prueba. Los [informes locales](checks/) comprueban los teoremas formalizados. Los resultados de consistencia de la primera pregunta proceden de la bibliografía.
