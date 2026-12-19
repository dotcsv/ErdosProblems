# Problemas de Erdős · DotCSV

Este repositorio reúne los avances públicos del proyecto. Cada carpeta corresponde al número del [catálogo de problemas de Erdős](https://www.erdosproblems.com/). El [índice completo](README.md) enlaza los 13 problemas y sus dictámenes.

## Por dónde empezar

- **[#1170](problems/1170/)**. Proponemos una respuesta negativa a la pregunta de consistencia simultánea. El [resumen divulgativo](problems/1170/proof/solution/RESUMEN.md) explica por qué basta excluir un solo tipo de orden. Lean verifica el contraejemplo combinatorio. El [artículo](problems/1170/proof/solution/paper.pdf) desarrolla la justificación en ZFC. Queda pendiente la revisión de especialistas.
- **[#25](problems/25/)**. Cuatro resultados parciales con pruebas formales en Lean. La pregunta general sigue abierta en este trabajo. Uno de los textos se acompaña de una [fe de erratas](problems/25/lean/9sdnbe/erratum.md).
- **[#839](problems/839/)**. Una construcción y varias cotas para sucesiones que evitan sumas consecutivas. Se incluye el código para reproducir los cuatro certificados finitos.

## Cómo interpretar las revisiones

Las etiquetas de Erdős Problem a Day se refieren a la revisión por IA de cada envío. Un resultado parcial puede estar verificado aunque el problema siga abierto. Las carpetas distinguen las pruebas escritas de las comprobaciones en Lean y de los experimentos.

El registro conserva la [retirada de la prueba del #400](problems/400/) y las correcciones de prioridad del [#243](problems/243/) y el [#691](problems/691/). Para reproducir un resultado concreto, usa el enlace a la versión exacta del commit y sigue las instrucciones de su carpeta.
