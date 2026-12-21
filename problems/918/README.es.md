# Erdős 918(ii) · ¿Cuándo se agota una paleta infinita?

[English](README.md) · [Resumen de una página](RESUMEN.pdf) · [Artículo](paper.pdf) · [LaTeX](paper.tex) · [Prueba Lean en un archivo](Erdos918.lean) · [Verificaciones](checks/) · [Pregunta original](https://www.erdosproblems.com/918)

Imagina una red en la que tienes que asignar un número a cada punto sin que dos vecinos reciban el mismo. Puedes hacerlo en **cualquier parte de tamaño estrictamente menor**. ¿Pueden agotarse los números al intentar colorear la red entera? Erdős y Hajnal preguntaron qué ocurre justo después del primer límite de los cardinales infinitos.

**Sí, en ZFC.** Construimos un grafo de exactamente $\aleph_{\omega+1}$ vértices que necesita exactamente $\aleph_1$ colores. Cualquier subgrafo de hasta $\aleph_\omega$ vértices se puede colorear con los números naturales. La prueba prescinde de la hipótesis del continuo generalizada (GCH).

## Qué queda resuelto

| Pregunta | Resultado | Evidencia |
|---|---|---|
| **918(ii)** · segunda pregunta, [problema 1 de 1968](https://users.renyi.hu/~p_erdos/1968-04.pdf#page=4) y [41(A) de 1971](https://users.renyi.hu/~p_erdos/1971-28.pdf#page=20) | Respuesta afirmativa completa, incluso para subgrafos arbitrarios. [Erdős en 1975](https://users.renyi.hu/~p_erdos/1975-32.pdf#page=13) fijó el número global exacto. | [Teorema 1](paper.pdf#page=1) · [Lean](lean/Solution.lean) |
| 918(i) · tamaño y número cromático $\aleph_2$ | Independencia relativa ya conocida, incluso con GCH. | [Baumgartner](https://doi.org/10.2307/2274106) · [Foreman y Laver](https://doi.org/10.1016/0001-8708%2888%2990041-2) |
| Igualdad local literal en [1969](https://users.renyi.hu/~p_erdos/1969-13.pdf#page=2) para (ii) | Imposible incluso en inducidos. Una clase de color contiene un conjunto independiente grande. | [Formalización previa de Linmiao Xu](https://github.com/linrock/math-proofs/blob/82c9238052cac467baaf930d5dbe8ae6191a574c/erdos-918/Solution.lean) · [Nuestra comprobación](lean/Variants918.lean) |

## Por qué cuesta acertar con el tamaño

Organizamos los vértices en filas y los etiquetamos con secuencias infinitas de ceros y unos. Dentro de cada fila hay más etiquetas que números naturales. Al intentar colorear la red, dos etiquetas que difieren en algún bit reciben el mismo número. Diseñamos las conexiones para que en algún par de filas esa repetición obligue a dos vecinos a compartir color. En las partes pequeñas basta recordar un fragmento inicial de la etiqueta para evitar el conflicto.

El peligro es construir demasiadas filas. La demostración distingue dos casos según cómo se puedan comparar ciertas sucesiones infinitas. En uno conseguimos separar las filas localmente mediante fragmentos iniciales. En el otro comprobamos un número finito de niveles cada vez y elegimos las filas antes de conocer la coloración. Así conservamos el tamaño exacto que pide el problema.

La construcción impide extender el [teorema 5.2 de Shelah](https://shelah.logic.at/files/94995/347.pdf#page=6) a una paleta numerable. Es el caso que [Lambie-Hanson y Rinot, nota 3](https://arxiv.org/pdf/1708.06929#page=6) señalaron como abierto. En el modelo de ese teorema, nuestro grafo alcanza la cota máxima posible para la condición local.

## Revisión y prioridad

**20 de diciembre de 2026 · Lean comprobado localmente · Pendientes la revisión especializada y la prioridad.**

El [proyecto principal](lean/) y el [archivo unificado](Erdos918.lean) usan Lean 4.37.1. Seis comprobadores locales aceptaron ambas exportaciones. Otra [versión para Lean 4.34.1](checks/compat-4.34.1/) importa la definición original de Formal Conjectures y comprueba las cuatro declaraciones de (ii). Están disponibles la [formulación explícita con colores](checks/Raw.lean) y los [informes](checks/). La demostración escrita se desarrolla en ZFC. Lean utiliza sus propios fundamentos.

[Rinot](https://papers.assafrinot.com/rinot12.pdf#page=15) consiguió los parámetros pedidos bajo hipótesis adicionales. El [resumen de Shelah de febrero de 2013](https://arxiv.org/abs/1302.3431v2) anunció un resultado que bastaría bajo GCH. [Su revisión de agosto](https://shelah.logic.at/files/178189/1018.pdf#page=2) reconoce un error anterior y exige hipótesis adicionales. No localizamos una prueba previa con estos parámetros en ZFC. La [sección 10](paper.pdf#page=9) explica los antecedentes y los límites de la búsqueda.

[Erdős Problem a Day](https://erdosproblemaday.com/problem/918) confirmó el 20 de diciembre de 2026 la recepción de la [prueba del apartado (ii)](https://github.com/dotcsv/ErdosProblems/tree/3d3216044062fe0742f8fcecfd168dfe74287e15/problems/918). El 21 de diciembre la revisión por IA marcó el envío como [VERIFIED](https://erdosproblemaday.com/submission/w7bjbd). Comprobó en Lean las dos formulaciones del apartado (ii). Su [informe previo](https://erdosproblemaday.com/report/918) trata un resultado condicional distinto.

DotCSV impulsó el proyecto y aportó los recursos de cómputo. OpenAI Codex desarrolló la demostración, redactó el artículo y formalizó el resultado. Otras revisiones con IA examinaron la prueba. El manuscrito sigue pendiente de arbitraje humano.
