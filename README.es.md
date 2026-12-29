# Problemas de Erdős · DotCSV

Imagina que escribes una lista de números y te prohíben añadir cualquier suma de términos consecutivos anteriores. ¿Podrías conservar una gran parte de los enteros? Así empieza el [problema #839](problems/839/README.es.md). Otras preguntas de este proyecto tratan de colorear redes infinitas o de encontrar patrones entre factores primos.

Usamos IA para desarrollar demostraciones, buscar errores y formalizar resultados en Lean. En cada ficha explicamos la pregunta, qué hemos intentado y qué queda por comprobar.

[English](README.md) · **29 de diciembre de 2026 · 20 problemas · 32 dictámenes públicos recogidos** · [1 fe de erratas](https://erdosproblemaday.com/submission/stgcnu)

## Cómo leer los colores

Cada color resume la revisión por IA de **un envío** en [Erdős Problem a Day](https://erdosproblemaday.com/submissions). Un verde puede corresponder a un caso particular. Lean comprueba el enunciado preciso de cada archivo. La revisión científica y la prioridad se evalúan por separado.

| 🟢 6 verificados | 🟡 11 parciales | ⚪ 14 sin verificar | 🔴 1 refutado |
|---|---|---|---|
| Argumento comprobado | Parte comprobada | Pasos clave sin comprobar | Error en la prueba |

## Avances por problema

| Problema | Dictámenes | Estado actual |
|---|---|---|
| [#918 · Una paleta infinita](problems/918/README.es.md) | [🟢 1](https://erdosproblemaday.com/submission/w7bjbd) | Respuesta afirmativa completa a la segunda pregunta en ZFC, con ℵ<sub>ω+1</sub> vértices. Comprobada en dos versiones de Lean. Falta revisión humana. |
| [#919 · Cuándo se agotan los colores](problems/919/README.es.md) | [🟢 1](https://erdosproblemaday.com/submission/jhvjxb) | Respuesta afirmativa completa al apartado ℵ₁ en ZFC. Honzík ya enunció el fallo de compacidad en ω₂. Falta revisión humana. |
| [#70 · Ternas de puntos de la recta](problems/70/RESUMEN.md) | [⚪ 1](https://erdosproblemaday.com/submission/g7qbbk) | [Nuevo artículo](problems/70/omega/RESUMEN.md) para ω^ω+1 frente a todo tamaño azul finito. El dictamen corresponde a la cota anterior, β < ω³. |
| [#474 · Parejas de reales](problems/474/README.es.md) | — | Consistencia relativa con continuo ℵ₃ para paletas finitas. La pregunta específica pide ℵ₂. |
| [#1168 · Redes sin triángulos de color](problems/1168/RESUMEN.md) | [🟡 1](https://erdosproblemaday.com/submission/6dts3p) | Dos criterios suficientes. Lean verifica el primero y un resultado sobre ultrafiltros. La prueba de consistencia está en papel. Sigue abierto en ZFC. |
| [#1218 · Colorear ternas](problems/1218/RESUMEN.md) | [🟡 1](https://erdosproblemaday.com/submission/wzv9xk) | Con GCH, cualquiera de dos principios de cuadrado da la coloración buscada. Lean verifica ambas implicaciones. Sigue abierto si basta GCH. |
| [#839 · Sumas consecutivas](problems/839/README.es.md) | 🟢 2 | Dos cotas verificadas. Falta saber si la densidad natural inferior o la logarítmica tienen que ser cero. |
| [#1170 · Dos colores y órdenes infinitos](problems/1170/README.es.md) | 🟢 1 🟡 1 | Propuesta de respuesta negativa completa. Lean verifica la construcción. Falta revisión de especialistas. |
| [#25 · Reglas que se activan al contar](problems/25/README.es.md) | ⚪ 4 | Cuatro casos restringidos comprobados en Lean. Queda el caso general. |
| [#243 · Sumas de recíprocos](problems/243/README.es.md) | 🟢 1 🟡 1 ⚪ 1 | [Adenda sobre la cota unilateral](problems/243/addendum/). El resultado de tasa fija ya tenía antecedente. |
| [#261 · Muchas formas de escribir un número](problems/261/README.es.md) | 🟡 1 | Se comprobó la complejidad de bloques. Falta revisar la ramificación del teorema 4. |
| [#400 · Divisibilidad de factoriales](problems/400/README.es.md) | 🟡 1 🔴 1 | Retiramos la prueba de la cota 1,28. El trabajo con un número creciente de factores recibió una revisión parcial. |
| [#460 · Elegir números coprimos](problems/460/README.es.md) | 🟡 1 ⚪ 2 | [Guía de las densidades](problems/460/addendum/) y [lema de las colas](problems/460/addendum/tails.pdf). La revisión previa cubre algunos pasos. |
| [#461 · Factores primos pequeños](problems/461/README.es.md) | ⚪ 1 | [Coincidencia cuadrática con módulos arbitrarios](problems/461/addendum/RESUMEN.md). Recuento finito comprobado en Lean. Falta la cota sin restricciones. |
| [#691 · Cubrir enteros con múltiplos](problems/691/README.es.md) | 🟡 2 | Henriksson publicó antes una respuesta general. Retiramos la atribución de prioridad. |
| [#1094 · Primos en coeficientes binomiales](problems/1094/README.es.md) | ⚪ 3 | [Una adenda para las tres cotas](problems/1094/addendum/) con guía de la clasificación de 1988. Sigue abierta la finitud. |
| [#1175 · Colorear sin triángulos](problems/1175/README.es.md) | 🟡 1 | Se comprobó la construcción de una etapa. Falta revisar la iteración para cualquier objetivo no numerable. |
| [#195 · Progresiones en una lista](problems/195/README.es.md) | — | [Artículo y certificado](problems/195/rays/). Evitar progresiones de cuatro en un semieje fuerza muchos cruces en los dos sentidos en una misma división. |
| [#1192 · Bases aditivas](problems/1192/README.es.md) | ⚪ 1 | [Convoluciones y dígitos](problems/1192/convolution/RESUMEN.md) y una [adenda independiente sobre toros finitos](problems/1192/addendum/). |
| [#1210 · Coprimos cerca de un objetivo](problems/1210/README.es.md) | 🟡 1 ⚪ 1 | [Nueva prueba del lema (8)](problems/1210/addendum/) en media. Sigue abierta la desigualdad puntual. |

## Reproducir los resultados

- **#918** · [Resumen divulgativo](problems/918/RESUMEN.pdf) · [Artículo](problems/918/paper.pdf) · [Lean 4.37.1](problems/918/lean/) · [Lean 4.34.1 con Formal Conjectures](problems/918/checks/compat-4.34.1/) · [Verificaciones](problems/918/checks/)
- **#919** · [Resumen divulgativo](problems/919/RESUMEN.pdf) · [Artículo](problems/919/paper.pdf) · [Lean 4.37.1](problems/919/lean/) · [Verificaciones](problems/919/checks/)
- **#70** · [Artículo actualizado](problems/70/omega/omega.pdf) · [Resumen](problems/70/omega/RESUMEN.md) · [Comprobaciones](problems/70/omega/)
- **#474** · [Artículo](problems/474/triangular/triangular.pdf) · [Resumen](problems/474/triangular/RESUMEN.md)
- **#1192** · [Artículo](problems/1192/convolution/convolution.pdf) · [Resumen](problems/1192/convolution/RESUMEN.md)
- **#195** · [Progresiones en el semieje](problems/195/rays/rays.pdf) · [Certificado](problems/195/rays/certificate.json) · [Dos verificadores](problems/195/rays/)
- **#243** · [Cota unilateral](problems/243/addendum/addendum.pdf) · [Criba y recuento](problems/243/addendum/)
- **#460** · [Densidades](problems/460/addendum/addendum.pdf) · [Colas uniformes](problems/460/addendum/tails.pdf) · [Guía y comprobaciones](problems/460/addendum/)
- **#461** · [Coincidencia cuadrática](problems/461/addendum/addendum.pdf) · [Separación](problems/461/addendum/separation.pdf) · [Referencias enteras](problems/461/addendum/integer.pdf) · [Lema en Lean y pruebas auxiliares](problems/461/addendum/) · [Resumen](problems/461/addendum/RESUMEN.md)
- **#1094** · [Tres cotas](problems/1094/addendum/addendum.pdf) · [Clasificación y dependencias](problems/1094/addendum/)
- **#1192** · [Toros finitos](problems/1192/addendum/addendum.pdf) · [Ejemplos con cónicas](problems/1192/addendum/)
- **#1210** · [Estimación en media](problems/1210/addendum/addendum.pdf) · [Guía del lema (8)](problems/1210/addendum/)
- **#70 · 21-XII** · [Resumen divulgativo](problems/70/RESUMEN.md) · [Artículo](problems/70/paper.pdf) · [Lean 4.37.1](problems/70/FORMALIZATION.md) · [Pruebas finitas](problems/70/tests/)
- **#1168** · [Resumen divulgativo](problems/1168/RESUMEN.md) · [Criterios](problems/1168/paper.pdf) · [Lean 4.37.1](problems/1168/lean/) · [Ultrafiltros](problems/1168/character/) · [Consistencia](problems/1168/forcing/)
- **#1218** · [Resumen divulgativo](problems/1218/RESUMEN.md) · [Artículo](problems/1218/paper.pdf) · [Lean 4.37.1](problems/1218/lean/) · [Comparación con el catálogo](problems/1218/checks/Compare1218.lean)
- **#1170** · [Resumen divulgativo](problems/1170/proof/solution/RESUMEN.md) · [Artículo](problems/1170/proof/solution/paper.pdf) · [Lean 4.32](problems/1170/proof/lean/)
- **#25** · [Cuatro proyectos en Lean 4.37](problems/25/lean/) · [Corrección](problems/25/lean/9sdnbe/erratum.md) · [Comparaciones](problems/25/lean/COMPARISON.md)
- **#839** · [Construcción](problems/839/7beev2/submission.md) · [Cotas](problems/839/u73rwx/submission.md) · [Verificador de certificados](problems/839/u73rwx/verify.py)

DotCSV utilizó OpenAI Codex para investigar, redactar y comprobar los resultados. Otro sistema de IA produjo las formalizaciones iniciales del #25. Si encuentras un error, abre una incidencia con el número del problema, el commit y el primer paso que no puedas justificar.
