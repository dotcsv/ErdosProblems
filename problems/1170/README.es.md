# #1170 · Dos colores y órdenes infinitos

[Todos los problemas](../../README.es.md) · [English](README.md) · [Enunciado original](https://www.erdosproblems.com/1170) · [EPAD](https://erdosproblemaday.com/problem/1170)

Imagina una fila ordenada de puntos. Pinta de rojo o azul la unión entre cada pareja. ¿Permiten los axiomas usuales de la teoría de conjuntos que, en una fila de tipo ω₂, cualquier coloreado deje grupos de un solo color de todos los tipos de orden menores? El orden importa. Dos listas infinitas pueden tener el mismo tamaño aunque solo una tenga último elemento.

## Estado actual

Propuesta de respuesta negativa completa. Lean verifica la construcción. Falta revisión de especialistas.

El 21 de diciembre de 2026, [Erdős Problems](https://www.erdosproblems.com/1170) enlazó la entrada de [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000132&version=1) en su apartado de novedades. El enlace no implica que los responsables del catálogo avalen la solución.

### Intentos y revisiones

| Revisión | Envío | Dictamen EPAD |
|---|---|---|
| 2026-12-19 | Una coloración que excluye un orden infinito | 🟢 [VERIFIED · czza6n](https://erdosproblemaday.com/submission/czza6n) |
| 2026-12-19 | Bloques ordinales con puntos finales adicionales | 🟡 [PARTIAL · junksm](https://erdosproblemaday.com/submission/junksm) |

[Guía de colores](../../README.es.md#cómo-leer-los-colores) · Cada dictamen se refiere al envío enlazado.

## Evidencia y alcance

[Resumen divulgativo](proof/solution/RESUMEN.md) · [Artículo](proof/solution/paper.pdf) · [Prueba Lean](proof/lean/Erdos1170.lean)

Basta excluir un solo tipo de orden menor que ω₂. La construcción excluye ω₁² + ω². El artículo explica el paso a la pregunta de consistencia en ZFC. Lean comprueba la obstrucción combinatoria. La formalización de la deducción en lógica de primer orden sigue pendiente. El segundo envío trata una variante con hipótesis adicionales.
