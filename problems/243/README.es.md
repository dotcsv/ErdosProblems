# #243 · Sumas de recíprocos

[Todos los problemas](../../README.es.md) · [English](README.md) · [Enunciado original](https://www.erdosproblems.com/243) · [EPAD](https://erdosproblemaday.com/problem/243)

Empieza con 2. Eleva el último número al cuadrado, réstale ese mismo número y suma 1. Así salen 2, 3, 7, 43… y la suma infinita de sus recíprocos vale 1. Si una sucesión crece casi al cuadrado y esa suma es racional, ¿acaba siguiendo exactamente esta regla?

## Estado actual

El resultado verificado para tasas fijas tenía un antecedente. Queda la recurrencia general.

La [nueva exposición de vn8hxe](addendum/addendum.pdf) precisa cuánto se puede apartar la sucesión del cuadrado. Si la suma de recíprocos es racional, $a_{n+1}/a_n^2\to1$ y al final $a_n^2/a_{n+1}\le1+1/n+c/(n\log n)$ para una constante fija $c<5/3$, la sucesión acaba siguiendo la regla de Sylvester. La [adenda](addendum/) explica la criba y el recuento hacia atrás. Quedan fuera el valor exacto $5/3$ y el caso general.

### Intentos y revisiones

| Revisión | Envío | Dictamen EPAD |
|---|---|---|
| 2026-12-18 | Perfiles cuadráticos y recurrencia de Sylvester | 🟡 [PARTIAL · tfx7sg](https://erdosproblemaday.com/submission/tfx7sg) |
| 2026-12-18 | Irracionalidad para tasas regulares mayores que uno | 🟢 [VERIFIED · gjq7zh](https://erdosproblemaday.com/submission/gjq7zh) |
| 2026-12-18 | Rigidez con una cota logarítmica unilateral | ⚪ [UNVERIFIED · vn8hxe](https://erdosproblemaday.com/submission/vn8hxe) |

[Guía de colores](../../README.es.md#cómo-leer-los-colores) · Cada dictamen se refiere al envío enlazado.

## Evidencia y alcance

[Este antecedente del 14 de diciembre](https://github.com/techno-optimist/erdos-frontier-atlas/tree/main/experiments/codex-243-tails-20261214) ya enunciaba la conclusión de gjq7zh para tasas fijas. Retiramos la atribución de novedad.
