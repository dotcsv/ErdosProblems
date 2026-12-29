# #1210 · Coprimos cerca de un objetivo

[Todos los problemas](../../README.es.md) · [English](README.md) · [Enunciado original](https://www.erdosproblems.com/1210) · [EPAD](https://erdosproblemaday.com/problem/1210)

Elige enteros positivos menores que n que no compartan factores primos entre sí. El vecino inmediato de n vale 1, el siguiente vale 1/2 y así sucesivamente. ¿Puede la mejor puntuación superar en una cantidad arbitrariamente grande la suma de los recíprocos de los primos menores que n?

## Estado actual

El caso truncado recibió una revisión parcial. El resultado completo depende del lema (8) sobre intervalos cortos.

La [nueva demostración del lema (8)](addendum/addendum.pdf) cuenta por separado los números que se repiten al tener varios factores primos en la misma franja. Después divide la integral en cuatro tramos. El error medio es $O((\log N)^{-9/8})$ para parámetros fijos dentro del promedio. La sección 5 del original permite variar el extremo usando una malla. La pregunta para cada entero sigue abierta. [Fuentes y guía de lectura](addendum/).

### Intentos y revisiones

| Revisión | Envío | Dictamen EPAD |
|---|---|---|
| 2026-12-18 | Distribución del máximo completo y aproximación periódica | ⚪ [UNVERIFIED · h9kzg4](https://erdosproblemaday.com/submission/h9kzg4) |
| 2026-12-18 | Varianza y distribución de sumas truncadas | 🟡 [PARTIAL · 5y8ej9](https://erdosproblemaday.com/submission/5y8ej9) |

[Guía de colores](../../README.es.md#cómo-leer-los-colores) · Cada dictamen se refiere al envío enlazado.
