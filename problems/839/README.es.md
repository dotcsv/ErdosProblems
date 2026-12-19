# #839 · Sumas consecutivas

[Todos los problemas](../../README.es.md) · [English](README.md) · [Enunciado original](https://www.erdosproblems.com/839) · [EPAD](https://erdosproblemaday.com/problem/839)

Empieza una lista con 2, 3 y 4. No puedes añadir el 5 porque 2 + 3 = 5. Sí puedes añadir el 6 porque las únicas sumas de bloques consecutivos de dos o más términos son 5, 7 y 9. Si sigues evitando las sumas de términos consecutivos anteriores, ¿tendrá la lista que volverse muy poco densa en algunas escalas?

## Estado actual

Dos cotas verificadas. Falta saber si la densidad natural inferior o la logarítmica tienen que ser cero.

### Intentos y revisiones

| Revisión | Envío | Dictamen EPAD |
|---|---|---|
| 2026-12-18 | Límites de densidad y de la suma de recíprocos | 🟢 [VERIFIED · u73rwx](https://erdosproblemaday.com/submission/u73rwx) |
| 2026-12-18 | Una sucesión con suma de recíprocos casi logarítmica | 🟢 [VERIFIED · 7beev2](https://erdosproblemaday.com/submission/7beev2) |

[Guía de colores](../../README.es.md#cómo-leer-los-colores) · Cada dictamen se refiere al envío enlazado.

## Evidencia y alcance

[Construcción](7beev2/submission.md) · [Cotas superiores](u73rwx/submission.md) · [Verificador](u73rwx/verify.py)

Una sucesión admisible puede acumular una suma de recíprocos casi logarítmica. Por otro lado, la densidad logarítmica superior no supera 9/14 y la densidad natural superior no supera 22783/34560. Una cota positiva todavía deja abierta la posibilidad de que la densidad sea cero.
