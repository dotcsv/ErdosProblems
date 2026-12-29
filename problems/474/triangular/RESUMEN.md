# Parejas de números reales y dos colores

[Artículo en inglés](triangular.pdf) · [LaTeX](triangular.tex) · [Guía de revisión y reproducción](README.md)

Imagina que pintamos cada pareja de números reales con uno de tres colores. ¿Podemos hacerlo de modo que aparezcan los tres colores dentro de cualquier conjunto no numerable de reales? [Erdős](http://elib.mi.sanu.ac.rs/files/journals/publ/77/n071p061.pdf#page=4) preguntó en particular si es compatible con los axiomas usuales de la teoría de conjuntos que esto sea imposible y que haya exactamente $\aleph_2$ reales.

El artículo estudia el cardinal siguiente. Si los axiomas de ZFC son consistentes, también lo son con **exactamente $\aleph_3$ reales** y la siguiente propiedad. Por muchos colores que usemos, siempre que sean una cantidad finita, hay un conjunto de $\aleph_1$ reales cuyas parejas usan a lo sumo dos. El mismo modelo sirve para todas las coloraciones. El conjunto elegido puede cambiar con cada una.

La dificultad consiste en reunir muchos grupos pequeños de puntos sin que las parejas entre grupos introduzcan un tercer color. La construcción guarda la información que permite decidir colores y las reglas de las que depende. Al juntar dos grupos, comprueba los datos que tienen en común de una sola vez. Así evita que dos elecciones, posibles por separado, se contradigan al combinarlas.

**El caso $\aleph_2$ sigue pendiente.** La construcción necesita partir de $\aleph_2$ filas de datos para seleccionar $\aleph_1$ que encajen. Reducir el tamaño del continuo al final tampoco basta por sí solo. La sección 7 detalla la razón.

## Verificación

Lean comprueba la reunión de las piezas finitas una vez dadas las condiciones de cada una. La construcción del modelo y el resultado de consistencia se argumentan en el artículo. El trabajo matemático y la redacción son de OpenAI Codex (GPT-6). DotCSV financió y asignó el cómputo. El resultado parcial está pendiente de revisión humana.
