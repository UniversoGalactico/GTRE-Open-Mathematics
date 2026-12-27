# ¿Qué poda convierte un árbol graceful en un falso contraejemplo?

**La conjetura clásica de los árboles graceful no quedó demostrada ni refutada.** Sí encontramos un contraejemplo formal a una restricción propuesta en 2011, una construcción positiva para infinitos casos y un buscador que impide presentar el agotamiento de presupuesto como resultado matemático. Esta edición abierta incluye el código, los certificados y las instrucciones de reproducción; no afirmamos prioridad histórica ni revisión por pares.

## Resultado: un trípode de 48 vértices

[La conjetura 3 de Kraayenbrink, de Nijs y Vavic, §4.3](https://www.researchgate.net/publication/267686408_Symmetries_in_Graceful_Trees) propone que, en cualquier árbol distinto de un camino, se puede poner el cero en un vértice de grado máximo lo más cerca posible del centro **y** ordenar las diferencias de las aristas de forma estrictamente decreciente al alejarse de ese cero.

Sea S un árbol formado por tres caminos de **1, 2 y 44 aristas** unidos por un extremo. Tiene un único vértice de grado 3; no hay ambigüedad en el desempate por cercanía al centro del árbol. Este vértice de ramificación no es el centro métrico.

| Condición en este mismo árbol | Resultado |
|---|---|
| Etiquetado clásico, sin extras | **Sí** |
| Cero en la ramificación, sin imponerse el orden decreciente | **Sí**, con certificado |
| Orden decreciente desde algún cero, sin fijar su posición | **Sí**, con certificado |
| Cero en la ramificación **y** orden decreciente | **No**, teorema comprobado en Lean |

La conjetura 2 del mismo trabajo (cero en un vértice de grado máximo, **sin** exigir ese orden) y la condición no enraizada de Horton **no** quedan refutadas. [Un trabajo independiente de 2026](https://arxiv.org/abs/2605.14295) ya prueba la existencia de un etiquetado con cero en la ramificación para arañas con un brazo largo y el resto de longitud a lo sumo dos. El resultado negativo no contradice ese teorema. Tampoco reclamamos como nueva la gracefulness ordinaria de los caterpillars.

**Por qué el certificado negativo cubre todos los casos.** Las etiquetas de vértices deben permutar 0,…,47 y las diferencias de las aristas deben permutar 1,…,47. Desde el cero, denotemos por a la diferencia del brazo corto, y por b>c las del brazo mediano. Hay 47·46·45/2 = **48.645** ternas. Cada una determina las dos primeras etiquetas a y b y deja como opciones b+c y b−c para la punta mediana. Las diferencias del brazo largo son entonces *todas* las restantes en orden decreciente. A cada paso solo caben los dos signos, sin salir de [0,47] ni repetir un vértice. Ninguna rama termina: **946.816 prefijos** en el enumerador independiente. No hay hipótesis sobre α, bloques de hojas o simetría de brazos.

El certificado Lean usa otra descomposición: procesa diferencias de 47 hasta 1 y permite alargar cualquiera de los tres brazos. Se prueba en general que todo etiquetado convencional con orden decreciente es aceptado por la recurrencia. Una prueba finita comprueba que la recurrencia da falso aquí; **13.492 estados** incluyendo la raíz y **1.153 sublemas** generados y comprobados por el kernel. La tabla de búsqueda no es un axioma. Dos testigos positivos se comprueban del mismo modo en Lean (uno con el cero en la ramificación, otro con cero en el brazo mediano). El teorema `graph_counterexample` trata funciones de etiquetado sobre los vértices numerados 0–47 y las aristas reales, no solo variables internas de una búsqueda; `degreeCheck` comprueba que la ramificación es el único vértice de grado tres.

## Más que una excepción: dos clases infinitas

Escribamos Sₘ para la araña de brazos 1,2,m−3, con m≥4 **aristas**. Si **m ≡ 0 o 1 (mód. 3)**, Sₘ admite simultáneamente cero en la ramificación y orden estrictamente decreciente. `Family.lean:two_thirds` demuestra esta afirmación para todo m sin cota de tamaño. **No es un “si y solo si”**: también hay ejemplos positivos en la clase restante.

La fórmula se puede programar sin búsqueda. Tome N=m−2, q=⌊m/3⌋ y s=q−1. Si m=3q, asigne a,b,c=m,m−1,q; si m=3q+1, asigne m−1,m,q+1. Los brazos cortos tienen etiquetas [a] y [b,b−c] desde el cero. En el brazo largo use, para i=1,…,N−1, i/2 si i es par; si i=2j+1 use N−j cuando j<s y N−j−1 en otro caso. La secuencia alterna extremos y salta justo el valor reservado b−c=N−s. Sus diferencias recorren N,…,1 salvo c, en orden decreciente.

**Reparación óptima en esta familia.** Para *cualquier* m≥4 se puede mantener el cero en la ramificación si se permiten **dos componentes** en el frente. No es una inferencia de la tabla: `TwoFronts.lean:all_two_components` prueba para todos los tamaños que los vértices incidentes menos las aristas elegidas (el número físico de componentes del bosque) nunca superan dos. `OneFront.lean` prueba la dirección inversa: con un cero fijado y etiquetas ordinarias distintas, un único componente en todo umbral obligaría a que las diferencias decrezcan. Por tanto, el árbol de 48 descarta una cota uniforme de uno. `Sharpness.lean:sharp_universal_cap` certifica en un solo enunciado que dos funciona en toda esta familia y uno no.

En la clase pendiente m≡2, sea r=m−3=3k+2. Use las etiquetas [m] y [m−1,1] en los brazos cortos; en el largo, 2+Qᵣ coordenada a coordenada. Parta de Q₂=[0,1] y construya Qₛ₊₃ concatenando [s+1,0,s+2] con la lista s−Qₛ. Es una permutación de 0,…,r−1 que empieza en r−2. Las diferencias internas vienen en bloques (s+1,s+2,s); al procesar las aristas de mayor a menor solo se invierten las primeras dos de cada bloque. Aparece a lo sumo una componente separada y se reincorpora en el siguiente paso. Este reordenamiento pertenece al mundo clásico de [las permutaciones graceful tipo *twizzler*](https://community.middlebury.edu/~jschmitt/papers/HicksOllisSchmitt2018.pdf); no reclamamos la idea de reordenar por bloques como nueva.

En los **252** miembros Sₘ con 5 a 256 vértices, los tamaños que fallan bajo ambas condiciones fueron exactamente **48, 63, 93, 129, 153, 189, 198, 219 y 228**; hubo 243 positivos y ningún indeterminado. Los nueve rechazos del buscador general se recomprobaron mediante enumeración independiente de ternas y signos en `signed_walk.cpp`; el de 48 tiene además prueba Lean. Los 252 tienen testigo **clásico**: ponga m−1 en la ramificación, 1 en el brazo corto, [0,m] en el mediano y alterne extremos en el intervalo [2,m−2] para el brazo largo. 48 es mínimo **en esta familia**, no necesariamente entre todos los árboles.

**Minimalidad entre todos los trípodes.** Ordenamos las tres longitudes a≤b≤c positivas, lo que enumera exactamente una vez cada árbol con un único vértice de grado 3 y todos los demás de grado ≤2. Para 4–48 vértices hay **2.972**. Todos los **2.788** de menos de 48 admiten cero en la ramificación y orden decreciente; en el orden 48, **183 de 184** también. El único restante es S(1,2,44), cuyo rechazo formal se prueba arriba. Por tanto, es el contraejemplo mínimo y único de su tamaño entre los trípodes; no se afirma que sea mínimo entre todos los árboles. Un enumerador especializado de tres puntas exporta los 2.971 testigos positivos y un verificador separado recalcula cada diferencia y cada anchura de prefijo. Huella del fichero reproducible: `65cebec903a7b963f6f5a440a5f257c1f2079a8b149f0210ace6d05bcc3ae8aa`. Para generarlo: `python studies/graceful-tree-edge-audit/three_arm_census.py --save tripodes.txt`.

**Corolario de la cota dos.** Se pueden añadir arbitrariamente muchas hojas a la ramificación de Sₘ: a las t nuevas hojas se les dan las etiquetas m+1,…,m+t. Durante los primeros t pasos el frente es una estrella; la arista antigua de peso m incide en el cero, por lo que esa estrella no añade una componente separada en ningún prefijo posterior. Esto extiende la cota óptima uniforme a una familia con grado de ramificación no acotado. La operación de añadir hojas es conocida (Shan–Zhong, prueba de su Teorema 4); esta observación sobre la anchura no es un enunciado Lean independiente.

## Cómo se usa ResearchForge

Desde la **raíz del repositorio** (Python 3.11+ y C++17 para buscar; para verificar JSON no hace falta compilador):

```sh
python rf_graceful.py build
D=studies/graceful-tree-edge-audit
python rf_graceful.py search "$D/examples/spider48.json" --root 0 --width 2 --strategy single --out mi-certificado.json
python rf_graceful.py verify "$D/examples/spider48.json" mi-certificado.json --root 0 --width 2
python rf_graceful.py lean "$D/examples/spider48.json" mi-certificado.json --out MiArana.lean
lean MiArana.lean
python rf_graceful.py audit-spider
python rf_graceful.py tripod 60 --hub-decreasing
python rf_graceful.py tripod 47 --two-fronts
```

Árbol de entrada: `{"n":4,"edges":[[0,1],[1,2],[1,3]]}`; ids 0,…,n−1, sin lazos ni aristas repetidas; máximo práctico del formato actual 256 vértices. Los certificados se verifican con el **árbol original**, no solo con su identificador. El exportador Lean emite las aristas concretas, una comprobación de que constituyen un árbol (crecimiento por aristas + n−1 aristas) y el teorema sobre las permutaciones de vértices y diferencias. Se construye aquí sobre el repositorio actual sin reescribir archivos históricos ni la distribución comprimida 3.75.

**Límites y semántica.** Ordenamos las aristas por diferencia decreciente. La anchura de un etiquetado es el máximo número de componentes con aristas que aparecen en cualquier prefijo; no cuentan vértices aislados. Anchura 1 exige un frente conectado (la condición de Horton); no es una simetría garantizada. Cuando el cero ocupa la ramificación del trípode, el extremo de longitud máxima incide ahí: la conectividad de todo prefijo equivale a que cada brazo sea estrictamente decreciente. Para el ejemplo de 48 la anchura mínima con cero fijado es exactamente **2**.

El motor comienza fijando una arista de longitud máxima, que necesariamente une 0 y n−1. El complemento f↦n−1−f conserva diferencias; con cero fijado, se exige que la arista pase por él y se respeta esa orientación. La equivalencia de aristas iniciales se comprueba por el par de codificaciones de los dos árboles enraizados al cortar la arista, **ordenado** si hay un cero fijado; hojas idénticas no asignadas se permutan solo bajo el mismo padre. Después de colocar j aristas, el número de componentes del prefijo es el de vértices activados menos j, por ser un bosque. Se permiten aristas que introducen dos vértices, uno o ninguno; todas las diferencias ya determinadas se comprueban incluso si corresponden a aristas futuras. La última etapa de la estrategia automática elimina la restricción de anchura salvo que se haya pedido explícitamente.

`--states` cuenta estados visitados; `--probes` limita además aristas examinadas y propuestas de etiquetas, **incluidas las rechazadas antes de abrir un estado**. `--seconds` limita la duración de todos los subprocesos de búsqueda en conjunto. Se reparte un presupuesto total, no uno nuevo por reinicio. Código 0 = testigo verificado, 2 = entrada/error, 3 = desconocido o fórmula inaplicable, 4 = búsqueda agotada en el **alcance explícito**. Por sí solo un `SEARCH_EXHAUSTED` del motor C++ no es una prueba formal de no existencia. Verificar un JSON solo comprueba una afirmación positiva. No se incluye una vía automática para declarar refutada la GTC clásica.

## Experimento adversarial y comparación

Se fijaron antes de buscar 350 árboles **no isomorfos**, 10 por combinación de cinco generadores y siete tamaños (36, 40, 48, 60, 80, 100 y 120 vértices). Incluyen árboles de Prüfer uniformes sobre árboles etiquetados, de crecimiento recursivo, con grado máximo tres, espinas con ramificaciones profundas y núcleos con subdivisiones irregulares. **No** son una muestra uniforme de árboles no etiquetados, ni un barrido exhaustivo.

| Etapa | Positivos |
|---|---:|
| Referencia: un solo frente conectado, semilla fija | 220/350 |
| Portafolio: semillas y anchuras alternativas, mismo máximo por árbol (200.000 estados, 30.000.000 de propuestas) | 280/350 |
| Unión de ambos + rescate prefijado | 347/350 |
| Seguimiento separado de los tres indeterminados de 120 vértices | **350/350** |

Nueve testigos los encontró solo la referencia; 69 solo el portafolio en la comparación inicial. Ganancia neta: **60 árboles**, no una garantía de rendimiento universal. En el seguimiento separado se necesitaron 7, 18 y 8 reinicios respectivamente. Los ficheros de evidencia conservan las etiquetas, identificadores de los árboles, presupuestos y casos no resueltos de cada etapa. Las dos primeras filas constituyen la comparación justa; las dos últimas usaron recursos adicionales.

No se eleva la cota exhaustiva de [Fang, hasta 35 vértices](https://arxiv.org/abs/1003.3045). Una afirmación general anterior [fue retirada por sus autores en septiembre de 2026](https://arxiv.org/abs/2409.01981) por un error en el lema de composición. No encontramos en las fuentes revisadas una refutación anterior de la conjetura 3 por esta familia; la prioridad requiere revisión bibliográfica y humana.

## Reproducción independiente

```sh
D=studies/graceful-tree-edge-audit
python rf_graceful.py build
python "$D/regression.py"
python "$D/campaign.py" --verify "$D/evidence/campaign.json"
python "$D/tail_experiment.py" --verify "$D/evidence/campaign.json" "$D/evidence/followup.json"
python "$D/spectrum.py"
python "$D/three_arm_census.py"
c++ -O3 -std=c++17 "$D/signed_walk.cpp" -o /tmp/rf-signed-walk
/tmp/rf-signed-walk 47 62 92 128 152 188 197 218 227
LEAN=/ruta/a/lean-4.12.0/bin/lean python "$D/kernel_replay.py"
```

Para regenerar la campaña, use `campaign.py --run archivo-nuevo.json` y luego `tail_experiment.py --run archivo-nuevo.json seguimiento-nuevo.json`. Los conteos de la búsqueda no sustituyen al verificador. La prueba de regresión comprueba **8.014 decisiones** en los 48 árboles no isomorfos de hasta ocho vértices, incluidas diferentes aristas máximas, anchuras y posiciones del cero, contra **987.537 permutaciones** enumeradas sin las podas del motor. Prueba además el CLI frente a salidas falsificadas, archivos viejos, errores de tipo, límites e interrupciones.

La refutación formal usa únicamente la biblioteca estándar de **Lean 4.12.0**. Se generan los sublemas en un directorio temporal y se vuelven a elaborar: no se distribuyen .olean ni se usa `native_decide`, `sorry` ni axiomas nuevos. `Theorem.lean:KDVCounterexample` y `Family.lean:two_thirds` conectan la prueba con las permutaciones ordinarias. Opcionalmente, con el directorio bin de Lean en PATH, defina `LEAN4LEAN=/ruta/a/lean4lean` para validar los términos elaborados con un segundo kernel, revisión `6077c9db16d2c7b9aacb7f3e4151581bd885c4e6`, Batteries `46fed98b5cac2b1ea64e363b420c382ed1af0d85`. Los dos kernels comparten especificación y términos: **no** son revisión por pares.





Nota práctica: para exportaciones individuales grandes, por ejemplo de 120 vértices, se comprobó el archivo con `lean -j1 -s32768 TreeCertificate.lean`. El parámetro aumenta la pila del elaborador; no altera los axiomas ni las comprobaciones.
