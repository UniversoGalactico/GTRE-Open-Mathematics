# Qué falla al construir un árbol grácil hoja a hoja

**Resultado:** no todos los árboles gráciles se obtienen insertando hojas en el orden numérico de las etiquetas y manteniendo la gracilidad en cada paso. El trípode de brazos de longitudes **5, 3 y 3** es un contraejemplo, aun cuando se puede elegir cualquier vértice inicial y cualquier orden de construcción. No es un contraejemplo a la conjetura de Rosa–Ringel–Kotzig: para sus vértices en el orden de `History.lean:tripod`, una asignación ordinaria es **0, 2, 10, 3, 6, 5, 9, 4, 8, 11, 1, 7**. Restar extremos da las once diferencias distintas.

### Pregunta y alcance

Una *historia pura* empieza con un vértice etiquetado 0. En cada paso se elige un hueco g, se aumentan en uno todas las etiquetas ≥g y se coloca una nueva hoja con etiqueta g. La topología parcial debe pertenecer al árbol objetivo y las diferencias de las aristas deben ser exactamente 1,...,m en **cada** etapa. Se permiten los dos huecos extremos. Una historia pura representa todas las posibilidades de conservar el orden relativo de números anteriores, no solo una regla voraz o un camino de búsqueda elegido. No exigimos α-etiquetado, coloración de clases, extremos prefijados ni raíz prescrita.

Resultado exhaustivo sobre árboles sin raíz, sin identificar vértices salvo por isomorfismo:

| Orden | Tipos totales | Sin historia pura | Sin historia con ≤1 transposición cualquiera |
|---:|---:|---:|---:|
| ≤11 | todos (235 a orden 11) | 0 | 0 |
| 12 | 551 | **4** | **2** |
| 13 | 1.301 | 11 | 9 |
| 14 | 3.159 | 37 | 21 |
| 15 | 7.741 | 113 | 67 |

La última columna permite intercambiar los números de **cualquier par** de vértices, no solo números consecutivos, en cualquier etapa: el árbol intermedio tras el cambio también debe ser grácil. Los cuatro árboles de orden 12 se enumeran con aristas explícitas en `History.lean`. Quitándoles sucesivamente todas las hojas posibles y probando **todas** sus asignaciones ordinarias se encontraron, respectivamente (fork0, trípode, fork2, fork3), **3.640, 3.264, 3.872 y 5.760** asignaciones con nombres de vértices fijos; ninguna tiene historia pura. Dos árboles admiten una transposición de distancia 2; para el trípode y fork2 no basta una. Una única **reasignación general** sí basta para cada uno de los cuatro: hay certificados de las operaciones completas. En el trípode 2.140 de 3.264 asignaciones no permiten ni el primer borrado; otras sí permiten retroceder hasta siete pasos, sin llegar al vértice inicial.

### Teorema estructural usado por el buscador

Se parte de un árbol ya etiquetado de m aristas y de otro bloque ya etiquetado con r≥1 vértices. Se abre un único hueco consecutivo de ancho r en el primero, se traslada el bloque al hueco y se añade exactamente un puente. Sea S el multiconjunto de longitudes antiguas cuyos extremos quedan **en el mismo lado** del corte (antes de abrir el hueco), j=|S| y h la longitud del puente después de trasladar. La nueva asignación es grácil **si y solo si**

> h=(j+1)r y S={r,2r,...,jr}.

Prueba: las aristas antiguas que cruzan el corte aumentan exactamente r. Si todas se desplazaran r, el bloque aportaría 1,...,r−1 y faltaría solo r. Cancelando el bloque y las aristas que sí cruzan, la condición es {h}∪S={r}∪(S+r), como multiconjuntos. Sus sumas fuerzan h=(j+1)r. Si j>0, r debe estar en S; al cancelarlo, se repite el argumento a partir de 2r. Recíprocamente, esa progresión conserva exactamente el multiconjunto requerido. Las etiquetas de vértices también forman una biyección. `Graft.lean` prueba ambas partes sobre los extremos numéricos reales.

Para r≥2 la única arista antigua de longitud 1 debe cruzar, así que determina el hueco. Si S no es vacío, su mínimo determina el único ancho posible; se comprueba el puente. Si todo cruza, para una raíz de etiqueta u fija y punta libre los anchos son una semirrecta: todos los r≥max(2,g−u) si u<g, o r≥max(2,u−g+1) en otro caso. Por tanto, la respuesta para un etiquetado y raíz fijos es **vacío, un único ancho, o una semirrecta**. Base de un solo vértice: ambos huecos son equivalentes. No se extrapola a todas las formas de combinar árboles o reetiquetar.

Control adicional: en el árbol de 9 vértices con aristas 08,07,06,05,15,14,35,23, la raíz 2 no admite **ningún bloque consecutivo** r≥2 para ninguna asignación grácil. De 9! permutaciones exactamente 360 son gráciles; no hay corte con S vacío. Sin fijar raíz hay 120 pares (asignación,corte) con ancho 2 compatible con S; ninguno admite el puente en la raíz 2. Sin embargo esa raíz puede tener etiqueta extrema, de modo que se le pueden adjuntar caminos de cualquier longitud por inserciones de hojas alternando extremos. La obstrucción solo ataca la construcción en un único bloque.

### Reproducir y reutilizar

Desde esta carpeta. Python 3.10+, biblioteca estándar; C++17 solo para el censo ampliado. Lean oficial 4.12.0, sin Mathlib ni servicios remotos durante el replay.

```sh
python3 graft.py example | python3 graft.py check -
python3 -m unittest -v test_graft
python3 audit_history.py                         # enumeración directa, inversa y cuatro reparaciones
python3 audit_history.py --certificate 1 | python3 graft.py check -
python3 repair.py                               # mínimo coste de una transposición e histograma inverso
python3 repair.py --witness 0 | python3 graft.py check -
python3 target_dp.py 5 3 3
python3 audit_block.py --rooted-through 9
c++ -O2 -std=c++17 audit_growth.cpp -o audit_growth
./audit_growth 15
./audit_growth 15 --one-transposition
lean --version
python3 certify_history.py --lean lean --jobs 3 --shape all
python3 certify.py --lean lean --jobs 2          # obstrucción universal de anchura, orden 9
```

Para otras entradas, un árbol es JSON `{"labels":[...],"edges":[[u,v],...]}`; los extremos son **índices de vértice**, no etiquetas. `graft.py spectrum arbol.json --at 2` calcula todos los anchos permitidos; `find base.json bloque.json --at 2 --tip 1` enumera huecos; `build` con estos argumentos y `--gap G` genera un certificado anidable. `check` reproduce cada etapa sin llamar al buscador, y rechaza topologías alteradas, diferencias repetidas y permutaciones inválidas.

**Qué se comprueba.** El censo C++ genera la población de árboles por multisets de árboles con raíz, separada de las extensiones numéricas (estas últimas se agrupan por reflexión). Python no usa el criterio de cortes ni reduce por reflexión: genera árboles añadiendo hojas y compara las diferencias efectivas. Oráculo inverso independiente: DFS por permutaciones y borrado recursivo de cualquier hoja. Los generadores Python de certificados Lean solo *proponen* tablas: el kernel comprueba vértices iniciales, clausura bajo cada sucesor y capa terminal vacía mediante `by decide`. Los límites de tiempo/memoria aconsejan varias comprobaciones pequeñas; no se usa `native_decide`, `sorry` ni nuevos axiomas. Que un tercero pueda repetirlo no equivale a que haya revisión externa. El censo global / minimalidad se verificó por programas; no está enteramente formalizado en Lean.

### Antecedentes y límites de prioridad (consulta: 26-12-2026)

- [E. Weisstein, informe de su cálculo y sugerencia de E. Pegg Jr., «Leaf extensions»](https://mathworld.wolfram.com/GracefulTreeConjecture.html): un solo paso en la raíz fue comprobado hasta orden 22 con **elección** del etiquetado inicial; dos continuaciones **prescritas** pueden fallar a partir de un árbol con raíz de orden 6. Aquí no se prescribe ni raíz ni secuencia, y se descartan **todas** las secuencias para un mismo árbol libre. No contradice la verificación de un paso.
- [*Graceful Labeling of Graphs*, §3.1, Lemma 3.1 y Cor. 3.1.2](https://pesc.coppe.ufrj.br/uploadfile/publicacao/2668.pdf#page=23): ya discute el crecimiento desde un vértice y da, en particular, el corolario de los caminos en un extremo. No atribuimos novedad a ese corolario; una secuencia de árboles que permita reetiquetar libremente no exige nuestra compatibilidad.
- [*Generating Graceful Trees from Caterpillars by Recursive Attachment*](https://doi.org/10.1016/j.endm.2016.05.012) combina copias a múltiples vértices de un árbol. [Younso, preprint de diciembre de 2026](https://hexagonmath.org/pdf/2612.01815v1) estudia completaciones y extensiones bajo restricciones diferentes. Son comparaciones, no certificados de que nadie haya estudiado esta obstrucción.
- [Fang, *A Computational Approach to the Graceful Tree Conjecture*](https://arxiv.org/abs/1003.3045): gracilidad ordinaria hasta 35 vértices. [Letzter–Pokrovskiy–Williams, *On the gracesize of trees*](https://arxiv.org/abs/2511.11331): una cota asintótica para el número de diferencias diferentes; no necesariamente todas.

Búsqueda con variantes de *leaf/gap insertion, relative order, recursively/hereditarily graceful, caterpillar recursive attachment, adjacent transposition*. No establecemos prioridad mundial ni descubrimiento autónomo de la infraestructura. La aportación es una barrera específica para una estrategia de inducción, con un comprobador reutilizable; no una resolución de la conjetura.
