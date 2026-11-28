# Tutorial inicial (español)

Un árbol es un grafo conexo sin ciclos. Si tiene n vértices, tiene n−1 aristas. Un etiquetado gracioso usa cada entero de 0 a n−1 una vez y produce diferencias de arista distintas de 1 a n−1. En el camino de cuatro vértices, las etiquetas 0,3,1,2 dan diferencias 3,2,1.

Instala Python 3.10+ y abre una terminal en la raíz del proyecto. No se necesita GPU ni suscripción. Ejecuta `python -m unittest discover -s tests -v`. En Python:

```python
from algorithms.trees import random_tree, all_labeled_trees
from verifiers.graceful import graceful, consistent
from experiments.exact_search import find
from algorithms.cubic import construct
aristas = [(0,1),(1,2),(2,3)]
assert graceful(4, aristas, [0,3,1,2])
assert not graceful(4, aristas, [0,1,2,3])
arbol = random_tree(7, seed=42)
print(find(7, arbol, timeout=2))
x = construct(7, arbol, root=0)
assert consistent(7, arbol, x, 0)
print(x)
```

Para generar todos los árboles etiquetados pequeños, recorre `all_labeled_trees(5)`. Los árboles isomorfos pueden aparecer varias veces: no es un censo de clases no isomorfas. La búsqueda exacta `find` devuelve WITNESS (testigo), EXHAUSTED (dominio completo agotado) o UNKNOWN (límite temporal). El tiempo límite jamás es una prueba de imposibilidad. El algoritmo cúbico puede producir huecos grandes; no resuelve GTC.

## Prueba tu propio árbol sin programar

El archivo [path4.json](path4.json) contiene un árbol de ejemplo con su etiquetado. Desde la raíz:

```sh
python -m verifiers.cli check docs/learn/path4.json
python -m verifiers.cli search docs/learn/path4.json --timeout 2
```

Copia el ejemplo, modifica `order` (número de vértices), `edges` (pares de vértices numerados desde cero) y `labels` (etiquetas en orden de vértice). El campo `root` es opcional: en `search` exige cero en esa raíz. Para `check --consistent` la raíz es obligatoria. `construct` genera etiquetas consistentes, no necesariamente graciosas. Los códigos de salida distinguen éxito (0), etiqueta inválida o dominio agotado (1), error de entrada (2) y búsqueda inconclusa (3). La búsqueda está limitada a órdenes ≤10 y 30 segundos como máximo. No se ejecuta código del JSON. Si `search` o `construct` tiene éxito, añade `--case-only` para obtener un JSON reutilizable como testigo (guárdalo fuera del repositorio si quieres conservar el manifiesto original).

Para investigar una conjetura: enuncia cuantificadores y dominio, implementa la propiedad, explora árboles pequeños, guarda contraejemplos y prueba los pasos universales sin extrapolar datos. Consulta el [índice](../../research/catalog/INDEX.es.md) para continuar una obligación. Si cambias una hipótesis, registra un resultado distinto y explica la relación. Las contribuciones negativas son valiosas.
