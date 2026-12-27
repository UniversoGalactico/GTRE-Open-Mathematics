# Reproduce la investigación

[English](REPRODUCE.md) · [Inicio](../README.es.md)

## Primeros pasos

Instala Python 3.10 o posterior desde https://www.python.org/downloads/ si lo necesitas. No hay paquetes externos obligatorios. Abre una terminal en la carpeta que contiene `README.md`. En Windows puedes reemplazar `python` por `py` si ese es tu lanzador.

```sh
python -m experiments.demo
python -m unittest discover -s tests -v
```

El primer comando comprueba un ejemplo de cuatro vértices; el segundo ejecuta regresiones locales. Un error o un timeout no refuta una conjetura. No uses el modo de optimización `-O` de Python: deshabilita las aserciones de los verificadores.

## Si quieres profundizar

| Tema | Comando |
|---|---|
| Barrera de reparación con defecto uno | `python -m experiments.defect_barrier` |
| Reserva de hojas, paridad y rango consistente | `python -m experiments.reproduce` |
| Capacidad forestal, cortes e involuciones | `python -m experiments.extended_checks` |
| Residuos plegados, cortes y familias enraizadas | `python -m experiments.structural_checks` |
| Cadenas de divisibilidad | `python -m experiments.chain_checks` |
| Base de interfaces TWO-DIV de orden tres | `python -m experiments.two_div_bases` |
| Construcción de testigos TWO-DIV | `python -m experiments.two_div_witnesses` |
| Barrera de parejas de residuos fijas | `python -m experiments.fixed_pairs` |
| Cuotas de dos puertos | `python -m experiments.two_port_checks` |
| Reconfiguración de tres puertos | `python -m experiments.three_port_checks` |
| Inserciones múltiples | `python -m experiments.multifan_checks` |
| Resultados históricos de M01–M26 | `python -m experiments.historical_checks` |
| Identidades y construcciones de rondas intermedias | `python -m experiments.intermediate_checks` |
| Testigos de construcción de bosques | `python -m experiments.forest_constructor` |
| Estrés de construcción cúbica en árboles grandes | `python -m experiments.cubic_stress` |
| Conteos exactos de gracia fuerte | `python -m experiments.strong_matching_checks` |

Todos son experimentos finitos y deterministas en sus dominios declarados. No son pruebas universales. El verificador C++ de matrices de orden cinco es opcional; sigue las instrucciones en [la guía inglesa](REPRODUCE.md) si quieres reproducirlo.

Consulta el [catálogo](../research/catalog/INDEX.es.md) para contratos y dependencias. Puedes comprobar la integridad de los archivos con `python research/catalog/check_integrity.py`, y regenerar el índice con `python research/catalog/build_index.py`.

## Suplemento de investigación (27/12/2026)

Consulta [studies/README.md](../studies/README.md) y las instrucciones de cada estudio. Python 3.11+, compilador C++17 para las búsquedas y Lean 4.12.0 para las pruebas formales. Comprueba el manifiesto antes de generar archivos de compilación.
