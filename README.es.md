# GTRE Open Mathematics

**v0.1.0 · Versión preliminar de investigación abierta**

Colección de investigación matemática asistida por IA sobre etiquetados graciosos de árboles. Puedes aprender, ejecutar verificaciones exactas o continuar una investigación sin GPU, suscripción de IA ni servicios privados.

[English](README.md) · [Estados científicos](SCIENTIFIC_STATUS.md) · [Uso de IA](AI_DISCLOSURE.md)

## El problema

¿Se puede numerar cualquier árbol de n vértices con los números de 0 a n−1, sin repetir, de modo que las diferencias de sus aristas sean exactamente 1 a n−1? Es la conjetura de los árboles graciosos (GTC), que permanece abierta.

Ejemplo: el camino `0 — 3 — 1 — 2` tiene diferencias `3, 2, 1`.

## Elige cómo empezar

| Quiero… | Primer paso |
|---|---|
| Aprender desde cero | [Introducción y ejercicios](docs/learn/START.es.md) |
| Ejecutar un ejemplo local | [Guía de reproducción](docs/REPRODUCE.es.md) |
| Investigar o contribuir | [Mapa de investigación](research/README.es.md) |

## Pruébalo en tu computadora

Descomprime el archivo y abre una terminal en su raíz. Con Python 3.10 o posterior:

```sh
python -m experiments.demo
```

El ejemplo verifica un camino, busca una etiqueta pequeña y cuenta sus soluciones. Las pruebas rápidas se ejecutan con `python -m unittest discover -s tests -v`. Las verificaciones extensas son opcionales.

## Suplemento de investigación (27/12/2026)

[Tres estudios reproducibles](studies/README.md): conteo exacto de etiquetados de estrellas dobles, barrera formal a la inserción sucesiva de hojas, y contraejemplo a una variante reforzada de 2011 junto con un buscador y verificador de certificados. La GTC general sigue abierta. El catálogo histórico de 60 registros no cambia.

## Alcance de la versión

El catálogo reúne 60 registros: argumentos pendientes de revisión, resultados negativos, evidencia finita y dos problemas abiertos. **No contiene una demostración de GTC ni se presenta como investigación revisada por pares.** Cada resultado aclara su contrato y sus límites.

[Catálogo completo](research/catalog/INDEX.es.md) · [Contribuir o reportar un error](CONTRIBUTING.md) · [Cómo citar](CITATION.cff)

La colección es selectiva: no incluye archivos históricos brutos, conversaciones, bancos masivos de IA ni datos privados. Consulta el [alcance de las licencias](LICENSES/README.md) para reutilizar el contenido.
