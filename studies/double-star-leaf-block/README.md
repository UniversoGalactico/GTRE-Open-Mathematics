# ¿Cuántos etiquetados graceful tiene cada estrella doble?

**Nota abierta para contrastación · ResearchForge Math / GTRE · 26-XII-2026.** Un solo objeto de estudio: la arista central de una estrella doble. De su distribución se obtiene tanto un criterio de contigüidad de hojas como una fórmula de conteo comprobable contra datos ajenos. No se resuelve la conjetura graceful para árboles en general.

## 1. Teorema: distribución exacta por peso central

Sean $p,q\ge 1$. El árbol $D(p,q)$ tiene dos centros unidos, con $p$ y $q$ hojas, y $m=p+q+1$ aristas. Identificamos los vértices con sus etiquetas $0,\ldots,m$. Un etiquetado es *graceful* si sus pesos (diferencias absolutas de etiquetas en las aristas) son $1,\ldots,m$ sin repetición. **Un objeto contado es un conjunto de aristas sobre esas etiquetas.** Renombrar posiciones abstractas de las hojas no cuenta de nuevo; invertir globalmente las etiquetas mediante $x\mapsto m-x$ no se identifica automáticamente. No se cuentan solamente etiquetados alpha.

Para $1\le t\le m$, sea
$$K(t,r)=\begin{cases}
0,&t\text{ y }r\text{ impares},\\
\binom{\lfloor(t-1)/2\rfloor}{\lfloor r/2\rfloor},&\text{en otro caso},
\end{cases}$$
con binomiales nulos si el índice inferior excede al superior. Entonces el número cuya **arista central tiene peso exactamente $t$** es
$$G_{p,q}(t)=\frac{(1+\mathbf1_{t<m})[K(t,p)+K(t,q)]}{1+\mathbf1_{p=q}}.$$
Para contar asignaciones numéricas a vértices individuales ya distinguidos, multiplicar $G_{p,q}(t)$ por $p!q!(1+\mathbf1_{p=q})$.

**Prueba de exhaustividad, no sólo construcción.** El peso $m$ sólo puede unir 0 y $m$. Como un bistar no tiene dos hojas adyacentes, uno de esos dos vértices es centro. Si es necesario, reflejar globalmente para que un centro sea 0. El otro vale $t$. Llamemos $S$ a las hojas de ese segundo centro. Los pesos de las hojas del centro 0 son sus propias etiquetas, y la arista central ya aporta $t$. Al cancelar estos valores en las dos permutaciones, la gracia equivale exactamente a que $x\mapsto |t-x|$ permute $S$. Si $M=\max S\ge t$, ningún $x\in S$ tiene $|t-x|=M$: para $x<t$ se usa $x>0$, y para $x>t$ se usa $t>0$ y $x\le M$. Por tanto $S\subseteq\{1,\ldots,t-1\}$ y debe ser estable bajo $x\mapsto t-x$. El recíproco es inmediato; todas las hojas del primer centro quedan forzadas como complemento.

Hay $\lfloor(t-1)/2\rfloor$ pares y, sólo si $t$ es par, el punto fijo $t/2$. Para reunir $r$ elementos se toman $\lfloor r/2\rfloor$ pares y se usa el fijo exactamente cuando $r$ es impar. De ahí $K$. Hay dos elecciones del lado ocupado por el centro extremo; si $t<m$ hay también dos extremos complementarios distintos, mientras que si $t=m$ ambos centros ya son extremos y **no** se duplica otra vez. Si $p=q$, olvidar la distinción entre centros divide exactamente por dos: ordenar sus etiquetas recupera un representante único. Los centros son reconocibles como los únicos vértices que tienen al menos dos vecinos.

**Total sin suma larga.** Con $N=p+q$, $h=\lfloor N/2\rfloor$, $k=\lfloor r/2\rfloor$, se cumple
$$H(N,r)=\sum_{t=1}^{N}K(t,r)=
\begin{cases}\binom{h}{k+1},& r\text{ impar},\\
2\binom{h}{k+1}+(N\bmod 2)\binom hk,& r\text{ par}.
\end{cases}$$
La identidad telescopa por Pascal, separando pesos pares e impares. El número total es
$$\frac{2[H(N,p)+H(N,q)]+K(m,p)+K(m,q)}{1+\mathbf1_{p=q}}.$$
Así, un peso $t$ es posible exactamente cuando para **alguno** de $r=p,q$ se cumple $r<t$ y al menos uno entre $t,r$ es par. El kernel verifica la biyección y la función de cardinalidad, no sólo identidades entre funciones aritméticas.

## 2. La observación falsable: un dato discrepa de dos cómputos y del propio archivo original

La [entrada A394759](https://oeis.org/A394759), su [archivo de términos](https://oeis.org/A394759/b394759.txt) y el [fuente público de OEIS](https://raw.githubusercontent.com/oeis/oeisdata/b17febafcd6e503a3d34dd51f3c75c0c767830c9/seq/A394/A394759.seq) describen la forma equilibrada $|p-q|\le1$ en $n$ vértices. Al consultar el 26-XII-2026, el dato para $n=12$ era **18**. El teorema da **20** para $D(5,5)$: pesos 6, 8 y 10 con multiplicidades 2, 6 y 12; ningún otro peso aparece. Con centro 0 se eligen dos pares alrededor de uno de esos tres pesos, más su punto medio. Hay 1, 3 y 6 elecciones respectivamente; sus complementos dan otros diez. Ejemplo: centros 0,6; hojas de 6: 1,2,3,4,5; hojas de 0: 7,8,9,10,11. La arista central no necesita ser la máxima. La convención de complementos se puede verificar con los dos caminos de cuatro vértices que la propia entrada da como ejemplo: no los identifica, y tampoco nuestro conteo. La diferencia no puede explicarse por dividir 20 entre dos.

**Control ajeno:** el propio creador de la entrada enlaza a sus [códigos de Prüfer, archivo de orden 12 en commit fijo](https://github.com/IgorBlokhin/Graph-Theory/blob/3d4fb426ddb8404af49998cb9e49eb033462e331/data/12/graceful_prufer_n_12). Al leer las 1.112.032 líneas (25.306.276 bytes) se obtienen exactamente **20 códigos distintos** con dos símbolos que aparecen cinco veces cada uno. Esta condición equivale a grados $6,6,1,\ldots,1$ porque la multiplicidad de cada símbolo es su grado menos uno. Comparamos los códigos uno por uno con los generados desde cero, probando las $\binom{12}{2}\binom{10}{5}=16.632$ posibles elecciones de centros y lados: los conjuntos coinciden exactamente. Además hay un recuento directo por reducción del kernel a nivel finito que no invoca la biyección. **La discordancia es con el término publicado, no con el archivo de Prüfer de su autor.** No se ha contactado a nadie ni propuesto una edición pública.

De los 13 términos visibles $n=2,\ldots,14$, doce coinciden (los casos degenerados $n=2,3$, fuera del teorema, se calculan por separado). Las predicciones correspondientes a $n=15,\ldots,20$ son 170, 70, 294, 294, 616, 252. No se atribuye prioridad a la mera obtención de valores numéricos.

Con $C_k=\binom{2k}{k}$ y $D_k=\binom{2k}{k+1}$, para todo $k\ge1$ la especialización equilibrada se resume así (también en Lean):

| Orden | Número de conjuntos de aristas |
|---|---:|
| $4k$ | $C_k$ |
| $4k+1$ | $C_k+4D_k$ |
| $4k+2$ | $C_k+4D_k$ |
| $4k+3$ | $4C_k+6D_k$ |

En particular, **20 = $\binom63$**, y la igualdad entre dos términos consecutivos cada cuatro órdenes no es una coincidencia numérica.

## 3. La misma arista resuelve una conjetura concreta

Para *cada* etiquetado válido de $D(p,q)$, las etiquetas de todas las hojas forman un solo intervalo **si y sólo si** el peso central es $m$. En efecto, el complemento de un intervalo de $m-1$ etiquetas sólo puede ser $\{0,1\},\{0,m\}$ o $\{m-1,m\}$. El peso central 1 es imposible porque cada lado tiene al menos una hoja y $\{1,\ldots,t-1\}$ está vacío para $t=1$. Queda $\{0,m\}$, y el recíproco es evidente. Por la fórmula, $G_{p,q}(m)>0$ si y sólo si **$p$ o $q$ es par**. También se verifica de manera independiente en Lean por paridad y construcción directa.

Esto refuta la afirmación **conjeturada**, no el teorema sobre el número cromático, de [J. Jeba Jesintha y J. Sathya priya, 2026, §3.3, p. c124](https://ijcrt.org/papers/IJCRT2609223.pdf). La conjetura fija las clases $\{A\},\{B\},L$ (dos centros y conjunto de hojas).

Su **definición 4**, en cambio, permite *cualquier* coloración dominadora mínima: coloreo propio, cada vértice es singleton o vecino de todos los vértices de alguna otra clase no vacía, y las etiquetas de cada clase forman un intervalo. Para esa definición la respuesta exacta es
$$\min(p,q)=1\quad\text{o}\quad p\text{ es par}\quad\text{o}\quad q\text{ es par}.$$
La partición canónica da tres clases dominadoras. Dos no bastan: las dos clases de la bipartición propia están forzadas y cada una tiene al menos dos vértices; una hoja no puede dominar ninguna de las dos. Si ambos lados tienen al menos dos hojas y un centro no es singleton, sus hojas tendrían que ser todas singleton. Ocupan al menos dos clases y queda como máximo una para dos centros adyacentes. Luego ambos centros son singleton y la partición canónica es forzosa. En particular, para $p,q\ge2$ se han caracterizado **los etiquetados individuales** que satisfacen la definición 4, no sólo su existencia: son precisamente los $G_{p,q}(m)$ del último peso. Si $p=1$, con $x$ hoja única del centro $A$, tomar $B=0,\ x=1,\ A=2$, y etiquetas $3,\ldots,m$ para las hojas de $B$. Las clases $\{B\},\{x\}$ y el resto satisfacen la definición. Este último ejemplo ya es el *coconut tree* de §3.4 del mismo artículo. El camino de cuatro vértices refuta sólo la partición fijada; **$D(3,3)$**, de ocho vértices, es el menor contraejemplo incluso admitiendo todas las particiones mínimas.

## 4. Prioridad: qué ya estaba y qué no encontramos

- **La construcción positiva no es nueva.** El lema de transferencia de [P. Hrnčiar y A. Haviar, 2001](https://doi.org/10.1016/S0012-365X(00)00233-8), reproducido como [lema 3 por Luiz, Campos y Richter, 2017](https://www.ic.unicamp.br/~reltech/2017/17-13.pdf), ya conserva la gracia al trasladar hojas cuyas etiquetas suman las de los dos centros (incluye el punto medio). Aplicándolo a la estrella se obtiene cada construcción normalizada. En la exposición de [Philip Rideout, *Graceful Graph Moves*, 2026](https://prideout.net/blog/graceful-moves/), la sección de estrellas dobles incluso realiza esa construcción explícitamente con el segundo centro en $q+1$ o $q+2$ según paridad. Ninguna de esas dos enunciaciones dice que **todos** los etiquetados se obtengan así ni cuenta su distribución.
- **Hay resultados estructurales y recuentos numéricos previos.** [D. Anick, 2016](https://doi.org/10.1016/j.dam.2015.05.031), [texto del autor](https://www.researchgate.net/publication/278784597_Counting_Graceful_Labelings_of_Trees_A_Theoretical_and_Empirical_Study): la paridad de vértices de grado impar (lema 2) ya implica la obstrucción cuando ambas multiplicidades son impares. Su lema 1 usa parejas reflejadas en un árbol de **diámetro cuatro**, con un vértice intermedio. Su **proposición 1** sí contiene un caso de nuestra familia: si un vértice de grado $d>m/2$ tiene etiqueta $d$, se fuerza la estrella doble con el lado del centro $d$ saturado por $1,\ldots,d-1$. Su §5 incluye nuestros árboles bajo la notación $A_k=C(m-k-1,k)$ en un censo de árboles de hasta 16 aristas. No somos los primeros en contar ejemplos; la base completa de ese artículo no fue recuperada para cotejar sus cifras individuales.
- **El término “double star” es ambiguo.** Compárese [Haviar e Ivaška, 2021, §4.2](https://actamath.savbb.sk/pdf/aumb2901.pdf): su objeto tiene un centro único y brazos de longitud dos, no la arista central aquí estudiada. El problema de [Van Bussel, 2004](https://doi.org/10.1016/S0012-365X(03)00152-3) prescribe dónde cae una etiqueta de vértice y no este espectro de aristas. La coloración dominadora de [Kavitha y David, 2012](https://doi.org/10.5120/7328-0185) tampoco es una clasificación numérica de bloques graceful.
- **Búsqueda dirigida, no certificado de prioridad:** 26-XII-2026, buscadores, fuentes originales, Crossref y OEIS; combinaciones de *bistar/double star/diameter three/caterpillar C(p,q)/balanced bistar*, *graceful/β-valuation/labelling*, *central edge/weight/attractive/maximal*, *count/enumeration/Sheppard/Prüfer*, *dominator/block/consecutive*. En Crossref se revisaron los primeros ocho registros de cinco consultas, no necesariamente distintos. La secuencia equilibrada citada no incluía fórmula al consultarla. No hallamos en lo inspeccionado el **recíproco exhaustivo más el espectro general**; sería fácil que una fórmula publicada bajo otra terminología o en una tesis no indexada se nos escapara.
- **Veredicto:** corrección formal y discrepancia falsable con un dato externo, sí. No trivialidad: la parte sustantiva es demostrar que la parametrización no pierde ningún etiquetado, no la identidad de Pascal ni el tamaño del barrido. Utilidad circunscrita a estos árboles. Novedad mundial y revisión humana independiente, **no acreditadas**. El mejor siguiente paso es revisión por un especialista en etiquetados y búsqueda retrospectiva en bibliografía de gracia y transferencias, antes de cualquier afirmación de prioridad o aviso público a OEIS.

## 5. Reproducir desde los fuentes

Sólo tres archivos de trabajo y un pin: este documento, `DoubleStar.lean`, `verify.py`, `lean-toolchain`. Sin Mathlib, paquetes Python ni artefactos del buscador. Desde este directorio:

```sh
# Si Elan no tiene la instalación fijada:
elan toolchain install leanprover/lean4:v4.12.0
lean --version
lean -j1 -M1300 -t0 DoubleStar.lean
python3 verify.py                     # rápido, sin red
python3 verify.py --max-n 17           # control exhaustivo ampliado, sin red
python3 verify.py --upstream           # opcional: descarga fuente primaria fijada (~25 MB)
# o: python3 verify.py --upstream-file /ruta/graceful_prufer_n_12
```

| Resultado | Declaración Lean |
|---|---|
| Bijección para centros $0,t$ | `normalized_sides_iff`, `normalized_census` |
| Espectro, con y sin centros distinguidos | `bistar_spectrum_census`, `unmarked_spectrum_census` |
| Total cerrado; igualdad **literal** de relaciones de adyacencia | `labelled_edge_set_census` |
| Pesos posibles; bloque canónico si y sólo si arista central máxima | `central_weight_attainable`, `contiguous_iff_maximum_bridge` |
| Existencia canónica y bajo toda la definición 4 | `double_star_block_iff`, `double_star_DGL_iff`, `large_DGL_iff_maximum` |
| Cuatro subsecuencias equilibradas y censo directo de orden 12 | `balanced_four_classes`, `balanced_bistar_twelve` |

Lean 4.12.0, commit `dc2533473114eb8656439ff2b9335209784aa640`; el archivo imprime los axiomas. Las pruebas generales sólo usan `propext`, `Classical.choice` y `Quot.sound`; el recuento finito directo sólo `propext` y `Quot.sound`. No hay axiomas añadidos, `sorry`, `admit`, `native_decide` ni dependencia del verificador Python. La prueba de cardinalidad conecta una lista sin duplicados con **toda** relación de adyacencia válida, no con una lista supuesta de casos ya clasificados.

**Recuento independiente en Python:** 1.221.264 permutaciones de vértices en 12 formas, generando las particiones dominadoras desde la adyacencia sin suponer que la canónica es mínima. En $D(3,3)$: 432 asignaciones individuales graceful entre 40.320 y ninguna DGL. Otro enumerador probó **7.928.224** conjuntos de aristas candidatos, en **56** formas distintas, hasta **17** vértices: los **644** valores de peso, incluidos los ceros, y los totales coincidieron. No se usa reflexión ni paridad para podar este control. En el archivo público de orden 12, las **cinco** formas $D(p,10-p)$, $1\le p\le5$, tienen respectivamente 12, 54, 30, 80 y 20 etiquetados; coincidieron también sus 55 casillas por peso. SHA-256 del archivo fuente: `ca5725f43a3ac729c13b6042043d42453937d1a038cc7e4071ee929e370105b2`. Los métodos concordantes y el contraste con datos externos **no equivalen** a una nueva reproducción por un investigador independiente.

**Segundo kernel (opcional).** La implementación [Lean4Lean de Mario Carneiro, fuente fijada](https://github.com/digama0/lean4lean/tree/6077c9db16d2c7b9aacb7f3e4151581bd885c4e6), compilada con el mismo Lean 4.12.0, aceptó **338 declaraciones del módulo** al reproducir el `.olean` sobre las importaciones estándar en 14,15 s. Se usó [Batteries fijado en su manifiesto](https://github.com/leanprover-community/batteries/tree/46fed98b5cac2b1ea64e363b420c382ed1af0d85). La única adaptación de configuración para la compilación fue apuntar el `require batteries` de Lake a esa copia local. Los archivos de implementación del verificador no se modificaron. En un segundo pase se usó `--fresh`: el verificador comenzó con su entorno vacío y aceptó **22.965 declaraciones** del módulo y sus dependencias estándar, en 65,79 s, salida 0. Son las declaraciones seguras y no parciales que reproduce esa implementación; no es una verificación formal del compilador, sistema operativo o herramienta de comprobación. Pasos opcionales desde la carpeta del estudio, con esos dos checkouts disponibles:

```sh
export LEAN_SYSROOT="$(lean --print-prefix)"
export PATH="$LEAN_SYSROOT/bin:$PATH"
# Preparar el ejecutable: en el checkout fijado de lean4lean, con Batteries
# fijado al lado, usar «require batteries from "../batteries"» en lakefile.lean;
# ejecutar «lake update && lake build lean4lean». Volver al estudio:
lean -j1 -M1300 -t0 -o DoubleStar.olean DoubleStar.lean
LEAN_PATH="$PWD" /ruta/lean4lean/.lake/build/bin/lean4lean --verbose DoubleStar
LEAN_PATH="$PWD" /ruta/lean4lean/.lake/build/bin/lean4lean --fresh --verbose DoubleStar
```

La entrada exacta de la prueba es el blob Git `1f9863a45a2bbb8e85c602151830989a8157c80e`: se recuperó del repositorio y se cotejó con `git hash-object` antes de ejecutar ambos kernels.
