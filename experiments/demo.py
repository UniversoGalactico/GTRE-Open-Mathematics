"""A deterministic no-install example. Run: python -m experiments.demo."""
from algorithms.historical import graceful_count
from experiments.exact_search import find
from verifiers.graceful import graceful,differences

def demo():
    edges=[(0,1),(1,2),(2,3)]
    labels=[0,3,1,2]
    if not graceful(4,edges,labels):raise AssertionError('invalid known witness')
    status,witness,tested=find(4,edges,timeout=10.0)
    if status!='WITNESS' or not graceful(4,edges,witness):raise AssertionError('small search failed')
    count=graceful_count(4,edges)
    print('Tree / árbol:',edges)
    print('Graceful labels / etiquetas graciosas:',labels)
    print('Differences / diferencias:',differences(edges,labels))
    print('Exact search / búsqueda exacta:',status,list(witness),'tested:',tested)
    print('Number of graceful bijections / cantidad de biyecciones graciosas:',count)
    print('This checks one tree only / Esto comprueba un solo árbol.')
    return count
if __name__=='__main__':demo()
