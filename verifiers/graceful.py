"""Exact, standard-library graph and labeling checks. No network access."""
from collections import Counter

def is_tree(n, edges):
    if type(n) is not int or n < 1 or len(edges) != n - 1:
        return False
    parent = list(range(n))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for e in edges:
        if len(e) != 2:
            return False
        u, v = e
        if type(u) is not int or type(v) is not int or not (0 <= u < n and 0 <= v < n):
            return False
        a, b = find(u), find(v)
        if a == b:
            return False
        parent[a] = b
    return True

def differences(edges, labels):
    return [abs(labels[u] - labels[v]) for u, v in edges]

def graceful(n, edges, labels):
    return (is_tree(n, edges) and len(labels) == n
            and all(type(x) is int for x in labels)
            and set(labels) == set(range(n))
            and set(differences(edges, labels)) == set(range(1, n)))

def consistent(n, edges, labels, root):
    return (is_tree(n, edges) and type(root) is int and 0 <= root < n
            and len(labels) == n and all(type(x) is int and x >= 0 for x in labels)
            and len(set(labels)) == n and labels[root] == 0
            and Counter(differences(edges, labels)) == Counter(x for x in labels if x > 0))

def quotas(edges, labels, limit):
    w = differences(edges, labels)
    return [sum(x % d == 0 for x in w) for d in range(1, limit + 1)]

def adjacency(n, edges):
    if not is_tree(n, edges):
        raise ValueError('expected a simple tree on vertices 0..n-1')
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v); adj[v].append(u)
    return adj
