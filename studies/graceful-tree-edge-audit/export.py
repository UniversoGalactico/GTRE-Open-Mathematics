"""Portable Lean 4.12 certificate for an actual tree and its ordinary graceful labels."""
from collections import deque
from verify import tree,verify
def lean_source(obj,cert):
    n,E=tree(obj);c=verify(obj,cert);adj=[[] for _ in range(n)]
    for a,b in E:adj[a].append(b);adj[b].append(a)
    q=deque([0]);seen={0};order=[]
    while q:
        v=q.popleft();order.append(v)
        for w in adj[v]:
            if w not in seen:q.append(w);seen.add(w)
    def ns(L):return '['+','.join(map(str,L))+']'
    def ps(E):return '['+','.join(f'({u},{v})' for u,v in E)+']'
    src="""import Std
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace ResearchForgeTreeCertificate
def n : Nat := NNN
def edges : List (Nat×Nat) := EEE
def labels : List Nat := LLL
def traversal : List Nat := OOO
def ds := edges.map (fun (u,v) => (labels[u]!-labels[v]!)+(labels[v]!-labels[u]!))
-- A permutation of the vertex set, adding one new vertex by an edge to the existing tree.
def grows (es:List (Nat×Nat)) (visited:List Nat) : List Nat → Bool
 | [] => true
 | x::xs => es.any (fun (u,v)=>(u==x && visited.contains v)||(v==x && visited.contains u)) &&
              grows es (x::visited) xs
def connectedOrder : Bool := match traversal with
 | [] => false
 | x::xs => grows edges [x] xs
-- Connected simple undirected graph with n vertices and n-1 edges; hence a tree.
theorem original_tree :
 0<n ∧ edges.Nodup ∧ edges.length+1=n ∧
 edges.all (fun (u,v)=>u<v && v<n)=true ∧ traversal.Perm (List.range n) ∧ connectedOrder=true := by decide
-- Ordinary gracefulness, with no ordering, alpha, or root restriction.
theorem classical_witness : labels.Perm (List.range n) ∧ ds.Perm (List.range' 1 (n-1)) := by decide
#print axioms original_tree
#print axioms classical_witness
end ResearchForgeTreeCertificate
"""
    return src.replace('NNN',str(n)).replace('EEE',ps(E)).replace('LLL',ns(c['labels'])).replace('OOO',ns(order))

