"""Exact folded histogram helpers and constructive sharp examples."""
from verifiers.graceful import graceful

def fold(d,p):
    if p<2:raise ValueError('invalid modulus')
    r=d%p;return min(r,p-r)

def projection(v,p):
    r=[0]*(p//2+1)
    for d,x in enumerate(v,1):r[fold(d,p)]+=x
    return r

def basis_vector(q,j):
    if q<4 or not 2<=j<=q//2:raise ValueError('outside short extension')
    v=[0]*(q+j)
    for d,s in ((q+j,1),(q+1-j,1),(j,-1),(j-1,-1)):v[d-1]+=s
    return v

def from_alpha(q,alpha):
    k=len(alpha)+1;m=q+k
    if q<4 or not 2<=k<=q//2:raise ValueError('outside short extension')
    v=[0]*m
    for j,x in enumerate(alpha,2):
        for d,s in ((q+j,1),(q+1-j,1),(j,-1),(j-1,-1)):v[d-1]+=x*s
    return v

def normal_form(q,v):
    k=len(v)-q
    if q<4 or not 2<=k<=q//2:raise ValueError('outside short extension')
    alpha=list(v[q+1:]);return alpha if from_alpha(q,alpha)==list(v) else None

def sharp_tree(q,k):
    if q<4 or not 2<=k<=q//2:raise ValueError('outside short extension')
    m=q+k;leaves={d for j in range(2,k+1) for d in (q+j,q+1-j)}
    edges=[(q if d in leaves else 0,d) for d in range(1,m+1)]
    x=[None]*(m+1);x[0]=0;x[q]=m
    values=list(range(1,k))+list(range(m-k+1,m));rem=sorted(set(range(1,m))-set(values))
    for v,a in zip(sorted(leaves),values):x[v]=a
    for v,a in zip(sorted(set(range(1,m+1))-leaves-{q}),rem):x[v]=a
    assert graceful(m+1,edges,x)
    return edges,x

def third_projection_blind(q,p):
    return q%p==0 or (q+1)%p==0 or (6%p==0 and q%p in {2%p,3%p})
