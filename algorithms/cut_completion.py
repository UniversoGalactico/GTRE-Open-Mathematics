"""Order-preserving rank insertion with exact leaf completion."""
from verifiers.graceful import graceful,differences

def repeated_cut(n,edges,labels,cut,k):
    if not graceful(n,edges,labels) or not 0<=cut<=n or type(k) is not int or k<1:raise ValueError('invalid graceful seed or cut')
    x=[v+(k if v>=cut else 0) for v in labels]
    used=set(differences(edges,x))
    if len(used)!=n-1:return None
    missing=sorted(set(range(1,n+k))-used);loc={v:u for u,v in enumerate(x)};out=list(edges)
    for j,d in enumerate(missing,1):
        if n-cut>=cut:h=cut+k-j;p=h+d
        else:h=cut+j-1;p=h-d
        out.append((loc[p],len(x)));x.append(h)
    if not graceful(n+k,out,x):raise AssertionError('construction certificate failed')
    return out,x
