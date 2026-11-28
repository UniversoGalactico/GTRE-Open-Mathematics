"""Independent implementation of the M28-II block construction (preliminary).
It returns a consistent labeling, NOT necessarily a graceful labeling.
"""
from collections import deque
from verifiers.graceful import adjacency, consistent

def construct(n, edges, root=0):
    adj=adjacency(n,edges)
    if not 0<=root<n:raise ValueError('invalid root')
    if n==1:return [0]
    parents={root:None};order=[root]
    for v in order:
        for u in sorted(adj[v]):
            if u not in parents:parents[u]=v;order.append(u)
    children={v:[] for v in order}
    for u in order[1:]:children[parents[u]].append(u)
    size={};heavy={};light={}
    for v in reversed(order):
        size[v]=1+sum(size[u] for u in children[v])
        heavy[v]=max(children[v],key=lambda u:(size[u],-u),default=None)
        light[v]=[u for u in children[v] if u!=heavy[v]]
    # Partition into rooted heavy paths. Each block owns disjoint input edges.
    heads=[u for u in order[1:] if parents[u]==root or heavy[parents[u]]!=u]
    paths=[];ops={v:[] for v in order};half={};fan_child={}
    for u in heads:
        path=[u]
        while heavy[path[-1]] is not None:path.append(heavy[path[-1]])
        stop=3*((len(path)-1)//3);paths.append((path,stop))
        for i in range(0,stop,3):
            v,a,b,c=path[i:i+4]
            if light[a]:
                d=max(light[a],key=lambda x:(size[x],-x));fan_child[a]=d
                ops[v].append(('fan',[a,d,b,c]))
            else:ops[v].append(('triple',[a,b,c]))
        for i,v in enumerate(path):
            free=[u for u in light[v] if u!=fan_child.get(v)]
            if i>=stop and i+1<len(path):
                h=path[i+1]
                if len(free)%2:ops[v].append(('pair',[free.pop(),h]))
                else:half[v]=h
            elif len(free)%2:half[v]=free.pop()
            for j in range(0,len(free),2):ops[v].append(('pair',free[j:j+2]))
    ops[root]=[('root',[u]) for u in children[root]]
    owned=[u for seq in ops.values() for _,vs in seq for u in vs]+list(half.values())
    if sorted(owned)!=sorted(order[1:]):raise AssertionError('edge partition failed')
    exponent={};C=8*(4*n+1)
    for v in reversed(order):
        exponent[v]=max([0]+[exponent[u] for _,us in ops[v] for u in us]+([1+exponent[half[v]]] if v in half else []))
        if v!=root and (1<<exponent[v])>4*size[v]:raise AssertionError('exponent bound failed')
    def stride(us):return 1<<max(exponent[u] for u in us)
    A={};F={}
    for path,stop in reversed(paths):
        for v in path:A[v]=C*(1<<exponent[v])+2*sum(F[u] for u in light[v] if u!=fan_child.get(v))
        F[path[-1]]=A[path[-1]]
        for i in range(len(path)-2,stop-1,-1):F[path[i]]=A[path[i]]+2*F[path[i+1]]
        for i in range(stop-3,-1,-3):
            v,a,b,c=path[i:i+4];d=fan_child.get(a);us=[a,b,c]+([] if d is None else [d]);k=2 if d is None else 3
            F[v]=A[v]+k*(A[a]+C*stride(us))+A[b]+F[c]+(0 if d is None else F[d])
    def val2(x):return (x&-x).bit_length()-1
    labels={root:0};used={0};pending=deque([root])
    while pending:
        v=pending.popleft();P=labels[v]
        for kind,us in ops[v]:
            D=stride(us);q=D.bit_length()-1
            e=q if v==root else next(i for i in range(q,q+3) if val2(P) not in (i,i+1))
            lo=A[us[0]] if kind in ('fan','triple') else F[us[0]]
            step=1<<(e+1);start=lo+((1<<e)-lo)%step
            chains=[]
            for u in us:
                ch=[u]
                while ch[-1] in half:ch.append(half[ch[-1]])
                chains.append(ch)
            for t in range(start,lo+C*D+1,step):
                proposed={};bad=False;seen=set()
                for i,ch in enumerate(chains):
                    x=t if i==0 else P-i*t
                    for j,u in enumerate(ch):
                        if x<=0 or x in used or x in seen or x%(1<<exponent[u]) or x<A[u] or (u in F and x<F[u]):bad=True;break
                        proposed[u]=x;seen.add(x)
                        if j+1<len(ch):
                            if x%2:bad=True;break
                            x//=2
                    if bad:break
                if not bad:break
            else:raise AssertionError('no admissible block parameter')
            labels.update(proposed);used.update(seen);pending.extend(proposed)
    x=[labels[v] for v in range(n)]
    if max(x)>160*(4*n+1)*n*n or not consistent(n,edges,x,root):raise AssertionError('certificate failed')
    return x
