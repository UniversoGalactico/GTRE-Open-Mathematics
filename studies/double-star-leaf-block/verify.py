"""Independent exhaustive checker for small double stars. Python 3 standard library.
No parity or reflection shortcuts enter the enumeration. Each labelled assignment
is visited. Colour classes are generated generically from graph adjacency."""
from itertools import permutations, combinations
from math import factorial, comb
from collections import Counter
from urllib.request import urlopen, Request
from hashlib import sha256
import argparse

def partitions(n, k):
    # Unlabelled set partitions, via restricted growth strings.
    groups = [[0]]
    def visit(v):
        if v == n:
            if len(groups) == k:
                yield tuple(tuple(g) for g in groups)
            return
        if k - len(groups) > n - v:
            return
        for g in groups:
            g.append(v)
            yield from visit(v + 1)
            g.pop()
        if len(groups) < k:
            groups.append([v])
            yield from visit(v + 1)
            groups.pop()
    yield from visit(1)

def examine(p, q):
    n = 2+p+q
    edges = [(0,1)] + [(0,i) for i in range(2,2+p)] + [(1,i) for i in range(2+p,n)]
    neighbors = [set() for _ in range(n)]
    for u,v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    def dominates(gs):
        sets = [set(g) for g in gs]
        return all(not (neighbors[v] & g) and
                   (len(g)==1 or any(h <= neighbors[v] for h in sets))
                   for g in sets for v in g)
    gs = next(valid for k in range(1,n+1)
              if (valid:=[s for s in partitions(n,k) if dominates(s)]))
    canon = ((0,), (1,), tuple(range(2,n)))
    assert canon in gs
    assert len(gs[0])==3
    weights = set(range(1,n))
    graceful=canonical=arbitrary=0
    def contiguous(vals):
        return max(vals)-min(vals)+1 == len(vals)
    for f in permutations(range(n)):
        if {abs(f[a]-f[b]) for a,b in edges} != weights:
            continue
        graceful += 1
        canonical += contiguous(f[2:])
        arbitrary += any(all(contiguous([f[i] for i in g]) for g in s) for s in gs)
    assert (canonical>0) == (p%2==0 or q%2==0)
    assert (arbitrary>0) == (min(p,q)==1 or p%2==0 or q%2==0)
    return (p,q,factorial(n),len(gs),graceful,canonical,arbitrary)


# Exactly two order-6 vertices and ten leaves iff two
# distinct symbols each occur five times in its ordinary Prüfer encoding.
def verify_upstream_data(src):
    digest=sha256(); count=0; nbytes=0; found=set(); seen=set(); profile=Counter()
    for line in src:
        digest.update(line); count+=1; nbytes+=len(line)
        xs=line.split()
        if len(xs)!=10: raise ValueError(("length",count,len(xs)))
        hubs=set(xs)
        if len(hubs)==2:
            code=tuple(map(int,xs))
            assert code not in seen
            seen.add(code)
            a,b=map(int,hubs); r=code.count(a); p,q=sorted((r,10-r))
            profile[p,q,abs(a-b)]+=1
            if p==q==5: found.add(code)
    return count,nbytes,digest.hexdigest(),found,profile
def encode(n,edges):
    adj=[set() for _ in range(n)]
    for x,y in edges: adj[x].add(y);adj[y].add(x)
    out=[]
    for _ in range(n-2):
        x=next(i for i,s in enumerate(adj) if len(s)==1)
        y=adj[x].pop();adj[y].remove(x);out.append(y)
    return tuple(out)
def independent_codes():
    n=12;found=set()
    for a,b in combinations(range(n),2):
        rest=set(range(n))-{a,b}
        for L in combinations(sorted(rest),5):
            edges=[(a,b)]+[(a,x) for x in L]+[(b,y) for y in rest-set(L)]
            if {abs(x-y) for x,y in edges} == set(range(1,n)):
                found.add(encode(n,edges))
    return found

def K(t,r):
    if t%2 and r%2:
        return 0
    return comb((t-1)//2,r//2)

def spectrum(p,q,t):
    m=p+q+1
    return ((1+(t<m))*(K(t,p)+K(t,q)))//(1+(p==q))

def total(p,q):
    N=p+q; h=N//2
    def H(r):
        a=comb(h,r//2+1)
        return a if r%2 else 2*a+(N%2)*comb(h,r//2)
    return (2*(H(p)+H(q))+K(N+1,p)+K(N+1,q))//(1+(p==q))

def brute_hist(p,q):
    # Iterate over possible centres and all neighbour sets, no congruences,
    # binomial formula, extremal-centre rule or transfer construction.
    n=p+q+2; expected=set(range(1,n))
    labels=tuple(range(n)); hist=Counter(); candidates=0
    center_pairs=combinations(labels,2) if p==q else permutations(labels,2)
    for a,b in center_pairs:
        rest=tuple(x for x in labels if x not in (a,b))
        for L in combinations(rest,p):
            candidates+=1
            w={abs(a-b)}
            w.update(abs(x-a) for x in L)
            w.update(abs(x-b) for x in rest if x not in L)
            if w==expected:
                hist[abs(a-b)]+=1
    return candidates,hist

DATA='https://raw.githubusercontent.com/IgorBlokhin/Graph-Theory/3d4fb426ddb8404af49998cb9e49eb033462e331/data/12/graceful_prufer_n_12'
# OEIS source pin: oeis/oeisdata b17febafcd6e503a3d34dd51f3c75c0c767830c9.
OEIS_PUBLISHED=(1,2,2,6,6,14,6,22,22,48,18,80,80)  # n=2..14 as observed 2026-12-26.
def balanced(n):
    if n==2: return 1
    if n==3: return 2
    return total((n-2)//2,(n-1)//2)

def main():
    if not __debug__:
        raise SystemExit('Verification requires assertions; run Python without -O/PYTHONOPTIMIZE.')
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--max-n',type=int,default=12,help='maximum order for all-shapes exhaustive edge-set check (default 12)')
    source=ap.add_mutually_exclusive_group()
    source.add_argument('--upstream',action='store_true',help='download pinned independent third-party Prüfer file; optional, approx. 25 MB')
    source.add_argument('--upstream-file',help='verify already downloaded copy without network')
    args=ap.parse_args()
    if not 4<=args.max_n<=17: ap.error('choose --max-n in 4..17')
    print("p q permutations minimum_partitions graceful canonical_DGL any_DGL")
    rows=[examine(p,s-p) for s in range(2,8) for p in range(1,s//2+1)]
    for row in rows:
        print(*row)
        p,q,_,_,gf,cn,_=row
        # Vertex assignments distinguish leaf places and both centres.
        assert gf==total(p,q)*(1+(p==q))*factorial(p)*factorial(q)
        if min(p,q)>=2: assert row[-1]==cn
        assert cn==(K(p+q+1,p)+K(p+q+1,q))*factorial(p)*factorial(q)
    print("DGL:",len(rows),"shapes,",sum(r[2] for r in rows),"vertex permutations")
    checked=shapes=slices=0
    for n in range(4,args.max_n+1):
        for p in range(1,(n-2)//2+1):
            q=n-2-p
            num,obs=brute_hist(p,q); checked+=num;shapes+=1
            for t in range(1,n):
                assert obs[t]==spectrum(p,q,t),(n,p,q,t,obs,spectrum(p,q,t))
                assert bool(obs[t])==any(r<t and not(t%2 and r%2) for r in (p,q))
                slices+=1
            assert sum(obs.values())==total(p,q),(n,p,q,obs,total(p,q))
            if (p,q)==(5,5): print('D(5,5) bridge histogram:',dict(sorted(obs.items())))
    print("Spectrum:",shapes,"shapes,",slices,"weight slices,",checked,"candidate edge sets")
    for k in range(1,151):
        C=comb(2*k,k); D=comb(2*k,k+1)
        assert [balanced(4*k+i) for i in range(4)] == [C,C+4*D,C+4*D,4*C+6*D]
    gap=[(n,old,balanced(n)) for n,old in enumerate(OEIS_PUBLISHED,2) if old!=balanced(n)]
    assert gap==[(12,18,20)],gap
    print("A394759 (n, published, derived):",gap)
    print("Derived n=15..26:",[balanced(n) for n in range(15,27)])
    if args.upstream or args.upstream_file:
        stream=(urlopen(Request(DATA+'?full=1',headers={'User-Agent':'ResearchForge-verifier/1'}),timeout=90)
                if args.upstream else open(args.upstream_file,'rb'))
        with stream as f: lines,nbytes,sha,found,profile=verify_upstream_data(f)
        assert (lines,nbytes,sha)==(1112032,25306276,'ca5725f43a3ac729c13b6042043d42453937d1a038cc7e4071ee929e370105b2'),(lines,nbytes,sha)
        for p in range(1,6):
            for t in range(1,12):
                assert profile[p,10-p,t]==spectrum(p,10-p,t),(p,t,profile)
        print('All five n=12 shapes in external dataset:',[sum(profile[p,10-p,t] for t in range(1,12)) for p in range(1,6)])
        expected=independent_codes()
        assert found==expected and len(found)==20
        print("Upstream:",lines,"lines,",nbytes,"bytes,",sha,"; sets equal, 20/20 Prüfer codes")
if __name__=='__main__': main()
