"""Construct or refute root-zero for the specific rooted D(a,b) family."""
from itertools import combinations
from verifiers.graceful import graceful

def family(a,b):
    if type(a) is not int or type(b) is not int or a<1 or b<1:raise ValueError('positive leaf counts required')
    return [(0,1),(0,2)]+[(1,v) for v in range(3,3+a)]+[(2,v) for v in range(3+a,3+a+b)]

def root_zero(a,b):
    edges=family(a,b);M=a+b+2
    for k in range(1,M//2+1):
        if M%k:continue
        d=M-k
        for low,c in ((1,a),(2,b)):
            j=c-(M//k-2)
            if not (0<=j<=k-1 and (k%2==0 or j%2==0)):continue
            Y=set()
            if j%2:Y.add((M+d)//2);j-=1
            for h in range(1,j//2+1):Y.update((d+h,M-h))
            C=set(range(k,d,k))|Y
            low_leaves=list(range(3,3+a)) if low==1 else list(range(3+a,M+1));high_leaves=list(range(3+a,M+1)) if low==1 else list(range(3,3+a));high=3-low
            x=[None]*(M+1);x[0]=0;x[low]=d;x[high]=M
            for v,l in zip(low_leaves,sorted(C)):x[v]=l
            rem=sorted(set(range(1,M))-{d}-C)
            for v,l in zip(high_leaves,rem):x[v]=l
            assert graceful(M+1,edges,x)
            return x
    return None

def brute_root_zero(a,b):
    """Literal finite oracle, independent of divisibility criterion; capped."""
    edges=family(a,b);M=a+b+2
    if M>18:raise ValueError('exhaustive oracle capped at 18')
    for center1,center2 in [(M,d) for d in range(1,M)]+[(d,M) for d in range(1,M)]:
        choices=sorted(set(range(1,M+1))-{center1,center2})
        for A in combinations(choices,a):
            x=[0,center1,center2]+list(A)+sorted(set(choices)-set(A))
            if graceful(M+1,edges,x):return x
    return None
