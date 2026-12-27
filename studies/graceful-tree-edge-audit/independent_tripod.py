"""Independent exhaustion on tripods with arm lengths 1,2,m-3, no graph-search code."""
from itertools import combinations
import argparse,json,time

def audit(m, stop=True):
    if type(m)!=int or not 4<=m<=255:raise ValueError("4..255 edges required")
    case=visits=0
    for a in range(1,m+1):
        for b in range(2,m+1):
            if a==b:continue
            for c in range(1,b):
                if c==a:continue
                case+=1
                # First short-arm labels are a and b from zero; second is b+c or b-c.
                for tip in (b+c,b-c):
                    if not 0<tip<=m or tip==a:continue
                    taken={0,a,b,tip}
                    remaining=[d for d in range(m,0,-1) if d!=a and d!=b and d!=c]
                    path=[0]
                    def walk(j):
                        nonlocal visits
                        visits+=1
                        if j==len(remaining):return path[1:]
                        here=path[-1];d=remaining[j]
                        for v in (here+d,here-d):
                            if 0<=v<=m and v not in taken:
                                path.append(v);taken.add(v)
                                sol=walk(j+1)
                                if sol is not None:return sol
                                taken.remove(v);path.pop()
                        return None
                    p=walk(0)
                    if p is not None:return {'m':m,'status':'WITNESS','case_count':case,'walk_nodes':visits,'labels':[0,a,b,tip]+p}
    assert case==m*(m-1)*(m-2)//2
    return {'m':m,'status':'NO_HUB_DECREASING','case_count':case,'walk_nodes':visits}
if __name__=='__main__':
    q=argparse.ArgumentParser();q.add_argument('m',type=int);x=q.parse_args();print(json.dumps(audit(x.m)))
