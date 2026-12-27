"""All three-armed spiders through order 48, pinning zero at the unique fork.
The negative is also in Sharpness.lean. All positive rows retain the labels.
"""
import argparse, collections, hashlib, json, subprocess, tempfile
from pathlib import Path
from verify import tree,certificate,verify
HERE=Path(__file__).resolve().parent
def arms():
    for n in range(4,49):
        for a in range(1,(n-1)//3+1):
            for b in range(a,(n-1-a)//2+1): yield (a,b,n-1-a-b)
def run():
    triples=list(arms())
    with tempfile.TemporaryDirectory() as d:
        exe=Path(d)/'spider'
        subprocess.run(['c++','-std=c++17','-O3',str(HERE/'three_arm_search.cpp'),'-o',str(exe)],check=True)
        data=subprocess.run([exe],input=''.join('%d %d %d\n'%t for t in triples),text=True,capture_output=True,check=True).stdout
    rows=data.splitlines()
    if len(rows)!=len(triples): raise ValueError('missing or duplicate rows')
    counts=collections.Counter();negative=[];unknown=[]
    for arms_expected,line in zip(triples,rows):
        a,b,c,status,nodes,*labels=line.split();A=tuple(map(int,(a,b,c)));n=1+sum(A)
        if A!=arms_expected or int(nodes)<=0:raise ValueError('misbound row')
        E=[];v=0
        for l in A:
            prev=0
            for _ in range(l):v+=1;E.append([prev,v]);prev=v
        obj={'n':n,'edges':E};n,E=tree(obj)
        if status=='SAT':
            L=[0]+list(map(int,labels))
            verify(obj,certificate(n,E,L),0,1)
            counts['all_yes']+=1
            if n<48: counts['yes_below_48']+=1
        elif status=='EXHAUSTED' and not labels:negative.append(A)
        elif status=='UNKNOWN' and not labels:unknown.append(A)
        else:raise ValueError('malformed row')
    if counts!={'all_yes':2971,'yes_below_48':2788} or negative!=[(1,2,44)] or unknown:
        raise ValueError('unexpected census: '+repr((counts,negative,unknown)))
    return data,dict(counts,total=len(rows),no=negative,unknown=unknown,sha256=hashlib.sha256(data.encode()).hexdigest())
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--save',type=Path,help='save plain-text witnesses without overwriting an existing file')
    opts=p.parse_args();data,result=run()
    if opts.save:
        with opts.save.open('x') as f:f.write(data)
    print(json.dumps(result,sort_keys=True))
