"""Independent small oracle + CLI abuse/regression tests. Python stdlib only."""
from itertools import permutations
from collections import defaultdict,deque
import argparse,sys,subprocess,json,tempfile,os,shutil
from pathlib import Path
from trees import free_levels,edges,adj,line
from verify import load_json,verify,certificate,tree
HERE=Path(__file__).resolve().parent
def oracle(n,E):
    # Enumerate *vertex permutations*, no decrementing differences, symmetry pruning, or search code.
    keys=set()
    for f in permutations(range(n)):
        ds=[abs(f[u]-f[v]) for u,v in E]
        if sorted(ds)!=list(range(1,n)):continue
        ix=ds.index(n-1) if E else -1;p=0
        for d in range(n-1,0,-1):
            graph=defaultdict(set)
            for k,(u,v) in enumerate(E):
                if ds[k]>=d:graph[u].add(v);graph[v].add(u)
            unseen=set(graph);comps=0
            while unseen:
                comps+=1;q=[unseen.pop()]
                while q:
                    for v in graph[q.pop()]:
                        if v in unseen:unseen.remove(v);q.append(v)
            p=max(p,comps)
        for v in (-1,f.index(0)):
            for e in (-1,ix):
                for w in set([1,2,n]):
                    if p<=w:keys.add((v,e,w))
    return keys
def cross(engine,largest=8):
    cases=perms=trees_checked=0
    from math import factorial
    for n,level in free_levels(largest):
        table=[]
        for j,E in enumerate(level):
            E=edges(n,E);k=oracle(n,E);table.append((E,k));trees_checked+=1;perms+=factorial(n)
        for root in range(-1,n):
            for edge in range(-1,n-1):
                for w in sorted({1,2,n}):
                    inp=''.join(line(n,E) for E,_ in table)
                    o=subprocess.run([str(engine),str(w),'10000000','83',str(edge),str(root),'1000000000'],input=inp,text=True,capture_output=True,check=True)
                    rows=o.stdout.splitlines();assert len(rows)==len(table)
                    for (E,truth),row in zip(table,rows):
                        c=row.split();assert c[0]!='UNKNOWN';ok=c[0]=='SAT'
                        assert ok==((root,edge,w) in truth),(n,E,root,edge,w,truth,row)
                        if ok:
                            obj={'n':n,'edges':E}
                            cert=certificate(n,E,list(map(int,c[3:])))
                            verify(obj,cert,None if root<0 else root,w,None if edge<0 else E[edge])
                        cases+=1
    return {'distinct_trees':trees_checked,'permutations':perms,'decisions':cases}
def external(entry):
    def run(args,code,details=True):
        p=subprocess.run([sys.executable,'-B',str(entry)]+list(map(str,args)),capture_output=True,text=True)
        assert p.returncode==code,(args,code,p.stdout,p.stderr)
        return json.loads(p.stdout if code!=2 else p.stderr) if details else None
    static=HERE/'examples';treefile=static/'spider48.json';known=static/'hub-zero.json'
    with tempfile.TemporaryDirectory() as d:
        wd=Path(d);f=wd/'tree.json';c=wd/'out.json';bad=wd/'bad.json'
        run(['verify',treefile,known,'--width','2','--root',0],0)
        for m in (4,5,6,47,60,254,255):
            r=run(['tripod',m,'--two-fronts'],0);verify(r['tree'],r['certificate'],0,2)
            if m%3!=2:
                r=run(['tripod',m,'--hub-decreasing'],0);verify(r['tree'],r['certificate'],0,1)
            else:
                r=run(['tripod',m,'--hub-decreasing'],3);assert r['result']=='FORMULA_NOT_APPLICABLE' and r['certificate'] is None
        au=run(['audit-spider'],0);assert (au['status'],au['case_count'],au['walk_nodes'])==('NO_HUB_DECREASING',48645,946816)
        run(['tripod',256,'--two-fronts'],2)
        run(['verify',treefile,known,'--width','1'],2)
        run(['verify',treefile,known,'--edge','3,5'],2)
        run(['search',treefile,'--width','1','--root','0','--strategy','single','--states','1000000','--out',c],4)
        assert not c.exists()
        run(['search',treefile,'--states',0,'--out',c],3);assert not c.exists()
        r=run(['search',treefile,'--probes',1,'--out',c],3);assert not c.exists()
        assert sum(x.get('probes',0) for x in r['runs'])<=1
        run(['search',treefile,'--width',2,'--root',0,'--strategy','single','--out',c],0)
        run(['verify',treefile,c,'--root',0,'--width',2],0)
        before=c.read_bytes();run(['search',treefile,'--out',c],2);assert before==c.read_bytes()
        good=load_json(c)
        for mut in ('duplicate','flip','root','peak','bool','digest'):
            z=dict(good);z['labels']=z['labels'][:]
            if mut=='duplicate':z['labels'][0]=z['labels'][1]
            elif mut=='flip':z['labels'][2],z['labels'][5]=z['labels'][5],z['labels'][2]
            elif mut=='root':z['zero']=(z['zero']+1)%48
            elif mut=='peak':z['peak']=True
            elif mut=='bool':z['labels'][0]=False
            else:z['tree_id']='0'*64
            bad.write_text(json.dumps(z));run(['verify',treefile,bad],2)
        wrong=load_json(treefile);wrong['edges'][-1]=[0,47];f.write_text(json.dumps(wrong));run(['verify',f,c],2)
        dup=wd/'dup.json';dup.write_text('{"n":1,"n":1,"edges":[]}');run(['search',dup],2)
        for obj in ({'n':True,'edges':[]},{'n':3,'edges':[[0,1],[1,0]]},{'n':2,'edges':[[0,2]]},{'n':4,'edges':[[0,1],[0,2],[1,2]]}):
            f.write_text(json.dumps(obj));run(['search',f],2)
        f.write_text('{"n":1,"edges":[]}');r=run(['search',f],0);assert r['certificate']['labels']==[0] and r['certificate']['peak']==0
        # The witness searcher is not in the trust base for positive results.
        fake=wd/'wrongworker';fake.write_text('#!/bin/sh\nprintf "SAT 1 1 0 0\\n"\n');fake.chmod(0o755)
        run(['search',treefile,'--engine',fake],2)
        out=wd/'TreeCertificate.lean';run(['lean',treefile,c,'--out',out],0);assert 'classical_witness' in out.read_text()
        run(['lean',treefile,c,'--out',out],2)
        if os.environ.get('LEAN'):subprocess.run([os.environ['LEAN'],'-j1',str(out)],check=True)
        # Explicit timeout fixture verifies the *whole child process* is interrupted, not counted as rejection.
        slow=wd/'slow';slow.write_text('#!/bin/sh\nexec sleep 3\n');slow.chmod(0o755)
        target=wd/'timeout.json';r=run(['search',treefile,'--engine',slow,'--seconds',1,'--out',target],3)
        assert not target.exists() and r['runs'][-1]['reason']=='deadline'
    return 'PASS public CLI: SAT / budget / deadline / exhausted / corrupted / stale / optional Lean export'
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--entry',type=Path,default=HERE.parents[1]/'rf_graceful.py')
    p.add_argument('--max-oracle',type=int,default=8);args=p.parse_args()
    from cli import BIN
    print(external(args.entry));print('PASS independent permutation oracle:',cross(BIN,args.max_oracle))


