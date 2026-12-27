"""Preregistered follow-up for the budgeted portfolio's three UNKNOWNs; never changes the base benchmark."""
from cli import search
from verify import tree,verify,load_json,identity
from campaign import config,cases,audit
import json,sys
from pathlib import Path
def run(src,dst):
    if Path(dst).exists():raise ValueError('refusing existing file')
    man=load_json(src);unresolved=set(audit(man)['unresolved']);results={}
    for name,o in cases():
        if name not in unresolved:continue
        acc=[];result=None
        for j in range(1,101):
            # Modest independent restarts, deliberately favoring width 2 over a single connected prefix.
            w=(1,2,2,3,None)[j%5];cfg=config('single',40000,4000000,1327*j,width=w)
            r,c=search(o,cfg);acc.append([j,w,r['result'],r['runs'][0].get('states'),r['runs'][0].get('probes')])
            if c==0:result=r['certificate'];verify(o,result);break
        results[name]={'tree_id':identity(*tree(o)),'attempts':acc,'witness':result}
    with open(dst,'x') as f:json.dump(results,f,sort_keys=True,separators=(',',':'));f.write('\n')
    print({k:(len(v['attempts']),v['witness'] is not None) for k,v in results.items()})
def check(src,archive):
    base=audit(load_json(src));left=set(base['unresolved']);data=load_json(archive)
    if set(data)!=left:raise ValueError('tail omits or adds a benchmark tree')
    counts={}
    for name,o in cases():
        if name not in left:continue
        r=data[name];a=r['attempts'];cert=r['witness']
        if r['tree_id']!=identity(*tree(o)) or not 1<=len(a)<=100:raise ValueError('tail binding or count')
        for idx,record in enumerate(a,1):
            j,w,status,st,probes=record
            if j!=idx or w!=(1,2,2,3,None)[j%5] or status not in ('GRACEFUL','UNKNOWN','SEARCH_EXHAUSTED') or type(st)!=int or type(probes)!=int or not 0<=st<=40000 or not 0<=probes<=4000000:raise ValueError('invalid restart row')
            if status=='GRACEFUL' and j!=len(a):raise ValueError('search after witness')
        if cert is not None:
            if a[-1][2]!='GRACEFUL':raise ValueError('missing positive run')
            verify(o,cert,max_width=a[-1][1])
        elif len(a)!=100 or a[-1][2]=='GRACEFUL':raise ValueError('incomplete negative track')
        counts[name]=[len(a),cert is not None]
    return counts
if __name__=='__main__':
    if len(sys.argv)==4 and sys.argv[1]=='--verify':print(json.dumps(check(sys.argv[2],sys.argv[3]),sort_keys=True))
    elif len(sys.argv)==4 and sys.argv[1]=='--run':run(sys.argv[2],sys.argv[3])
    else:raise SystemExit('usage: tail_experiment.py --run|--verify BASE.json TAIL.json')


