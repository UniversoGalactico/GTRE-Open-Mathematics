"""Predeclared campaign. Does not use a timeout or number of visited states as a counterexample."""
import argparse,json,sys,time
from pathlib import Path
from types import SimpleNamespace
from cli import search
from trees import sample,canonical
from verify import certificate,verify,identity,load_json,exact_keys,tree
SIZES=(36,40,48,60,80,100,120)
KINDS=('uniform','recursive','degree3','spine','split')
def cases():
    for n in SIZES:
        for k in KINDS:
            for j in range(10):
                name=f'{k}-{n}-{j}';o={'n':n,'edges':sample(n,k,20261226+j)}
                yield name,o
def config(strategy,states,probes,seed,engine=None,width=None):
    return SimpleNamespace(edge=None,root=None,width=width,states=states,probes=probes,seed=seed,
              seconds=120,strategy=strategy,engine=engine)
def run(out):
    if Path(out).exists():raise ValueError('refusing existing evidence file')
    data={'schema':'rf-tree-campaign/v1','cases':{}}
    for name,o in cases():
        # Same budgets. Single uses connected prefixes; portfolio ends without that restriction.
        r0,_=search(o,config('single',200000,30000000,0,width=1))
        r1,_=search(o,config('portfolio',200000,30000000,0))
        asserts=[r0,r1];best=r1.get('certificate') or r0.get('certificate')
        # Hard tail is chosen only by failure of both comparable methods and retained even when unsolved.
        if not best:
            for seed in (11,23,47,83):
                r,_=search(o,config('portfolio',1000000,120000000,seed))
                asserts.append(r);best=r.get('certificate')
                if best:break
        sets=[]
        for r in asserts:
            sets.append([r['result'],sum(v.get('states',0) for v in r['runs']),sum(v.get('probes',0) for v in r['runs'])])
        data['cases'][name]={'id':identity(*tree(o)),'runs':sets,'baseline_labels':(r0.get('certificate') or {}).get('labels'),'certificate':best}
    with open(out,'x',encoding='utf8') as f:json.dump(data,f,sort_keys=True,separators=(',',':'));f.write('\n')
    return audit(data)
def audit(man):
    exact_keys(man,['schema','cases'])
    if man['schema']!='rf-tree-campaign/v1':raise ValueError('wrong campaign schema')
    planned=list(cases())
    if set(man['cases'])!=set(k for k,_ in planned):raise ValueError('cherry-picked or missing case')
    result={'trees':0,'unique_unlabeled':0,'baseline':0,'portfolio':0,'baseline_only':0,'portfolio_only':0,
            'verified':0,'unresolved':[],'by_size':{}}
    seen=set()
    for name,o in planned:
        n,E=tree(o);row=man['cases'][name];exact_keys(row,['id','runs','baseline_labels','certificate'])
        if row['id']!=identity(n,E):raise ValueError('wrong tree identity: '+name)
        can=canonical(n,E)
        if can in seen:raise ValueError('duplicate unlabeled tree')
        seen.add(can);r=row['runs']
        if not 2<=len(r)<=6:raise ValueError('wrong campaign row length')
        for idx,item in enumerate(r):
            if not isinstance(item,list) or len(item)!=3:raise ValueError('invalid run record')
            status,st,pb=item
            if status not in ('UNKNOWN','GRACEFUL','SEARCH_EXHAUSTED') or type(st)!=int or type(pb)!=int or not 0<=st<=(200000 if idx<2 else 1000000) or not 0<=pb<=(30000000 if idx<2 else 120000000):
                raise ValueError('invalid run outcome or budget')
        if (len(r)>2 and any(v[0]=='GRACEFUL' for v in r[:2])) or any(v[0]=='GRACEFUL' for v in r[2:-1]):raise ValueError('inconsistent hard-tail selection')
        if len(r)<6 and not any(v[0]=='GRACEFUL' for v in r):raise ValueError('incomplete hard-tail row')
        b=(r[0][0]=='GRACEFUL');p=(r[1][0]=='GRACEFUL')
        if b:
            base=certificate(n,E,row['baseline_labels']);verify(o,base,max_width=1)
        elif row['baseline_labels'] is not None:raise ValueError('spurious baseline witness')
        result['trees']+=1;result['baseline']+=b;result['portfolio']+=p;result['baseline_only']+=b and not p;result['portfolio_only']+=p and not b
        if str(n) not in result['by_size']:result['by_size'][str(n)]=[0,0]
        if row['certificate'] is None:
            if any(v[0]=='GRACEFUL' for v in r):raise ValueError('missing witness')
            result['unresolved'].append(name);result['by_size'][str(n)][1]+=1
        else:
            if not any(v[0]=='GRACEFUL' for v in r):raise ValueError('positive result not accounted for')
            verify(o,row['certificate']);result['verified']+=1;result['by_size'][str(n)][0]+=1
    result['unique_unlabeled']=len(seen);return result
if __name__=='__main__':
    p=argparse.ArgumentParser();b=p.add_mutually_exclusive_group(required=True);b.add_argument('--run',metavar='NEW_JSON');b.add_argument('--verify',metavar='JSON')
    a=p.parse_args();res=run(a.run) if a.run else audit(load_json(a.verify));print(json.dumps(res,sort_keys=True))


