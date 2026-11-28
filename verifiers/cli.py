"""Small local JSON interface for checking or constructing tree labelings."""
import argparse
import json
import math
import sys
from collections import Counter
from pathlib import Path
from algorithms.cubic import construct
from experiments.exact_search import find
from verifiers.graceful import consistent, differences, graceful, is_tree

MAX_BYTES=1024*1024


def _pairs(pairs):
    out={}
    for key,value in pairs:
        if key in out:raise ValueError('duplicate JSON key')
        out[key]=value
    return out


def _constant(_):raise ValueError('nonfinite JSON number')


def load_case(path):
    """Read a bounded JSON data file, not executable Python or a pickle."""
    with Path(path).open('rb') as f:raw=f.read(MAX_BYTES+1)
    if len(raw)>MAX_BYTES:raise ValueError('JSON file exceeds 1 MiB')
    data=json.loads(raw.decode('utf-8-sig'),object_pairs_hook=_pairs,parse_constant=_constant)
    if not isinstance(data,dict) or not {'order','edges'}<=set(data) or set(data)-{'order','edges','labels','root'}:
        raise ValueError('expected order, edges, and optional labels/root')
    n=data['order'];edges=data['edges']
    if type(n) is not int or not 1<=n<=100000 or not isinstance(edges,list) or any(not isinstance(e,list) or len(e)!=2 for e in edges) or not is_tree(n,edges):
        raise ValueError('expected a simple tree on vertices 0..order-1, order 1..100000')
    if 'labels' in data and (not isinstance(data['labels'],list) or len(data['labels'])!=n or any(type(x) is not int or x<0 for x in data['labels'])):
        raise ValueError('labels must be order nonnegative integers')
    if 'root' in data and (type(data['root']) is not int or not 0<=data['root']<n):raise ValueError('root out of range')
    return data


def check_case(data,want_consistent=False):
    n,e,f=data['order'],data['edges'],data.get('labels')
    if f is None:raise ValueError('check requires labels')
    if want_consistent:
        if 'root' not in data:raise ValueError('consistent check requires root')
        ok=consistent(n,e,f,data['root']);return {'kind':'consistent','valid':ok,'order':n,'max_label':max(f)}
    ok=graceful(n,e,f);bijective=set(f)==set(range(n)) and len(f)==n
    out={'kind':'graceful','valid':ok,'order':n,'vertex_bijection':bijective}
    if bijective:
        m=Counter(differences(e,f));out.update(defect=n-1-len(m),missing=[j for j in range(1,n) if not m[j]],repeated={str(j):v for j,v in sorted(m.items()) if v>1})
    return out


def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__)
    sub=p.add_subparsers(dest='action',required=True)
    check=sub.add_parser('check',help='check supplied labels');check.add_argument('file');check.add_argument('--consistent',action='store_true',help='check consistency at the supplied root, not grace')
    search=sub.add_parser('search',help='bounded exhaustive graceful search, order <=10');search.add_argument('file');search.add_argument('--timeout',type=float,default=2.0,help='seconds, >0 and <=30')
    gen=sub.add_parser('construct',help='consistent construction, not necessarily grace');gen.add_argument('file')
    for parser in (search,gen):parser.add_argument('--case-only',action='store_true',help='on success emit only the reusable input-case fields')
    a=p.parse_args(argv)
    try:
        d=load_case(a.file);n=d['order'];e=d['edges']
        if a.action=='check':
            result=check_case(d,a.consistent);code=0 if result['valid'] else 1
        elif a.action=='search':
            if not math.isfinite(a.timeout) or not 0<a.timeout<=30:raise ValueError('timeout must be finite and in (0,30]')
            status,f,count=find(n,e,root=d.get('root'),timeout=a.timeout)
            result={'kind':'graceful_search','status':status,'root_zero_constraint':d.get('root'),'tested':count,'order':n,'edges':e,'labels':f};code={'WITNESS':0,'EXHAUSTED':1,'UNKNOWN':3}[status]
        else:
            if n>10000:raise ValueError('reference constructor capped at order 10000')
            root=d.get('root',0);f=construct(n,e,root)
            result={'kind':'consistent_construction','valid':consistent(n,e,f,root),'order':n,'edges':e,'root':root,'labels':f,'graceful':graceful(n,e,f)};code=0 if result['valid'] else 1
        if getattr(a,'case_only',False) and code==0:
            result={key:result[key] for key in ('order','edges','labels','root') if key in result}
            if a.action=='search' and 'root' in d:result['root']=d['root']
        print(json.dumps(result,ensure_ascii=False,indent=2));return code
    except (OSError,UnicodeError,ValueError,RecursionError) as e:
        # Invalid input is distinct from a false mathematical assertion.
        print('Input error: '+str(e),file=sys.stderr);return 2
if __name__=='__main__':raise SystemExit(main())
