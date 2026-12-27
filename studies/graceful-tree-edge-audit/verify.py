"""Independent ordinary-graceful verifier. No search code, compiler or third-party package."""
import hashlib,json
from trees import edges
TAG='researchforge.graceful-tree/v1'
def exact_keys(d,keys):
    if type(d)!=dict or set(d)!=set(keys):raise ValueError('unexpected or missing JSON fields')
def load_json(path):
    def object_from(pairs):
        out={}
        for k,v in pairs:
            if k in out:raise ValueError('duplicate JSON key: '+k)
            out[k]=v
        return out
    with open(path,encoding='utf8') as f:return json.load(f,object_pairs_hook=object_from)
def tree(obj):
    exact_keys(obj,('n','edges'));n=obj['n'];return n,edges(n,obj['edges'])
def identity(n,E):
    encoded=json.dumps([n,E],separators=(',',':')).encode('ascii')
    return hashlib.sha256(encoded).hexdigest()
def certificate(n,E,L):
    if type(L)!=list or len(L)!=n or any(type(x)!=int for x in L) or sorted(L)!=list(range(n)):
        raise ValueError('vertex labels must be a permutation of 0..n-1')
    ds=[(abs(L[v]-L[u]),u,v) for u,v in E];ds.sort(reverse=True)
    if [d for d,_,_ in ds]!=list(range(n-1,0,-1)):raise ValueError('edge differences are not 1..n-1 exactly once')
    # Independent high-edge prefix width by union-find, not used-minus-edges as in the search.
    parent=list(range(n));active=set();clusters=peak=0
    def root(x):
        while parent[x]!=x:x=parent[x]
        return x
    for _,u,v in ds:
        for x in (u,v):
            if x not in active:active.add(x);clusters+=1
        a,b=root(u),root(v)
        if a==b:raise ValueError('cycle in witness tree')
        parent[a]=b;clusters-=1;peak=max(peak,clusters)
    return {'schema':TAG,'tree_id':identity(n,E),'labels':L,'zero':L.index(0),'peak':peak,
            'maximum_edge':list(ds[0][1:]) if ds else None}
def verify(obj,cert,required_root=None,max_width=None,anchor=None):
    n,E=tree(obj)
    if type(cert)!=dict:raise ValueError('certificate must be an object')
    result=certificate(n,E,cert.get('labels'))
    # Equality as serialized JSON prevents false==0 / true==1 type confusion in metadata.
    if json.dumps(result,sort_keys=True,separators=(',',':'))!=json.dumps(cert,sort_keys=True,separators=(',',':')):
        raise ValueError('certificate metadata or tree binding mismatch')
    if required_root is not None and result['zero']!=required_root:raise ValueError('wrong pinned zero vertex')
    if max_width is not None and result['peak']>max_width:raise ValueError('requested prefix width exceeded')
    if anchor is not None and result['maximum_edge']!=list(sorted(anchor)):raise ValueError('wrong maximum edge')
    return result

