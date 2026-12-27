"""Public ResearchForge graceful-tree audit CLI. JSON in/out; no negative claim from timeouts."""
import argparse,json,os,subprocess,sys,time,shutil,tempfile
from pathlib import Path
from verify import load_json,tree,certificate,verify
from trees import line
HERE=Path(__file__).resolve().parent
BIN=HERE/'.build'/('rf_tree.exe' if os.name=='nt' else 'rf_tree')
def say(o):
    print(json.dumps(o,ensure_ascii=False,sort_keys=True,separators=(',',':')))
def compile_engine(compiler):
    dest=BIN.parent;dest.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest) as td:
        tmp=Path(td)/BIN.name
        subprocess.run([compiler,'-O3','-std=c++17','-Wall','-Wextra','-pedantic',str(HERE/'kernel.cpp'),'-o',str(tmp)],check=True)
        os.replace(tmp,BIN)
    return BIN
def anchor_of(s,n,E):
    if s is None:return None,-1
    try:q=tuple(sorted(map(int,s.split(','))))
    except ValueError as e:raise ValueError('edge must be u,v') from e
    if len(q)!=2 or q not in E:raise ValueError('maximum edge is not in this tree')
    return q,E.index(q)
def bounds(x,lo,hi,key):
    if type(x)!=int or not lo<=x<=hi:raise ValueError(f'{key} must be in [{lo},{hi}]')
    return x
def search(o,a):
    n,E=tree(o);anchor,idx=anchor_of(a.edge,n,E)
    root=-1 if a.root is None else bounds(a.root,0,n-1,'root');budget=bounds(a.states,0,10**12,'states')
    probes=bounds(a.probes,0,10**15,'probes');maxwidth=n if a.width is None else bounds(a.width,1,n,'width')
    bounds(a.seconds,1,3600,'seconds');bounds(a.seed,0,2**63-1,'seed')
    exe=Path(a.engine).resolve() if a.engine else BIN
    if not exe.is_file():raise ValueError('run the build command first; verification needs no compiler')
    body=line(n,E);deadline=time.monotonic()+a.seconds
    used=spentp=0;log=[]
    # In automatic mode the final pass always allows arbitrary prefix fragmentation.
    sched=[(maxwidth,a.seed)] if a.strategy=='single' else [(min(1,maxwidth),a.seed),(min(1,maxwidth),a.seed+1),(min(2,maxwidth),a.seed+2),(maxwidth,a.seed+3)]
    for j,(w,s) in enumerate(sched):
        slots=len(sched)-j;states=(budget-used)//slots;pb=(probes-spentp)//slots
        rest=deadline-time.monotonic()
        if rest<=0:
            log.append({'reason':'deadline','counts':'no run'});break
        try:p=subprocess.run([str(exe),str(w),str(states),str(s),str(idx),str(root),str(pb)],
            input=body,text=True,timeout=rest,capture_output=True,check=True)
        except subprocess.TimeoutExpired:
            log.append({'reason':'deadline','states_allocated':states,'probes_allocated':pb,'counts':'interrupted run not reported'});break
        v=p.stdout.split()
        if len(v)<3 or v[0] not in ('SAT','UNKNOWN','EXHAUSTED'):raise ValueError('malformed engine response')
        st,sp=map(int,v[1:3]);bounds(st,0,states,'used states');bounds(sp,0,pb,'used probes')
        used+=st;spentp+=sp;log.append({'width':w,'seed':s,'result':v[0],'states':st,'probes':sp,'states_allocated':states,'probes_allocated':pb})
        if v[0]=='SAT':
            c=certificate(n,E,[int(x) for x in v[3:]])
            verify(o,c,a.root,w,anchor)
            return {'result':'GRACEFUL','certificate':c,'runs':log},0
        if len(v)!=3:raise ValueError('unexpected negative result payload')
        if v[0]=='EXHAUSTED' and w==maxwidth:
            return {'result':'SEARCH_EXHAUSTED','scope':{'root':a.root,'maximum_edge':anchor,'width':maxwidth},
                    'independent_negative_proof':False,'runs':log},4
    return {'result':'UNKNOWN','runs':log},3
def main(argv=None):
    p=argparse.ArgumentParser(description='ResearchForge Math / classical graceful tree certificates and search.')
    sub=p.add_subparsers(dest='op',required=True)
    b=sub.add_parser('build',help='build the C++17 search worker (verification is pure Python)')
    b.add_argument('--cxx',default=os.environ.get('CXX','g++'))
    s=sub.add_parser('search',help='bounded tree search; returns UNKNOWN rather than guessing')
    s.add_argument('tree');s.add_argument('--states',type=int,default=1000000);s.add_argument('--probes',type=int,default=200000000)
    s.add_argument('--seconds',type=int,default=30);s.add_argument('--seed',type=int,default=0)
    s.add_argument('--strategy',choices=('single','portfolio'),default='portfolio');s.add_argument('--width',type=int)
    s.add_argument('--root',type=int);s.add_argument('--edge');s.add_argument('--engine');s.add_argument('--out',help='write certificate only on success, refuse pre-existing files')
    v=sub.add_parser('verify',help='verify a certificate against the original tree; no search engine required')
    v.add_argument('tree');v.add_argument('certificate');v.add_argument('--root',type=int);v.add_argument('--width',type=int);v.add_argument('--edge')
    le=sub.add_parser('lean',help='export a standalone Lean proof of the input tree and its ordinary graceful witness')
    le.add_argument('tree');le.add_argument('certificate');le.add_argument('--out',required=True)
    t=sub.add_parser('tripod',help='direct labeling on legs 1,2,m-3 (m counts edges)')
    t.add_argument('m',type=int);modes=t.add_mutually_exclusive_group();modes.add_argument('--two-fronts',action='store_true',help='pin the hub to zero for ANY size, using at most two components');modes.add_argument('--hub-decreasing',action='store_true',help='use the theorem for m mod 3 = 0 or 1')
    au=sub.add_parser('audit-spider',help='independent complete signed-walk check of the 48-vertex restricted counterexample')
    a=p.parse_args(argv)
    try:
        if a.op=='build':say({'built':str(compile_engine(a.cxx))});return 0
        if a.op=='tripod':
            from spiders import make
            o,c=make(a.m,a.hub_decreasing,a.two_fronts)
            say({'result':'GRACEFUL' if c else 'FORMULA_NOT_APPLICABLE','tree':o,'certificate':c})
            return 0 if c else 3
        if a.op=='audit-spider':
            from independent_tripod import audit
            say(audit(47));return 0
        o=load_json(a.tree);n,E=tree(o)
        if a.op=='lean':
            from export import lean_source
            source=lean_source(o,load_json(a.certificate))
            with open(a.out,'x',encoding='utf8') as f:f.write(source)
            say({'result':'LEAN_SOURCE','compile_with':'Lean 4.12.0','out':a.out});return 0
        if a.op=='verify':
            e,_=anchor_of(a.edge,n,E)
            if a.root is not None:bounds(a.root,0,n-1,'root')
            if a.width is not None:bounds(a.width,1,n,'width')
            c=verify(o,load_json(a.certificate),a.root,a.width,e)
            say({'result':'VERIFIED','tree_id':c['tree_id'],'n':n,'peak':c['peak']});return 0
        if a.out and Path(a.out).exists():raise ValueError('output already exists: refusing stale or overwritten evidence')
        rr,code=search(o,a)
        if a.out and code==0:
            with open(a.out,'x',encoding='utf8') as f:json.dump(rr['certificate'],f,sort_keys=True);f.write('\n')
        say(rr);return code
    except (ValueError,OSError,subprocess.SubprocessError) as e:
        print(json.dumps({'result':'INVALID_OR_ERROR','error':str(e)}),file=sys.stderr);return 2
if __name__=='__main__':raise SystemExit(main())




