"""One fixed tripod family, never a bound on all free trees. Root means the degree-three hub."""
from pathlib import Path
import json,subprocess,sys
from cli import BIN
from spiders import tree123,make
from verify import tree,certificate,verify
from trees import line
def classify():
    B=[(m,tree123(m)) for m in range(4,256)]
    inp=''.join(line(*tree(o)) for _,o in B)
    # Normalized edge ordering for reproducibility, unrestricted by endpoints except pinned zero.
    run=subprocess.run([str(BIN),'1','5000000','0','-1','0','2000000000'],input=inp,text=True,capture_output=True,check=True)
    ls=run.stdout.splitlines();assert len(ls)==len(B)
    neg=[];unknown=[];total=0;pos=[]
    for (m,o),r in zip(B,ls):
        t=r.split();total+=int(t[1]);n,E=tree(o)
        if t[0]=='SAT':
            c=certificate(n,E,list(map(int,t[3:])));verify(o,c,0,1);pos.append(n)
        elif t[0]=='EXHAUSTED':neg.append(n)
        else:unknown.append(n)
        # Every member, including each of the negative cases, is classically graceful.
        oo,g=make(m,False);verify(oo,g,max_width=1)
        _,repaired=make(m,True,True);verify(o,repaired,0,2)
        _,h=make(m,True)
        if h:verify(o,h,0,1)
    return {'n_range':[5,256],'hub_decreasing_yes':len(pos),'hub_decreasing_no':neg,
            'unknown':unknown,'states':total,'ordinary_yes':len(B),'explicit_hub_two_fronts_yes':len(B)}
if __name__=='__main__':print(json.dumps(classify(),sort_keys=True))


