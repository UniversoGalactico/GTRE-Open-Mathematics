"""Independent brute-force gap oracle, negative certificates, and public CLI smoke test."""
import copy,itertools,json,subprocess,sys,unittest
from pathlib import Path
from graft import Invalid,assemble,fits,make,numeric,resolve,sample,singleton,spectrum,tree
HERE=Path(__file__).resolve().parent
def direct_ok(t):
    a=t["labels"];e=t["edges"]
    return (sorted(a)==list(range(len(a))) and
            sorted(abs(a[x]-a[y])for x,y in e)==list(range(1,len(a))))
def all_graceful(n):
    for starts in itertools.product(*(range(n-w)for w in range(1,n))):
        e=[[a,a+w]for w,a in enumerate(starts,1)]
        # Independent stand-alone connectivity (not union/find or tree()).
        seen={0}
        while True:
            nxt=seen|{y for x,y in e if x in seen}|{x for x,y in e if y in seen}
            if nxt==seen:break
            seen=nxt
        if len(seen)==n:yield {"labels":list(range(n)),"edges":e}

class Grafts(unittest.TestCase):
    def test_fixed_gaps(self):
        trials=0
        for n in range(1,7):
            for a in all_graceful(n):
                for r in range(1,5):
                    b=next(all_graceful(r))
                    for u in range(n):
                        good=set();spec=spectrum(a,u)
                        for v in range(r):
                            expected=[g for g in range(n+1)if direct_ok(assemble(a,b,g,u,v))]
                            self.assertEqual(fits(a,b,u,v),expected)
                            if expected:good.add(v)
                            trials+=n+1
                        if r>=2:
                            self.assertEqual(bool(good),r>=spec["ray_from"] if "ray_from" in spec else r in spec["widths"])
        self.assertGreater(trials,20000)
    def test_checked_certificates(self):
        a=sample();out=resolve(a);self.assertTrue(direct_ok(out))
        for path,value in [(("gap",),2),(("bridge",1),1),(("noncrossing",0),1),
                          (("result","labels",0),999),(("result","edges",0),[0,0]),
                          (("block","labels",0),True),(("schema",),"bad")]:
            tampered=copy.deepcopy(a);here=tampered
            for k in path[:-1]:here=here[k]
            here[path[-1]]=value
            with self.assertRaises(Invalid):resolve(tampered)
        self.assertTrue(resolve(make(singleton(),singleton(),0,0,0)))
    def test_history(self):
        obj={"schema":"researchforge.graceful.history/1","steps":[{"start":1},{"leaf":0,"at":1,"gap":0},
             {"relabel":[1,0]},{"leaf":2,"at":1,"gap":2}],
             "result":{"labels":[1,0,2],"edges":[[1,0],[1,2]]}}
        self.assertTrue(resolve(obj))
        for op in ({"relabel":[0,0]},{"relabel":[2,0]},{"relabel":[True,0]},{"leaf":0,"at":0,"gap":0}):
            bad=copy.deepcopy(obj);bad["steps"][2]=op
            with self.assertRaises(Invalid):resolve(bad)
    def test_cli(self):
        cmd=[sys.executable,str(HERE/"graft.py")]
        example=subprocess.check_output(cmd+["example"])
        q=subprocess.run(cmd+["check","-"],input=example,capture_output=True)
        self.assertEqual(q.returncode,0);self.assertEqual(json.loads(q.stdout)["vertices"],7)
        bad=subprocess.run(cmd+["check","-"],input=b'{}',capture_output=True)
        self.assertEqual(bad.returncode,2);self.assertIn(b"invalid",bad.stderr)
if __name__=="__main__":unittest.main()
