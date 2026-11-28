import unittest
from collections import Counter
from itertools import product
from algorithms.trees import all_labeled_trees,random_tree
from algorithms.constructive import irredundant_quota,parity_labeling,root_reserve_labels,complete_root_leaves
from algorithms.cubic import construct
from verifiers.graceful import is_tree,graceful,consistent,quotas
from verifiers.ports import solve
from experiments.defect_barrier import verify
from experiments.exact_search import find
class TestCore(unittest.TestCase):
    def test_invalid(self):
        self.assertFalse(is_tree(3,[(0,1),(0,1)]));self.assertFalse(graceful(3,[(0,1),(1,2)],[0,1,2]))
        self.assertFalse(graceful(2,[(0,1)],[False,True]));self.assertTrue(graceful(1,[],[0]))
    def test_divisor(self):
        for n in range(3,45):
            for d in range(2,n):
                e,x=irredundant_quota(n,d)
                self.assertTrue(is_tree(n,e));self.assertEqual(quotas(e,x,n-1),[(n-1)//k-(k==d) for k in range(1,n)])
                self.assertFalse(graceful(n,e,x))
    def test_parity(self):
        for n in range(1,7):
            for e in all_labeled_trees(n):
                x=parity_labeling(n,e);self.assertEqual(sorted(x),list(range(n)))
                if n>=2:self.assertEqual(quotas(e,x,2)[1],(n-1)//2)
    def test_root_reserve(self):
        for n in range(1,6):
            for e in all_labeled_trees(n):
                for r in range(n):
                    x=root_reserve_labels(n,e,r);self.assertTrue(consistent(n,e,x,r))
                    a,b=complete_root_leaves(n,e,r,x,max(x));self.assertTrue(graceful(len(b),a,b))
    def test_cubic(self):
        for n in range(1,6):
            for e in all_labeled_trees(n):
                for r in range(n):
                    x=construct(n,e,r);self.assertTrue(consistent(n,e,x,r));self.assertLessEqual(max(x),160*(4*n+1)*n*n)
        for n in (8,32,100,250):
            for seed in range(6):
                e=random_tree(n,seed);r=seed%n;x=construct(n,e,r);self.assertTrue(consistent(n,e,x,r))
    def test_ports(self):
        e=[(0,1),(1,2),(2,3),(3,4)];p=[{'s':1},{'t':1},{'t':1},{'s':1},{}];m=[{}, {'t':1},{'s':1},{'s':1},{'t':1}]
        self.assertIsNone(solve(5,e,p,m))
        self.assertIsNotNone(solve(2,[(0,1)],[{'s':1},{}],[{}, {'s':1}]))
    def test_defect(self):self.assertEqual(verify()['component_size'],4)
    def test_search(self):
        status,x,count=find(4,[(0,1),(1,2),(2,3)]);self.assertEqual(status,'WITNESS');self.assertTrue(graceful(4,[(0,1),(1,2),(2,3)],x))
        self.assertEqual(find(4,[(0,1),(1,2),(2,3)],timeout=-1)[0],'UNKNOWN')
    def test_forest_partial(self):
        from algorithms.forest import supports_condition,brute_forest,check_witness
        a=[[2],[0],[1]];b=[[0],[2],[1]];s=[2]
        self.assertTrue(supports_condition(a,b,s));w=brute_forest(a,b,s);self.assertIsNotNone(w);self.assertTrue(check_witness(a,b,s,w))
        self.assertFalse(supports_condition([[2],[0]],[[0],[2]],[2]))
    def test_repeated_cut(self):
        from algorithms.cut_completion import repeated_cut
        e=[(0,1),(0,2),(0,3)];n=4
        for L in range(n+1):
            ee,x=repeated_cut(n,e,list(range(n)),L,n)
            self.assertTrue(graceful(2*n,ee,x))
    def test_involution_flow(self):
        from algorithms.involution import lift,count
        a=(0,0,1,1);b=(1,1,0,0);p=lift(a,b);self.assertEqual(count(a,b),2)
        self.assertTrue(all(p[p[i]]==i and a[p[i]]==b[i] for i in range(4)))
        self.assertIsNone(lift((0,1,2),(1,2,0)))
    def test_folded(self):
        from algorithms.folded import sharp_tree,projection,from_alpha,normal_form
        e,x=sharp_tree(8,4);self.assertTrue(graceful(13,e,x));v=from_alpha(8,[1,-1,0]);self.assertFalse(any(projection(v,8)));self.assertFalse(any(projection(v,9)));self.assertEqual(normal_form(8,v),[1,-1,0])
    def test_cut_geometry(self):
        from algorithms.cut_geometry import good_cuts,compatible,insert_batches
        e=[(0,1),(0,2),(0,3)];G=good_cuts(4,e);self.assertIn((1,1,(0,1)),G);t=((1,1,0),(2,2,3));self.assertFalse(compatible(t));ee,x=insert_batches(4,e,t,(1,1));self.assertFalse(graceful(6,ee,x))
    def test_rooted_two_stars(self):
        from algorithms.rooted_families import root_zero,family
        self.assertIsNone(root_zero(1,2));x=root_zero(1,1);self.assertTrue(graceful(5,family(1,1),x));self.assertEqual(x[0],0)
    def test_chain_labeling(self):
        from algorithms.quotient import chain_labeling
        e=[(0,1),(0,2),(2,3),(2,4),(4,5),(4,6),(6,7),(6,8)]
        for r in (0,2,8):
            for c in ((2,4,8),(3,6,12),(5,25),()):
                f=chain_labeling(9,e,r,c);self.assertEqual(f[r],8);self.assertEqual(sorted(f),list(range(9)))
                self.assertTrue(all(sum(abs(f[u]-f[v])%d==0 for u,v in e)==8//d for d in c))
    def test_two_port(self):
        from algorithms.two_ports import quotas
        self.assertEqual(quotas(5,[0,4],[1,3],1,3),{0,2})
        self.assertEqual(quotas(5,[2],[1],1,3),{0,1})
        self.assertEqual(quotas(5,[2],[4],1,3),set())
if __name__=='__main__':unittest.main()
