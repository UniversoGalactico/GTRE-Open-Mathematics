import unittest
from algorithms.two_div import exact_score,block_two,two_div_labeling
from algorithms.trees import random_tree
from verifiers.graceful import quotas

class TwoDivWitnessTests(unittest.TestCase):
    def test_exact_weighted_score(self):
        M=[[2,0,0],[0,1,0],[0,0,0]]
        for t in range(3):
            p=exact_score(M,t)
            self.assertIsNotNone(p);self.assertEqual(sum(M[i][j] for i,j in enumerate(p)),t)
        self.assertIsNone(exact_score(M,1,{0:0}))
        with self.assertRaises(ValueError):exact_score(M,2,{0:0,1:0})
    def test_exceptional_block(self):
        H=[(2,0),(3,0),(4,0),(1,1)];A={0:0,1:0};B={0:0,2:1,3:1,4:1}
        P,Q=block_two(5,H,A,B)
        self.assertEqual(sorted(P),list(range(5)));self.assertEqual(sorted(Q),list(range(5)))
        self.assertEqual(sum(P[u]==Q[v] for u,v in H)+sum(P[i]==c for i,c in A.items())+sum(Q[i]==c for i,c in B.items()),2)
        with self.assertRaises(ValueError):block_two(5,[(0,0)],{0:0},{0:0})
    def test_tree_construction(self):
        for n in (1,2,6,7,17,42):
            e=random_tree(n,2026)
            for d in (1,2,3,5,7,n,n+1):
                f=two_div_labeling(n,e,d)
                self.assertEqual(sorted(f),list(range(n)))
                q=quotas(e,f,max(2,d));self.assertEqual(q[1],(n-1)//2);self.assertEqual(q[d-1],(n-1)//d)
        with self.assertRaises(ValueError):two_div_labeling(2,[(0,1)],0)
