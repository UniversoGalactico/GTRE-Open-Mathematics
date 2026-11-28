import unittest
from algorithms.intermediate import *
from experiments.intermediate_checks import bad_cut, verify_joint, verify_transport

class IntermediateTests(unittest.TestCase):
    def test_path_splice(self):
        for a in range(1,20):
            e,f=path_splice(a,4,[(0,1),(1,2),(2,3)],[0,3,1,2],0)
            self.assertTrue(graceful(a+4,e,f))
    def test_moments(self):
        e=[(i,i+1) for i in range(7)];f=[1,7,2,6,0,5,4,3]
        self.assertEqual(moment_data(8,e,f,3),(3,[0,0,-36]))
    def test_cyclotomics(self):
        e=[(0,1),(1,2),(2,3)];f=[0,3,1,2]
        self.assertTrue(cyclotomic_test(4,e,f,3))
        with self.assertRaises(ValueError):cyclotomic_test(4,e,f,2)
    def test_bad_cut(self):self.assertEqual(bad_cut(),720)
    def test_degree_transport(self):
        s=[(0,2),(1,5),(3,4),(1,4),(0,5)];t=[(0,4),(1,2),(3,5),(1,4),(0,5)]
        self.assertLessEqual(verify_transport(6,s,t),4)
    def test_joint(self):
        for e in ([(0,1),(0,2),(1,3),(2,4),(3,5)],[(i,i+1) for i in range(5)]):verify_joint(6,e)
    def test_bfs(self):
        e=[(0,1),(0,2),(0,3),(1,4),(2,5),(3,6)]
        for root in range(7):
            f,q=bfs_rank(7,e,root);self.assertGreater(q,0);self.assertFalse(graceful(7,e,f))
    def test_matching(self):
        e=[(0,1),(1,2),(0,3),(1,4),(2,5)];m=[(0,3),(1,4),(2,5)]
        f=strong_lift(6,e,m,[0,2,1]);self.assertTrue(graceful(6,e,f))
        self.assertTrue(all(f[u]+f[v]==5 for u,v in m))

if __name__=='__main__':unittest.main()
