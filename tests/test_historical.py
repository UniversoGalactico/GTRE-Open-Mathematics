import unittest
from itertools import permutations
from algorithms.historical import graceful_count,interpolation_coefficient,alpha_splice,profile,corona,translation_criterion,degree_order,rainbow_matching,syndrome_le_one
from verifiers.graceful import graceful,consistent
from experiments.demo import demo
from contextlib import redirect_stdout
from io import StringIO

class HistoricalTests(unittest.TestCase):
    def test_counts(self):
        e=[(0,1),(1,2),(2,3)]
        self.assertEqual(graceful_count(4,e),sum(graceful(4,e,f) for f in permutations(range(4))))
        self.assertEqual(graceful_count(1,[]),1)
        self.assertEqual(interpolation_coefficient(3,[(0,1),(0,2)]),-36)
        with self.assertRaises(ValueError):graceful_count(9,[])
    def test_alpha(self):
        e,f=alpha_splice(2,[(0,1)],[0,1],2,[(0,1)],[0,1],0,0,1)
        self.assertTrue(graceful(4,e,f))
        e,f=alpha_splice(2,[(0,1)],[0,1],2,[(0,1)],[0,1],0,0,0)
        self.assertFalse(graceful(4,e,f))
    def test_corona(self):
        e=[(0,1),(1,2),(2,3)];f=[0,3,1,2];E,F=corona(4,e,f)
        self.assertTrue(graceful(8,E,F));p=profile(4,e,f)+(0,)
        self.assertEqual(profile(8,E,F),tuple(min(k,8-k)+p[(k+1)//2-1] for k in range(1,8)))
    def test_translation(self):
        e=[(1,0),(1,2),(1,3),(0,4),(4,5)];f=[0,3,4,7,8,1]
        self.assertTrue(consistent(6,e,f,0));self.assertTrue(translation_criterion(6,e,f,0,{2,3,4},-2))
        self.assertFalse(translation_criterion(6,e,f,0,{4,5},-1))
    def test_degree_order(self):
        d,e=degree_order([3,2,1,1,1]);self.assertEqual(sorted(d),[1,1,1,2,3]);self.assertTrue(graceful(5,e,list(range(5))))
        self.assertEqual(d,[sum(v in x for x in e) for v in range(5)])
    def test_matching_and_syndrome(self):
        pairs=rainbow_matching(1,6);self.assertEqual(len(pairs),5);self.assertEqual(len({sum(x) for x in pairs}),5)
        self.assertTrue(syndrome_le_one([0,2,1]));self.assertFalse(syndrome_le_one([0,0,3]))
    def test_demo(self):
        with redirect_stdout(StringIO()):n=demo()
        self.assertGreater(n,0)
