import unittest
from algorithms.forest import construct_forest,strict_hall_matching,check_witness

class ForestConstructorTests(unittest.TestCase):
    def test_surplus_and_orientation(self):
        a=[[0,0],[10**30,0],[0,2],[0,0]];b=[[1,0],[0,1],[0,0],[1,2]];s=[2,1]
        w=construct_forest(a,b,s);self.assertIsNotNone(w);self.assertTrue(check_witness(a,b,s,w))
        w=construct_forest(b,a,s);self.assertIsNotNone(w);self.assertTrue(check_witness(b,a,s,w))
    def test_tight_support_fails(self):
        # Each type alone has two neighbors; together they have only two, not three.
        a=[[1,1],[0,0],[0,0]];b=[[0,0],[1,1],[0,0]];s=[1,1]
        self.assertFalse(strict_hall_matching(a,b,s));self.assertIsNone(construct_forest(a,b,s))
    def test_zero_and_invalid(self):
        self.assertEqual(construct_forest([],[],[]),[])
        with self.assertRaises(ValueError):construct_forest([[1]],[[1]],[-1])
if __name__=='__main__':unittest.main()
