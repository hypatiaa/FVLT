#!/usr/bin/env python3
import unittest
from itertools import combinations
from replay import *

class RouteClockTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.fs=fibres(enumerate_routes())
        cls.ts=[t for _,t in cls.fs[102321]]

    def test_hard_binary(self):
        self.assertEqual(len(self.ts),5)
        self.assertTrue(all(len({t[i] for t in self.ts})==2 for i in Q))
        self.assertFalse(exact_lower(self.ts,2))
        self.assertTrue(exact_lower(self.ts,3))
        self.assertEqual(solve(self.ts)[0],3)
        self.assertEqual(fixed(self.ts),(2,4,7))
        self.assertEqual(len({tuple(t[i] for i in (2,4,7)) for t in self.ts}),5)

    def test_hard_supports(self):
        expected=[(0,1,{4,5,6}),(1,2,{7,8,9}),(1,3,{2,3})]
        for a,b,D in expected:
            self.assertEqual({i for i in Q if self.ts[a][i]!=self.ts[b][i]},D)

    def test_previous_fixed_lower(self):
        ws=[((2,7,11,5,3,2,2,3,2,13),(5,11,2,7,3,2,2,3,2,13),{2,3}),
            ((2,2,2,3,7,5,2,3,11,13),(2,2,5,3,2,7,2,3,11,13),{4,5}),
            ((2,2,2,2,3,13,7,11,3,5),(2,2,2,2,7,11,3,13,3,5),{6,7}),
            ((2,2,2,2,3,5,3,13,7,11),(2,2,2,2,3,5,7,11,3,13),{8,9})]
        def clock(w):
            return tuple(sum(prod(w[:j]) for j in range(i)) for i in range(11))
        for a,b,D in ws:
            ta,tb=clock(a),clock(b)
            self.assertEqual(ta[-1],tb[-1]); self.assertEqual(prod(a),N); self.assertEqual(prod(b),N)
            self.assertEqual({i for i in Q if ta[i]!=tb[i]},D)
        self.assertFalse(any(all(set(J)&D for a,b,D in ws) for J in combinations(Q,3)))
        self.assertTrue(all(len({tuple(t[i] for i in (2,4,6,8)) for _,t in rs})==len(rs) for rs in self.fs.values()))

    def test_tampered_tree(self):
        d,tr=solve(self.ts)
        self.assertEqual(verify_tree(self.ts,tr),d)
        with self.assertRaises(AssertionError): verify_tree(self.ts,{'leaf':0})

    def test_abstract_adaptive_gap(self):
        # Four abstract objects: query 2 splits, query 3 resolves left,
        # query 4 resolves right. Every fixed two-query schedule fails.
        ts=[(0,0,0,0,0),(0,0,0,1,0),(0,0,1,0,0),(0,0,1,0,1)]
        self.assertEqual(solve(ts,questions=(2,3,4))[0],2)
        self.assertFalse(any(len({tuple(t[i] for i in J) for t in ts})==4 for J in combinations((2,3,4),2)))

if __name__=='__main__': unittest.main(verbosity=2)
