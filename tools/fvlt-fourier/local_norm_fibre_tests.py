"""Exact norm-fibre fixtures, including both public entry points."""
import json
import subprocess
import sys
import unittest
from fractions import Fraction as F
from itertools import product
from pathlib import Path

from engine import ToolError
from gram_pairing import gram_pairing
from local_norm_fibre import local_norm_fibre as read


class NormFibreTests(unittest.TestCase):
    def test_dyadic_tracks(self):
        def track(algebra):
            return [level["fibres"][0] for level in read(2, 3, algebra, beta=1)["levels"]]
        gaussian = track("gaussian")
        self.assertEqual([r["mass"] for r in gaussian], ["1/2","1/2","1/4"])
        self.assertEqual([r["density"] for r in gaussian], ["1","2","2"])
        self.assertTrue(all(r["regular_mass"] == "0" for r in gaussian))
        for algebra, density in [("split", "1/2"), ("unramified","3/2")]:
            rows = track(algebra)
            self.assertEqual([r["density"] for r in rows], [density]*3)
            self.assertTrue(all(r["singular_mass"] == "0" for r in rows))

    def test_odd_inert_and_scales(self):
        base = read(3, 2, "gaussian", beta=1)
        scaled = read(3, 2, "gaussian", beta=1, vector_box_mass="3/2", frequency_box_mass="2/5")
        for a,b in zip(base["levels"],scaled["levels"]):
            self.assertEqual(a["fibres"][0]["density"], "4/3")
            self.assertEqual(F(b["fibres"][0]["mass"]), F(3,2)*F(a["fibres"][0]["mass"]))
            self.assertEqual(b["fibres"][0]["density"], "4/5")
            self.assertEqual(F(b["value_cylinder_mass"])*F(b["dual_frequency_cutoff_mass"]),1)

    def test_signed_boxes_refinement_and_empty_fibre(self):
        args = dict(p=2, depth=3, test_depth=2, boxes=[
            {"centre":[0,0],"weight":"1/2"}, {"centre":[1,2],"weight":"-1/2"}])
        result = read(**args)
        self.assertEqual(result["test_integral"], "0")
        for parent, child in zip(result["levels"],result["levels"][1:]):
            for r in parent["fibres"]:
                children = [c for c in child["fibres"] if c["parent"] == r["residue"]]
                for field in ["mass", "singular_mass", "regular_mass"]:
                    self.assertEqual(F(r[field]), sum(F(c[field]) for c in children))
        self.assertEqual(read(**args,beta=3)["levels"][-1]["fibres"][0]["mass"], "0")
        self.assertEqual(read(2,2,boxes=[])["levels"][-1]["fibres"], [])

    def test_higher_rank_and_singular_gradient(self):
        result = read(2, 2, "split", diagonal=[1,-1,2])
        rows = {r["residue"]: r for r in result["levels"][-1]["fibres"]}
        counts = [[0,0] for _ in range(4)]
        for x,y,z,w,a,b in product(range(4),repeat=6):
            counts[(x*y-z*w+2*a*b)%4][int(all(v%2==0 for v in (x,y,z,w)))] += 1
        for k, (regular,singular) in enumerate(counts):
            self.assertEqual((rows[k]["regular_cells"],rows[k]["singular_cells"]), (regular,singular))

    def test_non_diagonal_gram(self):
        gram = [[3,[2,1]],[[2,-1],-1]]
        z = [[[2,1]],[[-1,3]]]
        paired = gram_pairing(gram, [[0],[0]], image=z, probes=z)["pairing_defect"][0][0]
        self.assertEqual(paired[1], "0")
        r = read(3,2,"gaussian",diagonal=[3,-1],upper_entries=[[0,1,2,1]],
                 boxes=[{"centre":[2,1,-1,3]}],test_depth=2)
        self.assertEqual(r["levels"][-1]["fibres"][0]["residue"], int(paired[0])%9)
        for alg, key in [("split", (0,1)), ("quadratic_order",(2,3))]:
            args = dict(trace=1,norm=2) if alg=="quadratic_order" else {}
            row = read(5,1,alg,diagonal=[0,0],upper_entries=[[0,1,*key]],
                       test_depth=1,boxes=[{"centre":[1,2,3,4]}],**args)
            # Independent trace from multiplication in the order w²=w-2.
            if alg=="split":
                expected = 1*1*4
            else:
                def mul(z,w):
                    x,y=z; u,v=w
                    return x*u-2*y*v,x*v+y*u+y*v
                x,y=mul(mul((3,-2),key),(3,4))
                expected=2*x+y
            self.assertEqual(row["levels"][0]["fibres"][0]["residue"],expected%5)

    def test_model_and_errors(self):
        for t,n,kind in [(0,1,"ramified"),(1,1,"unramified"),(0,-1,"split")]:
            self.assertEqual(read(2,1,"quadratic_order",trace=t,norm=n)["generic_split_type"],kind)
        for args in [dict(p=4), dict(frequency_box_mass=0),dict(norm=3),
                     dict(test_depth=1,boxes=[{"centre":[1,0]},{"centre":[3,0]}]),
                     dict(diagonal=[1,1],upper_entries=[[1,0,2,0]]),dict(depth=8,p=5)]:
            with self.assertRaises(ToolError):
                read(**({"p":2,"depth":1}|args))

    def test_stdio_and_cli(self):
        directory = Path(__file__).resolve().parent
        params = {"p":2,"depth":2,"algebra":"gaussian","beta":1}
        reqs = [("initialize",{}),("tools/list",{}),("tools/call",{"name":"LocalNormFibre","arguments":params})]
        wire = "".join(json.dumps({"jsonrpc":"2.0","id":i,"method":m,"params":p})+"\n"
                       for i,(m,p) in enumerate(reqs))
        def run(name,args,stdin=None):
            return subprocess.run([sys.executable,"-B",str(directory/name),*args],input=stdin,
                                  text=True,capture_output=True,check=True).stdout
        _,listed,called = [json.loads(line)["result"] for line in run("mcp_server.py",[],wire).splitlines()]
        spec = next(t for t in listed["tools"] if t["name"]=="LocalNormFibre")
        self.assertTrue(spec["annotations"]["readOnlyHint"])
        self.assertFalse(called["isError"])
        result = json.loads(called["content"][0]["text"])
        self.assertEqual(result,json.loads(run("cli.py",["local_norm_fibre","--json",json.dumps(params)])))
        self.assertEqual(result,read(**params))


if __name__ == "__main__":
    unittest.main()
