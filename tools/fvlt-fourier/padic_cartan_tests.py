"""Finite local counts, exact root valuations, and wire-level regression fixtures."""

import json
from fractions import Fraction
from pathlib import Path
import subprocess
import sys
import unittest

from engine import ToolError
from mcp_server import SERVER_VERSION, TOOLS
from padic_cartan import padic_cartan_coset_probe as probe


class PadicCartanTests(unittest.TestCase):
    def test_gaussian_group_counts(self):
        # Independently enumerated primitive hyperbolic pairs.
        for p,k,G,I,C in [(2,1,48,16,2),(2,2,768,256,8),(3,1,96,24,8),
                           (3,2,7776,1944,72),(5,1,480,80,16),(7,1,2688,336,48)]:
            with self.subTest(p=p,k=k):
                r = probe(p,k)
                self.assertEqual((r["group_order"],r["iwahori_order"],r["centralizer_order"]),(G,I,C))
                self.assertEqual(r["orbital"]["full"]["hits"],C)
                self.assertEqual(r["full_conjugacy_orbit_size"] * C,G)
                self.assertEqual(r["flag_index"] * I,G)

    def test_general_discriminants(self):
        for D,p,kind,G,I,C in [(-3,2,"inert",18,6,3),(-3,3,"ramified",108,54,6),
                                 (-7,2,"split",6,2,1),(-8,2,"ramified",48,16,2),
                                 (-11,3,"split",48,12,4),(-9239,11,"split",13200,1100,100)]:
            with self.subTest(D=D,p=p):
                r = probe(p,discriminant=D)
                self.assertEqual((r["splitting"],r["group_order"],r["iwahori_order"],
                                  r["centralizer_order"]),(kind,G,I,C))

    def test_ramified_depth_and_naive_lifts(self):
        # Stabilizing the flag modulo pi² differs from stabilizing its residue.
        self.assertEqual(probe(3,discriminant=-3,flag_depth=2)["iwahori_order"],18)
        self.assertEqual(probe(2,k=1,flag_depth=2)["flag_index"],6)
        self.assertEqual(probe(2,k=2,flag_depth=2)["flag_index"],3)
        r = probe(2,k=2,operator=[[1,0],[0,[1,2]]],target=[[1,0],[0,1]],test_depth=1)
        self.assertEqual(r["orbital"]["full"]["probability"],"1")

    def test_general_witt_flag(self):
        r = probe(3,gram=[[1,0],[0,-1]],flag=[1,1])
        basis = r["witt_basis"]
        self.assertIsNotNone(basis)
        # Direct complex arithmetic on the tiny integer representatives.
        (a,b),(c,d) = [row[1] for row in basis]
        self.assertEqual(((a-c) % 3,(b-d) % 3),(1,0))
        self.assertEqual((a*a+b*b-c*c-d*d) % 3,0)
        self.assertEqual(r["group_order"],96)
        # A residue-isotropic flag need not have zero norm at full precision.
        self.assertIsNone(probe(3,k=2,flag=[1,3])["witt_basis"])

    def test_orbital_tests_and_cosets(self):
        shear = [[1,[0,1]],[0,1]]
        r = probe(3,operator=shear,test_kind="pro_unipotent")
        self.assertEqual(r["orbital"]["full"],dict(order=96,hits=24,probability="1/4"))
        self.assertEqual(r["orbital"]["iwahori"]["probability"],"1")
        self.assertEqual(r["pro_unipotent_order"],3)
        self.assertEqual(r["pro_unipotent_share"],"1/32")
        self.assertEqual(sum(c["hits"] for c in r["flag_cosets"]),24)
        self.assertTrue(all(c["size"] == 24 for c in r["flag_cosets"]))
        # A central -1 is an isometry, in every line stabilizer, and never unipotent at 3.
        central = [[-1,0],[0,-1]]
        for test,predicted in [("iwahori","1"),("pro_unipotent","0")]:
            self.assertEqual(probe(3,operator=central,test_kind=test)["orbital"]["full"]["probability"],predicted)
        self.assertEqual(probe(3,test_kind="iwahori")["orbital"]["full"]["hits"],0)
        self.assertEqual(probe(5,operator=shear,test_kind="pro_unipotent")["orbital"]["full"]["probability"],"1/6")

    def test_split_component_and_signed_valuations(self):
        t = [[2,[2,1]],[0,2]]
        for component,prob in [(0,"0"),(1,"1")]:
            r = probe(5,operator=t,target=[[2,0],[0,2]],split_component=component,
                      exponents=[1,0],root=[1,0],coefficient=[2,1])
            a = r["cartan"]
            self.assertEqual(r["orbital"]["full"]["probability"],prob)
            self.assertEqual(a["valuation_before"],{"w=2 mod 5":0,"w=3 mod 5":1})
            self.assertEqual(a["valuation_after"],{"w=2 mod 5":-1,"w=3 mod 5":0})
            self.assertEqual(a["transformed_coefficient"],["2/5","1/5"])
            self.assertFalse(a["has_positive_output_precision"])

    def test_ramified_and_inert_cartan(self):
        c = probe(2,exponents=[1,0],root=[1,0])["cartan"]
        self.assertEqual(c["transformed_coefficient"],["1/2","-1/2"])
        self.assertEqual(c["valuation_after"],{"ramified":-1})
        self.assertEqual(c["output_absolute_precision"],1)
        c = probe(3,discriminant=-3,exponents=[2,0],root=[1,0],coefficient=[0,"1/3"])["cartan"]
        self.assertEqual((c["valuation_before"]["ramified"],c["valuation_after"]["ramified"]),(-2,-4))
        c = probe(3,exponents=[3,-1],root=[1,0],coefficient="1/3")["cartan"]
        self.assertEqual((c["valuation_before"]["inert"],c["valuation_after"]["inert"]),(-1,-5))
        self.assertEqual(c["output_absolute_precision"],-3)
        c = probe(3,coefficient=0)["cartan"]
        self.assertTrue(c["zero_has_infinite_valuation"])
        self.assertIsNone(c["valuation_after"]["inert"])

    def test_split_gl_dispatch_and_counts(self):
        gl = probe(11,mode="split_gl",exponents=[1,0],depth=1)
        self.assertEqual(gl["quotient_counts"],dict(compact_group=13200,iwahori=1100,pro_unipotent_iwahori=11))
        self.assertEqual(gl["iwahori_double_coset_right_cosets"],11)
        self.assertEqual(Fraction(gl["volumes"]["iwahori"]),Fraction(1,12))

    def test_invalid_inputs(self):
        for args in (dict(p=4),dict(p=3,k=3),dict(p=2,discriminant=-12),
                     dict(p=2,discriminant=-20,gram=[[0,0],[0,1]]),
                     dict(p=3,gram=[[0,1],[2,0]]),dict(p=3,flag=[0,0]),
                     dict(p=3,flag=[1,1]),dict(p=3,operator=[[0.5,0],[0,1]]),
                     dict(p=3,flag_depth=2),dict(p=3,split_component=0),
                     dict(p=3,test_kind="iwahori",target=[[1,0],[0,1]]),
                     dict(p=2,coefficient="1/0"),dict(p=2,root=[0,0]),dict(p=3,depth=2),dict(p=5,exponents=[0,1]),
                     dict(p=5,mode="split_gl",discriminant=-7)):
            with self.subTest(args=args),self.assertRaises(ToolError):
                probe(**args)

    def test_cli_and_mcp(self):
        directory = Path(__file__).parent
        def request(args):
            return {"method":"tools/call","params":{"name":"PadicCartanCosetProbe","arguments":args}}
        fixtures = [dict(p=3),dict(p=2,mode="split_gl",exponents=[1,0],depth=2)]
        calls = [dict(method="initialize"),dict(method="tools/list"),*(request(a) for a in fixtures),request({"p":4})]
        stream = "".join(json.dumps(dict(jsonrpc="2.0",id=i,**q))+"\n" for i,q in enumerate(calls))
        proc = subprocess.run([sys.executable,"-B",str(directory/"mcp_server.py")],input=stream,
                              capture_output=True,text=True,check=True)
        init,listed,*replies = [json.loads(line)["result"] for line in proc.stdout.splitlines()]
        self.assertEqual(init["serverInfo"]["version"],SERVER_VERSION)
        self.assertEqual(len(listed["tools"]),len(TOOLS))
        self.assertIn("PadicCartanCosetProbe",[t["name"] for t in listed["tools"]])
        for args,reply in zip(fixtures,replies):
            cli = subprocess.run([sys.executable,"-B",str(directory/"cli.py"),"padic_cartan_coset_probe",
                                  "--json",json.dumps(args)],capture_output=True,text=True,check=True)
            self.assertFalse(reply["isError"])
            self.assertEqual(json.loads(reply["content"][0]["text"]),probe(**args))
            self.assertEqual(json.loads(cli.stdout),probe(**args))
        self.assertTrue(replies[-1]["isError"])


if __name__ == "__main__":
    unittest.main()
