"""Exact signal operators, indexing conventions, and public entry points."""
from fractions import Fraction as F
from math import gcd
from pathlib import Path
import json
import subprocess
import sys
import unittest

import numpy as np

from engine import ToolError
from mcp_server import FVLTFourierServer, SERVER_VERSION, TOOLS
from operator_symmetry import _transform, operator_symmetry


def compare(signal, operation, **args):
    return operator_symmetry("signal", signal=signal, operation=operation, **args)


class OperatorSymmetryTests(unittest.TestCase):
    def test_chirality_and_rational_scale(self):
        x = [[1,"-2/3"], [-2,"1/5"], [3,4], 0]
        mirror = compare(x,"mirror")
        self.assertEqual(mirror["before"],mirror["after"])
        self.assertEqual(_transform([(F(1),F(-2,3))],"mirror",None),[(F(-1),F(-2,3))])
        scaled = compare(x,"scale",scale="-3/2")
        for q,vals in scaled["before"].items():
            for key,value in vals.items():
                self.assertEqual(F(scaled["after"][q][key]),F(9,4)*F(value))

    def test_one_based_shift(self):
        x = [2,0,-2,0]
        shifted = compare(x,"shift",shift=1)
        self.assertEqual(shifted["before"]["4"],{"full":"2","line":"0"})
        self.assertEqual(shifted["after"]["4"],{"full":"2","line":"2"})
        for t in (-3,5):
            self.assertEqual(compare(x,"shift",shift=t)["after"],shifted["after"])
        self.assertEqual(compare(x,"shift",shift=0)["after"],shifted["before"])

    def test_tilt_from_dc(self):
        r = compare([2]*4,"tilt",tilt=1)
        self.assertEqual(r["before"]["1"],{"full":"4","line":"4"})
        self.assertEqual(r["before"]["4"],{"full":"0","line":"0"})
        self.assertEqual(r["after"],{"1":{"full":"25","line":"25"},"2":{"full":"1","line":"1"},
                                     "4":{"full":"4","line":"2"}})
        inverse = compare([2,4,6,8],"tilt",tilt=-1)
        self.assertEqual(inverse["after"],r["before"])

    def test_unit_pushforward(self):
        raw = [(F(t),F(0)) for t in range(1,8)]
        changed = _transform(raw,"unit",3)
        self.assertEqual([a for a,b in changed],[5,3,1,6,4,2,7])
        r = compare([[1,2],0,-1,4,1,-3,2],"unit",unit=-3)
        self.assertEqual(r["before"],r["after"])
        self.assertEqual(compare([3],"unit",unit=0)["after"]["1"],{"full":"9","line":"9"})

    def test_independent_complex_dft(self):
        for n in (1,2,4,6,9,12,15):
            samples = [[str(F(t-2,3)),str(F(3-t*t,5))] for t in range(1,n+1)]
            r = compare(samples,"shift",shift=2)
            seq = np.array([complex(F(a),F(b)) for a,b in samples])
            for vals,data in [(r["before"],seq),(r["after"],np.roll(seq,2))]:
                # Move address n to FFT slot 0; the first provided sample has address 1.
                bins = np.fft.fft(np.roll(data,1))/n
                power = F(0)
                for qs,record in vals.items():
                    q = int(qs)
                    sector = [z for j,z in enumerate(bins) if n//gcd(j,n)==q]
                    self.assertAlmostEqual(float(F(record["full"])),sum(abs(z)**2 for z in sector),places=9)
                    self.assertAlmostEqual(float(F(record["line"])),abs(sum(sector))**2/len(sector),places=9)
                    self.assertLessEqual(F(record["line"]),F(record["full"]))
                    power += F(record["full"])
                self.assertEqual(power,sum(F(a)**2+F(b)**2 for a,b in samples)/n)

    def test_input_budgets(self):
        for args in (dict(signal=[],operation="mirror"),dict(signal=[0]*4097,operation="mirror"),
                     dict(signal=[0]*129,operation="tilt",tilt=-1),dict(signal=[1],operation="tilt",tilt=9),
                     dict(signal=[True],operation="mirror"),dict(signal=[0.5],operation="mirror"),
                     dict(signal=[[1,2,3]],operation="mirror"),dict(signal=[1],operation="tilt",tilt=1.0),
                     dict(signal=["1/0"],operation="mirror"),dict(signal=[10**32],operation="mirror"),
                     dict(signal=[1],operation="scale",scale="1.5"),dict(signal=[1],operation="shift",shift=True)):
            with self.subTest(args=str(args)[:45]),self.assertRaises(ToolError):
                operator_symmetry("signal",**args)
        r = compare([1]*4096,"shift",shift=0)
        self.assertEqual(r["after"]["4096"]["full"],"0")

    def test_reject_ignored_fields(self):
        for mode,args in (("signal",dict(signal=[1],operation="mirror",scale=1)),
                          ("signal",dict(signal=[1],operation="scale")),
                          ("signal",dict(signal=[1,0],operation="unit",unit=2)),
                          ("signal",dict(signal=[1],operation="shift",shift=0,N=1)),
                          ("walk",dict(N=4,signal=[1])),("walk",dict(steps=4)),("unknown",{})):
            with self.subTest(mode=mode,args=args),self.assertRaises(ToolError):
                operator_symmetry(mode,**args)

    def test_public_entry_points(self):
        directory = Path(__file__).parent
        fixtures = [dict(mode="signal",signal=[2]*4,operation="tilt",tilt=1),
                    dict(mode="walk",N=4,steps=4,conductor=4,tilt=.5,s=.25)]
        invalid = dict(mode="signal",signal=[1],operation="tilt",tilt=.5)
        def request(args):
            return dict(method="tools/call",params=dict(name="OperatorSymmetry",arguments=args))
        calls = [dict(method="initialize"),dict(method="tools/list"),*(request(a) for a in fixtures),request(invalid)]
        stream = "".join(json.dumps(dict(jsonrpc="2.0",id=i,**q))+"\n" for i,q in enumerate(calls))
        server = subprocess.run([sys.executable,"-B",str(directory/"mcp_server.py")],input=stream,
                                capture_output=True,text=True,check=True)
        init,listed,*replies = [json.loads(line)["result"] for line in server.stdout.splitlines()]
        self.assertEqual(init["serverInfo"]["version"],SERVER_VERSION)
        self.assertEqual(len(listed["tools"]),len(TOOLS))
        self.assertIn("OperatorSymmetry",[t["name"] for t in listed["tools"]])
        for args,reply in zip(fixtures,replies):
            cli = subprocess.run([sys.executable,"-B",str(directory/"cli.py"),"operator_symmetry",
                                  "--json",json.dumps(args)],capture_output=True,text=True,check=True)
            self.assertFalse(reply["isError"])
            self.assertEqual(json.loads(reply["content"][0]["text"]),operator_symmetry(**args))
            self.assertEqual(reply["structuredContent"],operator_symmetry(**args))
            self.assertEqual(json.loads(cli.stdout),operator_symmetry(**args))
        self.assertTrue(replies[-1]["isError"])
        for version in ("2024-11-05","2025-03-26","2025-06-18","2025-11-25"):
            legacy = FVLTFourierServer()
            legacy.handle(dict(jsonrpc="2.0",id=0,method="initialize",params=dict(protocolVersion=version)))
            result = legacy.handle(dict(jsonrpc="2.0",id=1,**request(fixtures[0])))["result"]
            self.assertEqual("structuredContent" in result, version >= "2025-06-18")
            self.assertEqual(json.loads(result["content"][0]["text"]),operator_symmetry(**fixtures[0]))


if __name__ == "__main__":
    unittest.main()
