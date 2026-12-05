import json
import subprocess
import sys
import unittest
from pathlib import Path

from engine import ToolError
from fock_projection import fock_degreewise_projection
from mcp_server import SERVER_VERSION


def pair(x, y, a):
    return [{"labels": labels, "re": a} for labels in ([x, y], [y, x])]


A = pair(1721, 9167, 1)
B = pair(3161, 7727, 1)


def project(terms, **kwargs):
    return fock_degreewise_projection(720, 1001, terms, **kwargs)


class ProjectionTests(unittest.TestCase):
    def test_four_states(self):
        expected = dict(degree=2, left=(1, 7), right=(1, 3), ordered_tuple_count=4, re="1/2", im="0")
        for state in (A, B):
            result = project(state)
            self.assertEqual(result["projected_orbits"], [expected])
            self.assertEqual([result[k+"_squared_norm"] for k in ("input","projected","removed")], ["2","1","1"])
        fixed = project(A+B)
        self.assertEqual(fixed["projected_orbits"], [dict(expected, re="1")])
        self.assertEqual(fixed["removed_squared_norm"], "0")
        killed = project(A+pair(3161, 7727, -1))
        self.assertEqual(killed["projected_orbits"], [])
        self.assertEqual(killed["removed_squared_norm"], "4")

    def test_mixed_degrees_repeats_and_tail(self):
        result = project([{"labels": [], "re": 2}, {"labels":[1721], "re":0, "im":"1/3"},
                          {"labels":[1721]*3, "re":1}], omitted_norm="2/7")
        self.assertEqual(result["input_squared_norm"], "46/9")
        self.assertEqual(result["removed_squared_norm"], "0")
        self.assertEqual([d["degree"] for d in result["by_degree"]], [0,1,3])
        self.assertEqual(result["projected_tail_norm_upper_bound"], "2/7")
        self.assertEqual(project(A+pair(1721,9167,-1))["input_squared_norm"], "0")
        self.assertEqual(fock_degreewise_projection(1,1,[{"labels":[0],"re":1}])["projected_squared_norm"], "1")

    def test_ineligible_states(self):
        for rows in ([A[0]], [A[0],dict(A[1],re=2)], [{"labels":[2],"re":1}]):
            with self.assertRaises(ToolError):
                project(rows)
        with self.assertRaises(ToolError):
            project([],omitted_norm="-1/2")

    def test_mcp_stdio(self):
        calls = [("initialize", {}), ("tools/list", {}),
                 ("tools/call", {"name":"FockDegreewiseProjection","arguments":{"n1":720,"n2":1001,"terms":A}})]
        lines = [json.dumps(dict(jsonrpc="2.0",id=i,method=m,params=p)) for i,(m,p) in enumerate(calls)]
        server = Path(__file__).with_name("mcp_server.py")
        proc = subprocess.run([sys.executable,"-B",str(server)],input="\n".join(lines)+"\n",
                              capture_output=True,text=True,check=True)
        init, listed, called = [json.loads(line)["result"] for line in proc.stdout.splitlines()]
        self.assertEqual(init["serverInfo"]["version"], SERVER_VERSION)
        self.assertIn("FockDegreewiseProjection",[tool["name"] for tool in listed["tools"]])
        self.assertFalse(called["isError"])
        self.assertEqual(json.loads(called["content"][0]["text"])["projected_squared_norm"], "1")
