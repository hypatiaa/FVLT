from fractions import Fraction as F
import unittest

from engine import ToolError
from mcp_server import FVLTFourierServer
from parity_ladder import ladder_readout


class ParityLadderTests(unittest.TestCase):
    def test_all_columns(self):
        for k in (1,2,5,6,12,32,64,128):
            for even, odd in (("1/4","1/8"),("-1/8","1/4")):
                a,b=F(even),F(odd)
                for e in range(1,k+1):
                    row=ladder_readout(k,e,even,odd)
                    for parity,key in enumerate(("even_selector","odd_selector")):
                        expected={}
                        if e>=5 and e%2==parity:
                            expected[str(e-4)]=str(F(e-3,e+1))
                        if e>=6:
                            weight=(a,b)[e%2]
                            expected[str(e-5)]=str((-1)**parity*weight*F(e-4,2*(e+1)))
                        self.assertEqual(row[key],expected)
                    self.assertEqual(row["cyclic_rank"],k)
                    self.assertLessEqual(F(row["finite_error_norm_squared"]), F(row["all_cutoff_error_bound"])**2)

    def test_boundary_and_lowering_control(self):
        self.assertEqual(ladder_readout(6,6,0,"1/4")["cyclic_rank"],1)
        self.assertEqual(ladder_readout(7,7,0,"1/4")["cyclic_rank"],2)
        self.assertIsNone(ladder_readout(6,1,1,0)["even_selector"])
        self.assertEqual(ladder_readout(6,6,"1/4","1/4")["lowering_only_drop4_by_power"][2],"24/35")
        with self.assertRaises(ToolError):
            ladder_readout(6,7,1,1)

    def test_four_cycle_contrast(self):
        for e in range(125,129):
            row=ladder_readout(128,e,"1/4","1/8")
            period_two=F(row["lowering_only_drop4_by_power"][3])
            cycle=F(row["four_cycle_lowering_drop4_by_power"][3])
            limit=F(1 if e%2 else -1,32)
            self.assertLess(abs(cycle-limit),F(1,512))
            self.assertLess(abs(period_two-F(3,32)),F(1,256))
            self.assertEqual(F(row["four_cycle_tail_drop4_by_power"][3]),limit)

    def test_mcp(self):
        server=FVLTFourierServer()
        def call(method,params):
            return server.handle({"jsonrpc":"2.0","id":1,"method":method,"params":params})["result"]
        call("initialize",{"protocolVersion":"2025-06-18"})
        server.handle({"jsonrpc":"2.0","method":"notifications/initialized"})
        spec=next(t for t in call("tools/list",{})["tools"] if t["name"]=="VirasoroReadout")
        self.assertIn("parity_ladder",spec["inputSchema"]["properties"]["mode"]["enum"])
        out=call("tools/call",{"name":"VirasoroReadout","arguments":{"mode":"parity_ladder","cutoff":6}})
        self.assertFalse(out["isError"])
        self.assertEqual(out["structuredContent"]["even_selector"],{"1":"1/28","2":"3/7"})
