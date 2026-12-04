from fractions import Fraction as F
import unittest

from engine import ToolError
from mcp_server import FVLTFourierServer
from raised_ladder import apply, raised_readout
from virasoro_readout import virasoro_readout


class RaisedLadderTests(unittest.TestCase):
    def test_every_cutoff_and_odd_annihilator(self):
        for rho in (F(1), F(1,2)):
            for k in range(3,129):
                row=raised_readout(k,"1/4","1/8",str(rho))
                self.assertEqual(F(row["TX2_in_X_basis"]["3"]),rho/16)
                self.assertGreater(F(row["unit_square_ideal_pairing_squared"]),0)
                dark=row["odd_cutoff_witness"]
                if k%2:
                    self.assertEqual(dark["left_eigen_residual_max"],"0")
                    self.assertGreaterEqual(F(dark["last_site_mass_fraction"]),F(1,4))
                    q=list(map(F,dark["q_on_odd_X"]))
                    for j in range(1,(k+1)//2):
                        self.assertEqual(q[j]/q[j-1],-2/rho*F(2*j+2,2*j+1))
                else:
                    self.assertIsNone(dark)
                if k>=9 and k%3==0:
                    self.assertEqual(F(row["three_site_slots"]["polynomial_error_floor"]),rho**2/(1+rho**2))
                    if k%2:self.assertTrue(row["three_site_slots"]["reach_refuted_by_odd_witness"])

    def test_reciprocity_in_normalized_coordinates(self):
        for rho in (F(1),F(1,2),F(1,4)):
            for top in (6,21,42):
                weights=(F(-1,4),F(1,8))
                for i,j in ((1,3),(2,6)):
                    from_i,from_j={i:F(1)},{j:F(1)}
                    for _ in range(10):
                        from_i=apply(from_i,top,weights,rho)
                        from_j=apply(from_j,top,weights,rho)
                        self.assertEqual(j*from_i.get(j,0),rho**(j-i)*i*from_j.get(i,0))

    def test_rpc_and_invalid_input(self):
        server=FVLTFourierServer()
        server.handle({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-06-18"}})
        server.handle({"jsonrpc":"2.0","method":"notifications/initialized"})
        result=server.handle({"jsonrpc":"2.0","id":2,"method":"tools/call","params":{
            "name":"VirasoroReadout","arguments":{"mode":"raised_ladder","cutoff":21}}})["result"]
        self.assertFalse(result["isError"])
        self.assertEqual(result["structuredContent"]["parity_split_error_floor"],"1/2")
        for args in ({"raising":0},{"even":0},{"label":3},{"cutoff":129},{"odd":"1/129"}):
            with self.assertRaises(ToolError):
                virasoro_readout(mode="raised_ladder",**args)
