import cmath
from fractions import Fraction
import json
import math
import threading
import unittest
from http.server import ThreadingHTTPServer
from urllib.request import Request, urlopen

from alpoge_example import alpoge_example
from engine import ToolError
from isp_example import isp_link
from panel import PanelHandler
from transfer import conductor_transfer


class PaperExamples(unittest.TestCase):
    def test_slot_basis_conjugacy_and_nilpotence(self):
        matrix, _ = isp_link(4)
        def apply(v):
            return [sum(complex(*matrix[k,h])*v[k] for k in range(4)) for h in range(4)]
        for slot in range(4):
            # The normalized transform of a spatial coordinate vector.
            v = [(1j)**(-k*slot)/4 for k in range(4)]
            expected = [(1j)**(-k*(slot+1))/16 if slot<3 else 0 for k in range(4)]
            self.assertEqual(apply(v), expected)
            self.assertEqual(apply(apply(apply(apply(v)))), [0]*4)

    def test_zero_input_still_has_escape_witness(self):
        r = conductor_transfer(4, [], "isp_link")
        record = r["sector_invariance"]["1"]
        self.assertEqual(record, {"invariant": False, "escape_hs_squared": "3/256",
                                  "witness": [0,1,"-1/16","0"]})
        self.assertTrue(all(c["energy"]=="0" for c in r["cells"]))
        dc = conductor_transfer(4, [[0,1,0]], "isp_link")
        self.assertEqual({c["target"]:c["energy"] for c in dc["cells"] if c["source"]==1},
                         {1:"9/64",2:"1/64",4:"1/32"})

    def test_exact_character_cycles(self):
        for n in range(1,16):
            for size in range(1,n+1):
                if n % size:
                    continue
                r = alpoge_example(n,size,n//size,-1)
                self.assertEqual(r["surviving_product_characters"],4*n//size)
                nonzero = {row["k"]:row for row in r["nonzero_unnormalized_sums"]}
                # Enumerate the actual summands' exponents. Surviving characters
                # have a single phase; every other character covers uniform cycles.
                for k in range(n):
                    exponents = [k*(r["t"]-r["s"]-u)%n for u in r["subgroup_elements"]]
                    if k not in nonzero:
                        self.assertGreater(len(set(exponents)),1)
                        self.assertEqual(set(exponents.count(j) for j in set(exponents)),
                                         {size//len(set(exponents))})
                        self.assertAlmostEqual(abs(sum(cmath.exp(2j*math.pi*j/n) for j in exponents)),0)
                        continue
                    self.assertEqual(len(set(exponents)),1)
                    phase = Fraction(exponents[0],n)
                    self.assertEqual(nonzero[k]["phase_turns_by_first_parity_bit"],
                                     [str(phase),str((phase+Fraction(1,2))%1)])

    def test_normalized_filter_and_idempotence(self):
        args = dict(N=12, operator="subgroup_average", subgroup_order=3)
        r = conductor_transfer(modes=[[k,1,-2] for k in range(12)],**args)
        output = sorted(row for c in r["cells"] for row in c["output_modes"])
        self.assertEqual(output, [[k,"1","-2"] for k in (0,3,6,9)])
        again = conductor_transfer(modes=output,**args)
        self.assertEqual(again["cells"],r["cells"])
        self.assertTrue(all(v["invariant"] for v in r["sector_invariance"].values()))

    def test_domain_errors(self):
        for f in (lambda: isp_link(8),lambda: alpoge_example(12,5),lambda: alpoge_example(12,3,1),
                  lambda: conductor_transfer(12,[],subgroup_order=3),
                  lambda: conductor_transfer(12,[],operator="subgroup_average")):
            with self.assertRaises(ToolError):
                f()

    def test_character_panel_rpc(self):
        with ThreadingHTTPServer(("127.0.0.1",0),PanelHandler) as server:
            worker=threading.Thread(target=server.handle_request,daemon=True)
            worker.start()
            request=Request(f"http://127.0.0.1:{server.server_port}/character-projection",
                            data=b'{"N":12,"subgroup_order":3,"s":4,"t":1}',
                            headers={"Content-Type":"application/json"})
            with urlopen(request,timeout=5) as response:
                self.assertEqual(json.load(response),alpoge_example(12,3,4,1))
            worker.join(timeout=5)


if __name__ == "__main__":
    unittest.main()
