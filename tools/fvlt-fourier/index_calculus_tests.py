import cmath
import math
import unittest
from fractions import Fraction
from itertools import product

from engine import ToolError
from index_tool import index_calculus as inspect
from index_calculus import solve_component


class IndexCalculusTests(unittest.TestCase):
    def test_720_and_wheel_path(self):
        r=inspect(compare=[[2,1,0],[3,2,1]])
        self.assertEqual(r["calibration"]["seat_steps"],{2:1,3:5,5:22})
        self.assertEqual(r["comparison"]["signed_wheel_advance"],28)
        by_id={p["index"]:int(p["value"]) for p in r["points"]}
        bins=r["residue_fibres"]["fibres"]
        pairs=[sorted(by_id[i] for i in b["members"]) for b in bins if b["count"]>1]
        self.assertEqual(len(bins),21)
        self.assertEqual(sorted(pairs),sorted([[d,30*d] for d in (1,2,3,4,6,8,12,24)] + [[16,45]]))
        self.assertEqual(r["residue_fibres"]["absolute_net_bound"],6)
        for eq in r["calibration"]["relations"]:
            x=math.prod(q**e for q,e in zip(r["calibration"]["factor_base"],eq["coefficients"]))
            self.assertEqual(x,pow(2,eq["exponent"],29))

    def test_modular_solver_needs_different_rows_for_two_and_three(self):
        rows=[([2],4,0),([3],0,0)]
        self.assertEqual(solve_component(rows,1,2,1)[2],[0])
        self.assertEqual(solve_component(rows,1,3,1)[2],[2])
        self.assertIsNone(solve_component(rows[:1],1,2,1)[2])

    def test_other_atoms_and_nonunits(self):
        for n,p in product((1,5,16,27,77,510510),(2,5,7,13,31)):
            r=inspect(N=n,p=p)
            for point in r["points"]:
                d=int(point["value"])
                self.assertEqual(point["residue"],d%p)
                if d%p:
                    self.assertEqual(pow(r["generator"],point["wheel_position"],p),d%p)
                else:
                    self.assertIsNone(point["wheel_position"])

    def test_short_relation_search(self):
        r=inspect(relation_steps=2)
        self.assertEqual(r["calibration"]["status"],"insufficient_relations")
        self.assertEqual(r["residue_fibres"]["signed_total"],0)
        self.assertTrue(all(p["wheel_position"] is None for p in r["points"]))

    def test_large_prime_certificate(self):
        q=str(2**61-1)
        cert={"witness":37,"factors":[[2,1],[3,2],[5,2],[7,1],[11,1],[13,1],
                                     [31,1],[41,1],[61,1],[151,1],[331,1],[1321,1]]}
        result=inspect(factors=[[q,2]],prime_certificates={q:cert})
        self.assertEqual(result["points"][2]["value"],str(int(q)**2))
        cert["witness"]=4
        with self.assertRaises(ToolError):
            inspect(factors=[[q,2]],prime_certificates={q:cert})

    def test_large_factored_atom_and_paging(self):
        r=inspect(factors=[[5,1000000],[3,1000]],start="1000000",limit=2)
        self.assertEqual([p["address"] for p in r["points"]],[[1000000,0],[0,1]])
        self.assertEqual(r["points"][0]["value"],None)
        self.assertFalse(r["whole_atom"])

    def test_hopf_common_phase_and_squeeze_corner(self):
        s=[dict(label=str(i),u=u,v=v,weight=w) for i,(u,v,w) in
           enumerate([(0,0,1),("1/2","1/2",-1),("1/2",0,1),(0,"1/2",-1)])]
        r=inspect(mode="lift",samples=s)["projections"]
        self.assertEqual([len(r[k]["fibres"]) for k in ("S3","hopf_S2","squeezed_pair_S2")],[4,2,2])
        self.assertEqual(r["hopf_S2"]["absolute_net_bound"],0)
        for p in s:p["height"]=1
        pole=inspect(mode="lift",samples=s)["projections"]
        self.assertEqual(len(pole["S3"]["fibres"]),2)
        self.assertEqual(len(pole["hopf_S2"]["fibres"]),1)

    def test_sphere_latitude_reflection_and_poles(self):
        pts=[(0,"1/6"),("1/2","1/3"),("1/8","1/4"),("3/8","1/4")]
        r=inspect(mode="lift",samples=[dict(label=str(i),u=u,v=v) for i,(u,v) in enumerate(pts)])
        self.assertEqual([b["members"] for b in r["projections"]["squeezed_pair_S2"]["fibres"]],
                         [["0","1"],["2","3"]])

    def test_viewer_export_pi_units_and_negative_offset(self):
        export={"schema":"fv-comb-hopf-lift/0.3","rho":"1.7","teeth":[
            {"c":"-1","carrier":"1/3","offset":"-1/3"},{"c":"1","carrier":"-2/3","offset":"2/3"}]}
        r=inspect(mode="lift",lift_export=export)["projections"]
        self.assertEqual(r["hopf_S2"]["fibres"][0]["key"][1],"1/3")
        self.assertEqual(len(r["hopf_S2"]["fibres"]),1)

    def test_atom_lift_is_independent_of_modulus(self):
        args=dict(factors=[[2,1],[3,1]],phase_steps=[["1/4","1/4"],[0,"1/2"]])
        a=inspect(p=5,**args)["projections"]
        self.assertEqual(a,inspect(p=7,**args)["projections"])
        self.assertEqual(len(a["hopf_S2"]["fibres"]),2)

    def test_mertens_primitive_ring_and_fibre_bound(self):
        for x in (0,1,2,12,50):
            r=inspect(mode="mertens",X=x,p=7)
            sums={a:0 for a in range(7)}
            for n in range(1,x+1):
                val=sum(cmath.exp(2j*math.pi*k/n) for k in range(1,n+1) if math.gcd(k,n)==1)
                self.assertLess(abs(val-round(val.real)),1e-9)
                sums[n%7]+=round(val.real)
            self.assertEqual(r["M"],sum(sums.values()))
            self.assertEqual(r["residue_fibres"]["absolute_net_bound"],sum(map(abs,sums.values())))

    def test_declared_projection_and_invalid_inputs(self):
        s=[dict(label="a",key="same",weight=3),dict(label="b",key="same",weight=-2)]
        self.assertEqual(inspect(mode="fibres",samples=s)["projection"]["signed_total"],1)
        for args in [dict(p=9),dict(p=7,generator=2),dict(factors=[[4,2]]),
                     dict(N=9,compare=[[0],[3]]),dict(mode="lift",samples=[dict(label="a",u=0,v=0,height=2)])]:
            with self.assertRaises(ToolError):
                inspect(**args)

    def test_rational_spinors(self):
        pts=[dict(label=k,z1=z,z2=z) for k,z in
             (("a",[3,4]),("b",[-4,3]),("c",["3/5","4/5"]))]
        proj=inspect(mode="lift",spinors=pts)["projections"]
        self.assertEqual(len(proj["S3"]["fibres"]),2)
        self.assertEqual(proj["hopf_S2"]["fibres"][0]["key"],("1","0","0"))
        self.assertEqual(len(proj["hopf_S2"]["fibres"]),1)

    def test_harmonic_convolution(self):
        for x in (0,3,29,200):
            row=inspect(mode="mertens",X=x,harmonic=True)["harmonic_remainder"]
            direct=sum(Fraction(math.prod(1-q for q in range(2,n+1) if n%q==0
                           and all(q%d for d in range(2,math.isqrt(q)+1))),n) for n in range(1,x+1))
            self.assertEqual(Fraction(row["signed_total"]),direct)
            self.assertTrue(abs(direct)<=Fraction(row["absolute_net_bound"]))

    def test_dual_product_and_cutoff(self):
        r=inspect(mode="dual",X=720)
        self.assertEqual(r["divisor_counts"],[30,8,240])
        self.assertEqual(r["product_measure"]["absolute_net_bound"],36)
        self.assertEqual(r["cutoff_divisor_measure"]["signed_total"],-4)
        self.assertEqual(r["fourier"]["product"]["modes"][0]["k"],1721)
        self.assertEqual(r["fourier"]["additive"]["top_energy"],"0")
        for a,b,p in ((1,1,2),(1,8,2),(5,9,3),(16,21,7)):
            t=inspect(mode="dual",n1=a,n2=b,p=p)
            self.assertTrue(t["convolution_verified"])
        with self.assertRaises(ToolError):
            inspect(mode="dual",n1=6,n2=9)


if __name__=="__main__":
    unittest.main()
