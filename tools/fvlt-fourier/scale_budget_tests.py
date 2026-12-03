"""Replay the shared scalar assignment and distinguish partial/uncertain evidence."""
import unittest
from fractions import Fraction

from engine import ToolError
from scale_budget import _bounds, scale_budget_probe


def scalar_example():
    """Synthetic scalar observations, including zero signed remainders."""
    parameters = dict(
        y="1e500", X0="1e500", eps="99/10000", beta="3/4", H0=1,
        b_p="1e50000", x1=100, m="1e250", u=1, v=1, f=3840,
        q0=18480, d0=9239, d=9239, N=11, p=3, AP_exponent=3000, C_remainder=1,
        D=1, n_d=1, d_X=1, dimS=1, dimF=1, dimU=1, preimage_dim=1, card_t=1,
        projected_hs_sq=1, mean_mixed_hs_sq=1, compressed_energy=1,
        prime_charge=0, clearing_det_val=0, sum_charge_logp=0, e_p=0, g_p=0,
        local_det_val=0, tuple_det_val=0, local_gauge=1, sum_elogp=0, sum_glogp=0,
        sum_floorlogp=0, sum_logp=0, c_B=1, unscaled_norm_sq=1, marked_norm_sq=1,
        marked_index=0, gram_det=1, short_norm_sq=1, gamma_abs=1,
        cleared_gauge_kappa=1, cleared_gauge_conjugate_kappa=1,
        A=0, c=0, delta=0, j_gamma=0, j_Z=0,
        R=0, R_q0_floor_y=0, R_q0_x=0, R_q0_x1=0, R_q0_y=0, R_1_x1=0, S_q0_x=0,
    )
    return {"parameters": parameters, "derive": ["B","a","E0","L","I0","x","b_short","s","phi"]}


class ScaleBudgetTests(unittest.TestCase):
    def test_full_shared_example(self):
        r = scale_budget_probe(**scalar_example())
        self.assertEqual(r["status"], "certified", [row["id"] for row in r["rows"] if row["status"] != "holds"])
        self.assertTrue(all(row["status"] == "holds" for row in r["rows"]))
        self.assertEqual(len(r["scope"]), 12)

    def test_one_parameter_breaks_same_tuple(self):
        args = scalar_example()
        args["parameters"]["m"] = "1e249"
        r = scale_budget_probe(**args, constraints=["pillar3.hm_le","p7_10.arch_margin"])
        self.assertEqual(r["status"],"excluded")
        self.assertEqual([row["status"] for row in r["rows"]],["fails","holds"])

    def test_powers_of_ten_at_both_budget_boundaries(self):
        args = scalar_example()
        for k, states in [(48976, ["fails", "holds"]), (48977, ["holds", "holds"]),
                          (77413, ["holds", "holds"]), (77414, ["holds", "fails"])]:
            args["parameters"]["b_p"] = f"1e{k}"
            rows = scale_budget_probe(**args, constraints=["p7_10.arch_margin", "pillar3.hB_le"])["rows"]
            self.assertEqual([row["status"] for row in rows], states)

    def test_common_log_elimination_without_bp(self):
        bound = 2**1200
        for y,status in [(bound-1,"excluded"), (bound,"certified"), ([bound-1,bound],"undetermined")]:
            r = scale_budget_probe({"y":y,"eps":"1/200"},["coupled.log_floor"],precision=120)
            self.assertEqual(r["status"],status)
        r = scale_budget_probe({"y":16,"eps":"1/200"},["pillar1.hlog_bp","pillar3.hB_le"])
        self.assertEqual(r["status"],"excluded")
        self.assertEqual(r["counts"],{"missing":2,"fails":1})

    def test_domain_and_shared_definitions(self):
        r = scale_budget_probe({"b_p":[2,3]},["scale.B"],derive=["B"])
        self.assertEqual(r["status"],"certified")
        self.assertEqual(scale_budget_probe({"b_p":0},["scale.B"],derive=["B"])["status"],"undetermined")
        self.assertEqual(scale_budget_probe({"b_p":[0,2]},["scale.B"],derive=["B"])["rows"][0]["status"],"undetermined")
        self.assertEqual(scale_budget_probe({},["pillar3.hm_le"])["status"],"incomplete")
        for args in [dict(parameters={"mispelled":1}),dict(parameters={},constraints=[]),
                     dict(parameters={"B":3},derive=["B"]),dict(parameters={},derive=["phi"]),
                     dict(parameters={},constraints=["absent"])]:
            with self.assertRaises(ToolError):
                scale_budget_probe(**args)

    def test_compressed_bounds_round_outward(self):
        for sign in (-1,1):
            for exact in (Fraction(sign*10**13000,7),Fraction(sign*3,10**40000)):
                lo,hi = _bounds((exact,exact))
                values = [Fraction(z["coefficient"])*Fraction(2)**z["power_of_two"] for z in (lo,hi)]
                self.assertLessEqual(values[0],exact)
                self.assertLessEqual(exact,values[1])


if __name__ == "__main__":
    unittest.main()
