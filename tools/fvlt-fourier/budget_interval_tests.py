"""Independent enclosure and boundary checks for exact scale arithmetic."""
from decimal import Decimal
from fractions import Fraction as F
import unittest

from budget_interval import (IntervalDomainError, IntervalIndeterminate, IntervalInputError,
                             IntervalLimitError, evaluate, parse_interval)


class BudgetIntervalTests(unittest.TestCase):
    def test_exact_input_and_scientific_bounds(self):
        self.assertEqual(parse_interval(["-1.25e-2","3/80"]),(F(-1,80),F(3,80)))
        self.assertEqual(parse_interval("+.50E+3"),(500,500))
        self.assertEqual(parse_interval("1e250000")[0].numerator.bit_length(),830483)
        for invalid in ([1], [2,1], True, 0.5, Decimal("0.5"), "NaN", "inf", "1/0", "1_0"):
            with self.subTest(invalid=invalid),self.assertRaises(IntervalInputError):
                parse_interval(invalid)
        with self.assertRaises(IntervalLimitError):
            parse_interval("1e250001")

    def test_arithmetic_hulls_and_correlation(self):
        values = {"a":["-1/2","3/2"],"b":[-2,4],"c":"1/3"}
        self.assertEqual(evaluate(("mul","a","b","c"),values),(-1,2))
        self.assertEqual(evaluate(("add","a","c","c"),values),(F(1,6),F(13,6)))
        self.assertEqual(evaluate(("sub","a","a"),values),(-2,2))
        self.assertEqual(evaluate(("div","a","c"),values),(F(-3,2),F(9,2)))
        self.assertEqual(evaluate(("min","a","b","c"),values),(-2,F(1,3)))
        self.assertEqual(evaluate(("max","a","b","c"),values),(F(1,3),4))
        self.assertEqual(evaluate(("abs","a"),values),(0,F(3,2)))
        self.assertEqual(evaluate(("floor","a"),values),(-1,1))

    def test_integer_powers_and_exact_radicals(self):
        self.assertEqual(evaluate(("pow","x","2"),{"x":[-3,2]}),(0,9))
        self.assertEqual(evaluate(("pow","x","-3"),{"x":[-3,-2]}),(F(-1,8),F(-1,27)))
        self.assertEqual(evaluate(("pow","x","-2/3"),{"x":"27/8"}),(F(4,9),F(4,9)))
        self.assertEqual(evaluate(("pow","x","1/200"),{"x":2**1400}),(128,128))
        self.assertEqual(evaluate(("sqrt","x"),{"x":["4/9","225/16"]}),(F(2,3),F(15,4)))
        for f,x,want in (("sqrt","0",0),("log","1",0),("exp","0",1)):
            self.assertEqual(evaluate((f,x),{}),(want,want))

    def test_sqrt_enclosures_and_refinement(self):
        coarse = evaluate(("sqrt","2"),{},12)
        fine = evaluate(("sqrt","2"),{},100)
        self.assertLess(fine[0]**2,2)
        self.assertGreater(fine[1]**2,2)
        self.assertLessEqual(coarse[0],fine[0])
        self.assertLessEqual(fine[1],coarse[1])
        self.assertLess(fine[1]-fine[0],F(1,10**99))

    def test_certified_log_and_exp_against_rational_series(self):
        # log(2) = 2 sum_{k>=0} (1/3)^(2k+1)/(2k+1); the tail is at
        # most (9/8) times its first term. exp(1)'s tail is at most
        # twice its first omitted term. Both brackets are rational.
        n = 100
        log_sum = 2*sum(F(1,3**(2*k+1)*(2*k+1)) for k in range(n))
        log_tail = F(9,8)*F(2,3**(2*n+1)*(2*n+1))
        e_sum,term = F(1), F(1)
        for k in range(1,n+1):
            term /= k
            e_sum += term
        for expr, reference_lo, reference_hi in [(("log","2"),log_sum,log_sum+log_tail),
                                                   (("exp","1"),e_sum,e_sum+2*term/(n+1))]:
            lo,hi = evaluate(expr,{},50)
            self.assertLessEqual(lo, reference_lo)
            self.assertGreaterEqual(hi, reference_hi)
            self.assertLess(hi-lo,F(1,10**49))
        for x in (F(1)+F(1,10**1500), F(1)-F(1,10**1500)):
            lo,hi = evaluate(("log","x"),{"x":x})
            self.assertEqual((lo,hi),((x-1)/x,x-1))
            self.assertEqual(lo>0,x>1)
            self.assertEqual(hi>0,x>1)

    def test_general_real_power_interval(self):
        lo,hi = evaluate(("pow","x","1/3"),{"x":2})
        self.assertLess(lo**3,2)
        self.assertGreater(hi**3,2)
        self.assertEqual(evaluate(("pow","x","e"),{"x":["1/4",4],"e":["-1/2","3/2"]}),(F(1,8),8))
        self.assertEqual(evaluate(("pow","x","e"),{"x":[0,4],"e":["1/2",2]}),(0,16))

    def test_domain_and_singular_boxes(self):
        for err,expr,env in [
                (IntervalDomainError,("div","1","0"),{}),
                (IntervalIndeterminate,("div","1","x"),{"x":[-1,2]}),
                (IntervalDomainError,("sqrt","x"),{"x":[-2,-1]}),
                (IntervalIndeterminate,("sqrt","x"),{"x":[-1,2]}),
                (IntervalDomainError,("log","0"),{}),
                (IntervalIndeterminate,("log","x"),{"x":[0,1]}),
                (IntervalIndeterminate,("pow","x","-2"),{"x":[0,1]}),
                (IntervalDomainError,("pow","-1","1/2"),{})]:
            with self.subTest(expr=expr),self.assertRaises(err):
                evaluate(expr,env)

    def test_catalogue_scale_and_resource_limits(self):
        lo,hi = evaluate(("pow","x","99"),{"x":"1e2000"})
        self.assertEqual(lo,10**198000)
        self.assertEqual(hi,lo)
        for expr in (("pow","x","9999999999999"),("exp","x"),("exp",("sub","0","x"))):
            with self.subTest(expr=expr),self.assertRaises(IntervalLimitError):
                evaluate(expr,{"x":"1e2000"})
        # exp can represent very large outputs without an enormous precision setting.
        lo,hi = evaluate(("exp","5000"),{})
        self.assertGreater(lo,10**2171)
        self.assertLess(hi,10**2172)

    def test_actual_large_archimedean_margin(self):
        # Preserve a viable high-scale request through catalogue evaluation,
        # compact encoding, and the public MCP registration.
        from mcp_server import FVLTFourierServer
        args = dict(parameters=dict(x="1e2000",f="1e200000",a=1,b_p=2,E0=0),
                    constraints=["p7_10.arch_margin"])
        server = FVLTFourierServer()
        server.handle(dict(jsonrpc="2.0",id=1,method="initialize",
                           params=dict(protocolVersion="2025-06-18")))
        row = server.handle(dict(jsonrpc="2.0",id=2,method="tools/call",
                                 params=dict(name="ScaleBudgetProbe",arguments=args)))["result"]
        self.assertFalse(row["isError"])
        result = row["structuredContent"]
        self.assertEqual(result["status"],"certified")
        self.assertEqual(result["rows"][0]["status"],"holds")
        endpoints = result["rows"][0]["lhs_bounds"]
        lo,hi = (int(x["coefficient"])*F(2)**x["power_of_two"] for x in endpoints)
        self.assertLessEqual(lo,4+10**198000)
        self.assertGreaterEqual(hi,4+10**198000)

    def test_expression_guards(self):
        for expr in (("sqrt","1","2"),("max",),("mystery","0"),"unknown",False):
            with self.subTest(expr=expr),self.assertRaises(IntervalInputError):
                evaluate(expr,{})
        for prec in (0,121,12.0,True):
            with self.subTest(prec=prec),self.assertRaises(IntervalLimitError):
                evaluate("1",{},prec)
        deep = "1"
        for _ in range(66):
            deep = ("abs",deep)
        with self.assertRaises(IntervalLimitError):
            evaluate(deep,{})


if __name__ == "__main__":
    unittest.main()
