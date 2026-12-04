import unittest
from fractions import Fraction
from collections import Counter

from engine import ToolError
from mcp_server import TOOLS, TOOL_HANDLERS, validate_arguments


def call(name, **arguments):
    spec = next(t for t in TOOLS if t["name"] == name)
    validate_arguments(spec, arguments)
    return TOOL_HANDLERS[name](**arguments)


class SkillToolTests(unittest.TestCase):
    def test_hilbert_tails(self):
        def state(k):
            return call("VirasoroReadout", mode="hilbert_example", cutoff=k)
        self.assertEqual(state(0)["input_tail_norm_squared"], "1")
        for k in (1, 7, 64, 128):
            prev, current = state(k-1), state(k)
            weight = Fraction(3, 4**k)
            self.assertEqual(Fraction(prev["input_tail_norm_squared"]) - Fraction(current["input_tail_norm_squared"]), weight)
            self.assertEqual(Fraction(prev["output_tail_norm_squared"]) - Fraction(current["output_tail_norm_squared"]),
                             weight * (4*k + Fraction(1, 2))**2)
        with self.assertRaises(ToolError):
            call("VirasoroReadout", mode="hilbert_example", m=1)

    def test_os_draws(self):
        fixed = call("RandomPick", mode="int", low=12, high=12, rosette=True)["draws"][0]
        self.assertEqual(fixed["value"], 12)
        self.assertEqual([x["ring"] for x in fixed["rosette"]["contacts"]], [1,2,3,4,6,12])
        self.assertEqual(call("RandomPick", mode="dice", dice=3, sides=1)["draws"][0]["total"], 3)
        self.assertEqual(call("RandomPick", mode="choice", items=["one"])["draws"], ["one"])
        self.assertEqual(call("RandomPick", mode="sample", items=["one"], k=0)["draws"], [[]])
        self.assertIn(call("RandomPick", mode="coin")["draws"][0], ["heads","tails"])
        items = ["a","a","b"]
        self.assertEqual(Counter(call("RandomPick", mode="shuffle", items=items)["draws"][0]), Counter(items))
        for args in (dict(mode="choice", items=[]), dict(mode="sample", items=["one"], k=2),
                     dict(mode="dice", count=128, dice=1000), dict(mode="coin", sides=2)):
            with self.assertRaises(ToolError):
                call("RandomPick", **args)
