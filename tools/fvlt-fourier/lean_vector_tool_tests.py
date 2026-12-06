import unittest

from engine import ToolError
from lean_vector_core.expr_vector_codec import Expr, Name, encode_expr_v2
from lean_vector_tool import lean_vector_translator
from mcp_server import FVLTFourierServer


class LeanVectorToolTests(unittest.TestCase):
    def test_est_and_ste_from_dice(self):
        name = "FVLT.DiceExactV1.fair_pick_exact"
        for register in ("est", "ste"):
            with self.subTest(register=register):
                r = lean_vector_translator("translate", "dice", name, register=register)
                row = r["theorems"][0]
                self.assertIn("model probability", row["statement"])
                self.assertIn("`1 / (M : Rat)`", row["statement"])
                self.assertEqual(row["conditions"], ["`0` is less than `n`",
                                                      "`n` is less than or equal to `M`"])
                self.assertTrue(row["kernel_receipt"]["kernelRechecked"])
                self.assertEqual("\n" in row["statement"], register == "ste")
        equiv = lean_vector_translator("translate", "dice", "FVLT.DiceExactV1.rule30_even_share_half_iff",
                                      register="ste")["theorems"][0]["statement"]
        self.assertIn("conditions are equivalent", equiv)
        self.assertIn("indices congruent to 31 modulo 32", equiv)

    def test_export_then_translate_a_library_batch_without_claiming_replay(self):
        names = ["Nat.add_comm", "Nat.add_zero"]
        batch = [lean_vector_translator("export_packet", "init", n)["packet"] for n in names]
        batch[0]["kernel_receipt"] = {"kernelRechecked": True}
        results = lean_vector_translator("translate", packets=batch)["theorems"]
        self.assertEqual([r["name"] for r in results], names)
        self.assertTrue(all(r["kernel_receipt"] is None for r in results))
        self.assertIn("`n + m` equals `m + n`", results[0]["statement"])

    def test_canonical_and_false_prose_through_mcp(self):
        server = FVLTFourierServer()
        server.handle({"jsonrpc": "2.0", "id": 1, "method": "initialize",
                       "params": {"protocolVersion": "2025-06-18"}})
        server.handle({"jsonrpc": "2.0", "method": "notifications/initialized"})

        def call(**kwargs):
            result = server.handle({"jsonrpc": "2.0", "id": 2, "method": "tools/call",
                                    "params": {"name": "LeanVectorTranslator", "arguments": kwargs}})["result"]
            self.assertFalse(result["isError"], result)
            return result["structuredContent"]

        targets = {"FVLT.DiceExactV1.fair_pick_exact":
                   "The picker assigns probability 2/M to every face. [S1] [S2]",
                   "FVLT.DiceExactV1.rule30_even_share_half_iff":
                   "Rule 30's center column has been proved to have density one half. [S1]"}
        for name, false in targets.items():
            args = {"corpus": "dice", "theorem": name}
            canonical = call(operation="translate", output="canonical", **args)["theorems"][0]["walkthrough"]
            self.assertEqual(call(operation="audit", exposition=canonical, **args)["verdict"], "GROUNDED_PASS")
            self.assertEqual(call(operation="audit", exposition=false, **args)["verdict"], "REVIEW_REQUIRED")

    def test_rejects_compact_input_that_expands_beyond_the_budget(self):
        record = lean_vector_translator("export_packet", "init", "Nat.add_comm")["packet"].copy()
        tree = Expr("const", (Name("str", Name("anonymous"), "Nat"), ()))
        for _ in range(15):
            tree = Expr("app", (tree, tree))
        record["value"] = list(map(str, encode_expr_v2(tree)))
        with self.assertRaisesRegex(ToolError, "expands beyond"):
            lean_vector_translator("translate", packets=[record])


if __name__ == "__main__":
    unittest.main()
