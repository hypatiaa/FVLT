"""Check the three public cancellation calls through the FVLT stdio server."""

import json
from pathlib import Path
import subprocess
import sys
import unittest


ROOT = Path(__file__).parent
TRANSPORT = {"cutoff": 259_573_633, "policy": 3, "operation": "scaled_sqrt_cutoff"}
CORE = {"mode": "saved", "cutoff": 259_573_633}
COFACTOR = {"x": 73_791_943, "mode": "fixture"}


class CancellationMCPTests(unittest.TestCase):
    def test_saved_fixtures_through_stdio(self):
        messages = [
            ("initialize", {"protocolVersion": "2025-06-18"}),
            ("tools/list", {}),
            ("tools/call", {"name": "RankShellTransport", "arguments": TRANSPORT}),
            ("tools/call", {"name": "LongCoreCharge", "arguments": CORE}),
            ("tools/call", {"name": "SignedCofactorReadout", "arguments": COFACTOR}),
        ]
        requests = "".join(
            json.dumps({"jsonrpc": "2.0", "id": i, "method": method, "params": params}) + "\n"
            for i, (method, params) in enumerate(messages)
        )
        process = subprocess.run(
            [sys.executable, "-B", str(ROOT / "mcp_server.py")],
            input=requests, text=True, capture_output=True, check=True, timeout=30,
        )
        replies = [json.loads(line)["result"] for line in process.stdout.splitlines()]
        self.assertEqual(len(replies), len(messages))
        self.assertEqual(replies[0]["serverInfo"]["version"], "0.22.0")
        tools = {spec["name"] for spec in replies[1]["tools"]}
        self.assertTrue({"RankShellTransport", "LongCoreCharge", "SignedCofactorReadout"} <= tools)
        for result in replies[2:]:
            self.assertFalse(result["isError"], result)
            self.assertEqual(json.loads(result["content"][0]["text"]), result["structuredContent"])

        transport, core, cofactor = [reply["structuredContent"] for reply in replies[2:]]
        self.assertEqual(transport["optimum"]["hall_deficiency"], 3_031)
        self.assertEqual(transport["optimum"]["absolute_unmatched"], 12_530)
        self.assertEqual(core["totals"]["fixedCoreCharge"], 3_029)
        self.assertEqual(core["savedFullGraphCharge"], 3_031)
        self.assertEqual(cofactor["V"], -2_739)
        self.assertTrue(cofactor["comparison"]["comb_centered_J_star_plus_W"]["contains_zero"])
        self.assertTrue(cofactor["comparison"]["ordinary_J_plus_W_plus_xH_over_2"]["contains_zero"])


if __name__ == "__main__":
    unittest.main()
