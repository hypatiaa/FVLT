"""Replay the v0.2 audit regressions against the initialized MCP stdio server."""

import json
import math
import os
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path


SERVER = Path(__file__).with_name("mcp_server.py")


def reject_nonfinite(token):
    raise ValueError(f"Nonfinite JSON number: {token}")


def decimal_integer(text):
    """Read exact outputs whose decimal strings exceed Python's default limit."""
    negative = text.startswith("-")
    if negative:
        text = text[1:]
    if not text or not text.isascii() or not text.isdecimal():
        raise ValueError("Expected an exact decimal integer")
    value = 0
    for i in range(0, len(text), 9):
        chunk = text[i : i + 9]
        value = value * 10 ** len(chunk) + int(chunk)
    return -value if negative else value


def exact_rational(text):
    n, sep, d = text.partition("/")
    return Fraction(decimal_integer(n), decimal_integer(d) if sep else 1)


class AuditRegressions(unittest.TestCase):
    def call_tools(self, *calls):
        requests = [
            json.dumps({
                "jsonrpc": "2.0",
                "id": 1,
                "method": "initialize",
                "params": {
                    "protocolVersion": "2025-11-25",
                    "capabilities": {},
                    "clientInfo": {"name": "audit-regression", "version": "1"},
                },
            }),
            json.dumps({"jsonrpc": "2.0", "method": "notifications/initialized"}),
        ]
        for identifier, (tool_name, arguments) in enumerate(calls, start=2):
            raw_arguments = arguments if isinstance(arguments, str) else json.dumps(arguments)
            # Verbatim JSON arguments exercise decimal tokens before binary64 conversion.
            requests.append(
                f'{{"jsonrpc":"2.0","id":{identifier},"method":"tools/call",'
                f'"params":{{"name":{json.dumps(tool_name)},"arguments":{raw_arguments}}}}}'
            )
        child = subprocess.run(
            [sys.executable, "-B", str(SERVER)],
            input="\n".join(requests) + "\n",
            capture_output=True,
            encoding="utf-8",
            env=dict(os.environ, PYTHONINTMAXSTRDIGITS="4300"),
            timeout=120,
        )
        self.assertEqual(child.returncode, 0, child.stderr)
        self.assertEqual(child.stderr, "")
        replies = [json.loads(line, parse_constant=reject_nonfinite) for line in child.stdout.splitlines()]
        self.assertEqual([reply["id"] for reply in replies], list(range(1, len(calls) + 2)))
        self.assertEqual(replies[0]["result"]["serverInfo"]["name"], "fvlt-fourier")
        return [reply["result"] for reply in replies[1:]]

    def payload(self, result, *, error=None):
        self.assertEqual(result["isError"], error is not None, str(result["content"])[:1000])
        payload = json.loads(result["content"][0]["text"], parse_constant=reject_nonfinite)
        if error is not None:
            self.assertEqual(payload["error"], error)
        return payload

    def test_comb_decimal_tokens_and_reflected_contact(self):
        results = self.call_tools(
            ("FourierComb", '{"N":3,"m":3,"s":1e-12}'),
            ("FourierComb", '{"N":3,"m":3,"s":0.33333333333300000000000001}'),
            ("FourierComb", {"N": 3, "m": 3, "s": "1/1000000000000"}),
            ("FourierComb", {"N": 3, "m": 3, "s": 1, "n6": -1}),
            ("FourierComb", {"N": 3, "m": 3, "s": 1}),
        )
        tiny, long_decimal, rational, reflected, reference = map(self.payload, results)
        self.assertEqual(tiny, rational)
        self.assertEqual(tiny["ff3_ford_circle"]["address_x"], "1/3000000000000")
        self.assertFalse(tiny["comb"]["aligned"])
        self.assertEqual(
            exact_rational(long_decimal["inputs"]["s"]), Fraction("0.33333333333300000000000001")
        )
        self.assertEqual(reference["comb"]["z1_contact_phase_a"], "2/3")
        self.assertEqual(reference["comb"]["z1_effective_phase_half_turns"], "2/3")
        self.assertEqual(reflected["comb"]["z1_contact_phase_a"], "2/3")
        self.assertEqual(reflected["comb"]["z1_effective_phase_half_turns"], "1/3")
        self.assertEqual(reflected["teeth"][0]["phase_half_turns_exact"], "1/3")
        self.assertEqual(reflected["ff3_ford_circle"], reference["ff3_ford_circle"])

    def test_overflow_and_invalid_input_are_tool_errors(self):
        calls = [
            ("FourierComb", '{"N":3,"n6":1e308,"alpha":1}'),
            ("FourierComb", '{"N":1000000000000,"alpha":100}'),
            ("RamanujanSpectrum", {"N": 3, "compute_cuts": "false"}),
            ("KashiwaraCrystal", {"N": 6, "include_all_strings": 0}),
            ("MertensPen", {"N": 5, "include_rings": 1}),
            ("MertensPen", {"N": 5, "include_franel_walk": None}),
            ("GaussPen", {"q": 5, "exact_cyclotomic_check": "true"}),
        ]
        for stream in ([0], [2], [True], ["1"], [1.5], [1, 0]):
            calls.extend([
                ("AtomCoxeterWalk", {"N": 30, "steps": 1, "custom_signs": stream}),
                ("CurvatureSpherePen", {"p": 3, "q": 3, "steps": 1, "custom_signs": stream}),
            ])
        for (name, arguments), result in zip(calls, self.call_tools(*calls)):
            with self.subTest(name=name, arguments=arguments):
                code = "OUT_OF_RANGE" if name == "FourierComb" else "INVALID_ARGUMENT"
                error = self.payload(result, error=code)
                self.assertTrue(error["message"])

    def test_spectrum_overflow_and_exact_conductors(self):
        big = 2**62
        enormous = 9 * 10**4299
        results = self.call_tools(
            ("RamanujanSpectrum", {"N": 3, "signal_values": [big, big, 1]}),
            ("RamanujanSpectrum", {"N": 2, "signal_values": [big, 0, big]}),
            ("RamanujanSpectrum", {"N": 2, "signal_values": [2**53 + 1, 2**53]}),
            ("RamanujanSpectrum", {"N": 2, "signal_values": [2, 1]}),
            ("RamanujanSpectrum", {"N": 2, "signal_values": [enormous + 1, enormous]}),
        )
        full, partial, precision, ordinary, huge = map(self.payload, results)
        self.assertEqual(full["channels"][0]["S_q"], 2 * big + 1)
        self.assertEqual(partial["channels"][0]["S_q"], 2 * big)
        self.assertFalse(partial["inputs"]["complete_period"])
        self.assertIsNone(partial["energy_summary"]["parseval_E_q_full"])
        self.assertIsNone(partial["energy_summary"]["parseval_E_q_line"])
        for spectrum in (precision, ordinary, huge):
            q2 = spectrum["channels"][1]
            self.assertEqual(q2["S_q"], -1)
            self.assertEqual(q2["E_q_line_exact"], "1/2")
            self.assertEqual(q2["E_q_full_exact"], "1/2")
            self.assertEqual(q2["E_q_full_float"], 0.5)
        q1 = huge["channels"][0]
        self.assertEqual(decimal_integer(q1["S_q"]), 2 * enormous + 1)
        self.assertEqual(exact_rational(q1["E_q_full_exact"]), Fraction((2 * enormous + 1)**2, 2))
        self.assertIsNone(q1["E_q_full_float"])

    def test_both_parseval_identities_use_their_own_normalizations(self):
        result, = self.call_tools(("RamanujanSpectrum", {"N": 3, "signal_values": [1, 2, 4]}))
        spectrum = self.payload(result)
        energy = spectrum["energy_summary"]
        full = energy["parseval_E_q_full"]
        line = energy["parseval_E_q_line"]
        self.assertTrue(full["holds_exact"])
        self.assertTrue(line["holds_exact"])
        self.assertEqual(full["total_signal_energy_sum_sq_exact"], "21")
        self.assertEqual(full["sum_E_q_full_exact"], "21")
        self.assertEqual(full["abs_diff_exact"], "0")
        self.assertEqual(line["gcd_class_projection_energy_exact"], "41/2")
        self.assertEqual(line["abs_diff_exact"], "0")
        self.assertEqual(energy["sum_E_q_line_exact"], "41/2")
        self.assertEqual(spectrum["channels"][1]["E_q_full_exact"], "14/3")
        self.assertEqual(spectrum["channels"][1]["E_q_line_exact"], "25/6")

    def test_gauss_zero_frequency_and_principal_weights(self):
        results = self.call_tools(
            ("GaussPen", {"q": 5, "a": 0}),
            ("GaussPen", {"q": 5, "a": 1}),
            ("GaussPen", {"q": 2, "weight": "dirichlet"}),
            ("GaussPen", {"q": 2, "a": 0, "weight": "dirichlet"}),
            ("GaussPen", {"q": 30, "a": 7, "weight": "principal"}),
            ("GaussPen", {"q": 49, "weight": "principal"}),
        )
        zero, unit, q2_unit, q2_zero, squarefree, squareful = map(self.payload, results)
        for result, expected in ((zero, False), (unit, True)):
            laws = result["exact_cyclotomic_laws"]
            self.assertIs(laws["E4_norm_sq_equals_q_exact"], expected)
            self.assertIs(laws["E7_quadratic_square_equals_chi_neg1_q_exact"], expected)
        self.assertAlmostEqual(zero["endpoint"]["abs_sq"], 0)
        self.assertAlmostEqual(unit["endpoint"]["abs_sq"], 5)
        for result, expected in ((q2_unit, -1), (q2_zero, 1)):
            laws = result["exact_cyclotomic_laws"]
            self.assertEqual(laws["character_index_k"], 0)
            self.assertTrue(laws["is_principal"])
            self.assertTrue(laws["E5_ramanujan_principal_exact"])
            self.assertEqual(laws["principal_value"], expected)
        for result, expected in ((squarefree, -1), (squareful, 0)):
            laws = result["exact_cyclotomic_laws"]
            self.assertEqual(laws, {"principal_endpoint_equals_mu_q": True, "mu_q": expected})

    def test_large_franel_fraction_can_be_reconstructed(self):
        order = 120
        result, = self.call_tools(("CayleyHorocycleDisk", {"franel_n": order}))
        farey = sorted(
            Fraction(a, b)
            for b in range(1, order + 1)
            for a in range(1, b + 1)
            if math.gcd(a, b) == 1
        )
        reference = sum(abs(fraction - Fraction(i, len(farey))) for i, fraction in enumerate(farey, 1))
        self.assertEqual(exact_rational(self.payload(result)["franel_landau"]["D_exact"]), reference)

    def test_full_energy_against_ramanujan_gram_sum(self):
        # Count primitive phases using the divisor identity for c_q(h).
        def mobius(n):
            for p in range(2, math.isqrt(n) + 1):
                if n % p == 0:
                    return 0 if n % (p * p) == 0 else -mobius(n // p)
            return 1 if n == 1 else -1

        calls = []
        signals = []
        for n in range(1, 25):
            signal = [(i*i + 3*i) % 9 - 4 for i in range(1, n + 1)]
            calls.append(("RamanujanSpectrum", {"N": n, "signal_values": signal}))
            signals.append(signal)
        for signal, result in zip(signals, self.call_tools(*calls)):
            n = len(signal)
            for ch in self.payload(result)["channels"]:
                q = ch["q"]
                kernel = [sum(d * mobius(q // d) for d in range(1, q + 1)
                              if q % d == 0 and h % d == 0) for h in range(q)]
                numerator = sum(a * b * kernel[(i-j) % q] for i, a in enumerate(signal)
                                for j, b in enumerate(signal))
                self.assertEqual(Fraction(ch["E_q_full_exact"]), Fraction(numerator, n), (n, q))

    def test_large_denominator_neighbors(self):
        result, = self.call_tools(("FractionLink", '{"selected":1e-18,"Q":7}'))
        neighbors = self.payload(result)["selected_info"]["farey_neighbors_det1"]
        self.assertEqual(len(neighbors), 2)
        self.assertTrue(all(row["midpoint_identity_ok"] for row in neighbors))

    def test_hosohedron_spherical_edges_and_legacy_dodecahedron(self):
        calls = []
        cases = []
        for q in (3, 4, 7, 24):
            for signs in ([1] * q, [(-1)**t for t in range(q)]):
                cases.append((q, signs))
                calls.append(("CurvatureSpherePen", {"p": 2, "q": q, "steps": q, "custom_signs": signs}))
        calls.append(("CurvatureSpherePen", {"p": 5, "q": 3, "steps": 20, "stream": "icosian"}))
        *hosohedra, dodecahedron = map(self.payload, self.call_tools(*calls))
        for (q, signs), result in zip(cases, hosohedra):
            with self.subTest(q=q, signs=signs):
                edge = 0
                visited = set()
                first_cover = -1
                for t, sign in enumerate(signs):
                    edge = (edge + (-sign if t % 2 == 0 else sign)) % q
                    visited.add(edge)
                    if len(visited) == q and first_cover < 0:
                        first_cover = t + 1
                walk = result["walk"]
                self.assertEqual(walk["solid_V"], 2)
                self.assertEqual(walk["solid_E"], q)
                self.assertEqual(walk["solid_V"] * q, 2 * walk["solid_E"])
                self.assertEqual(walk["distinct_edges_visited"], len(visited))
                self.assertEqual(walk["cover_time_all_edges"], first_cover)
        walk = dodecahedron["walk"]
        self.assertEqual((walk["solid_V"], walk["solid_E"]), (20, 30))
        self.assertTrue(walk["hamiltonian_20_cycle_ok"])

    def test_advertised_mertens_and_energy_caps(self):
        mertens, energy, ordinary = map(self.payload, self.call_tools(
            ("MertensPen", {"N": 2000}),
            ("ArithmeticFourierEnergy", {"X": 25000, "B": 1, "top_terms": 0}),
            ("ArithmeticFourierEnergy", {"X": 2, "B": 1}),
        ))
        digits = mertens["summary"]["factorial_digits"]
        self.assertEqual(digits, 5736)
        self.assertLessEqual(10**(digits - 1), math.factorial(2000))
        self.assertLess(math.factorial(2000), 10**digits)
        self.assertEqual(energy["coprime_r_count"], 25000)
        self.assertEqual(energy["top_terms"], [])
        exact_energy = exact_rational(energy["energy_exact"])
        exact_scalar = exact_rational(energy["S_B_X_exact"])
        self.assertGreater(exact_energy.denominator, 10**4300)
        self.assertGreaterEqual(exact_energy, exact_scalar**2)
        self.assertAlmostEqual(float(exact_energy), energy["energy_float"])
        self.assertEqual(exact_rational(ordinary["energy_exact"]), Fraction(1))
        self.assertEqual(exact_rational(ordinary["S_B_X_exact"]), Fraction(1, 2))


if __name__ == "__main__":
    unittest.main()
