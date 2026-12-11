import copy
from itertools import combinations
import unittest

from engine import ToolError
from long_core_charge import (
    Shell, _band, _edge, _matching, _near, long_core_charge,
)


class LongCoreChargeTests(unittest.TestCase):
    def test_pinned_saved_ledgers(self):
        for cutoff, fixed, full in (
                (250000001, 2429, 2433),
                (258284003, 2724, 2729),
                (259573633, 3029, 3031),
                (260000000, 2804, 2806),
                (275000000, 2642, 2652),
                (350000000, 2975, 2981),
                (450000000, 2258, 2264),
                (500000000, 1813, 1824)):
            with self.subTest(cutoff=cutoff):
                out = long_core_charge(cutoff=cutoff)
                self.assertEqual(out["totals"]["fixedCoreCharge"], fixed)
                self.assertEqual(out["savedFullGraphCharge"], full)
        tight = long_core_charge()["totals"]
        self.assertEqual([tight[key] for key in (
            "signedCore", "lowRankHalo", "highCorrection", "leftCollar", "rightCollar",
        )], [6430, 3335, -93, 17, 10])

    def test_fresh_scan_reproduces_scout(self):
        out = long_core_charge(mode="search", cutoff=1_000_000)
        self.assertEqual(out["bestJoint"], {
            "charge": 72, "startProduct": "858011311517", "endProduct": "985066175021",
            "lowPositivesInside": 2577, "lowNeighbors": 2508, "leftCollar": 1, "rightCollar": 2,
        })
        self.assertEqual(out["bestCore"]["charge"], 69)
        self.assertEqual([out[k] for k in (
            "eligibleCloses", "jointPositiveCloses", "corePositiveCloses", "collarSignChanges",
        )], [15039, 2012, 1707, 305])
        core = {k: out["bestJoint"][k] for k in ("startProduct", "endProduct")}
        checked = long_core_charge(mode="check", cutoff=1_000_000, cores=[core])
        self.assertEqual(checked["totals"]["fixedCoreCharge"], 80)

    def test_band_global_pairing_and_boundary(self):
        def factors(n):
            unique = set()
            d = 2
            while d * d <= n:
                if n % d == 0:
                    n //= d
                    if n % d == 0:
                        return None
                    unique.add(d)
                d += 1
            if n > 1:
                unique.add(n)
            return unique

        cutoff = 676
        support = [(q, factors(q)) for q in range(1, cutoff + 1) if q % 6 in (1, 5)]
        support = [(q, group) for q, group in support if group is not None]
        expected = [[], []]
        for (q, first), (r, second) in zip(support[::2], support[1::2]):
            if q > cutoff // 2 and len(first) % 2 == len(second) % 2:
                expected[len(first) % 2].append(Shell(q, r, q * r, len(first ^ second)))
        p, n, boundary = _band(cutoff)
        self.assertEqual([p, n], expected)
        signed_band = sum((-1)**len(group) for q, group in support if q > cutoff // 2)
        self.assertEqual(signed_band, 2 * (len(p) - len(n)) + boundary)

    def test_exact_radius_and_high_matching_dual(self):
        self.assertTrue(_near(100, 144, 4_000_000))
        self.assertFalse(_near(100, 145, 4_000_000))
        pos = [Shell(i, i + 1, i**2, 8 if i % 2 else 10) for i in (10, 11, 13, 17, 21)]
        neg = [Shell(i, i + 1, i**2, 10 if i % 2 else 8) for i in (11, 14, 17)]
        radius = 1_000_000
        matching, selected, neighbors = _matching(pos, neg, radius)
        direct = lambda group: {n for n in neg if any(_edge(p, n, radius) for p in group)}
        optimum = max(len(group) - len(direct(group)) for k in range(len(pos) + 1)
                      for group in combinations(pos, k))
        self.assertEqual(set(neighbors), direct(selected))
        self.assertEqual(optimum, len(selected) - len(neighbors))
        self.assertEqual(optimum, len(pos) - len(matching))
        self.assertTrue(all(_edge(p, n, radius) for p, n in matching))

    def test_caller_certificate_and_rejections(self):
        cutoff = 2000
        cores = [{"startProduct": "1454435", "endProduct": "1830605"}]
        witness = long_core_charge(mode="check", cutoff=cutoff, cores=cores, includeCertificate=True)
        cert = witness["certificate"]
        self.assertEqual(witness["totals"]["fixedCoreCharge"], 0)
        self.assertEqual(len(cert["cores"][0]["neighbors"]), 7)
        outcome = long_core_charge(mode="check", cutoff=cutoff, cores=cores, certificate=cert)
        self.assertEqual(outcome["suppliedCertificateCheck"], "passed")
        for replacement in ([1223, 1229, 4], [1427, 1429, 2]):
            forged = copy.deepcopy(cert)
            forged["cores"][0]["neighbors"][0] = replacement
            with self.assertRaises(ToolError):
                long_core_charge(mode="check", cutoff=cutoff, cores=cores, certificate=forged)
        with self.assertRaises(ToolError):
            long_core_charge(mode="check", cutoff=cutoff, cores=cores * 2)
        with self.assertRaises(ToolError):
            long_core_charge(mode="check", cutoff=cutoff, cores=[
                {"startProduct": "1", "endProduct": "1830605"},
            ])

    def test_overlapping_cores_count_shared_neighbors_once(self):
        cases = [
            (3000, [
                {"startProduct": "3017165", "endProduct": "4915085"},
                {"startProduct": "5377757", "endProduct": "6594623"},
            ], -1, -2, 1, 1, [2267, 2269, 2]),
            (50000, [
                {"startProduct": "1833209855", "endProduct": "2098556099"},
                {"startProduct": "2104423867", "endProduct": "2373053795"},
            ], 20, 8, 12, 12, [45655, 45659, 4]),
        ]
        for cutoff, cores, joint_charge, individual_sum, shared, excess, example in cases:
            with self.subTest(cutoff=cutoff):
                out = long_core_charge(mode="check", cutoff=cutoff, cores=cores)
                self.assertEqual(out["neighborOverlapCheck"], "shared_counted_once")
                self.assertEqual(out["sharedNeighborCount"], shared)
                self.assertIn(example, out["sharedNeighborExamples"])
                joint = out["joint"]
                self.assertEqual(joint["fixedCoreCharge"], joint_charge)
                self.assertEqual(joint["sumIndividualCharge"], individual_sum)
                self.assertEqual(joint["neighborOverlapExcess"], excess)
                self.assertEqual(joint["selectedOverlapExcess"], 0)
                self.assertEqual(joint["bound"], joint_charge)
                self.assertEqual(joint["boundSlack"], 0)
                self.assertEqual(joint["boundCheck"], "passed")
                self.assertEqual(joint["fixedCoreCharge"],
                                 joint["sumIndividualCharge"] + joint["neighborOverlapExcess"])
                for row in out["cores"]:
                    self.assertEqual(row["sharedNeighborCount"], shared)

    def test_nested_overlap_uses_selected_overlap_slack(self):
        out = long_core_charge(mode="check", cutoff=3000, cores=[
            {"startProduct": "3017165", "endProduct": "5377757"},
            {"startProduct": "4915085", "endProduct": "6594623"},
        ])
        joint = out["joint"]
        self.assertEqual(joint["selectedOverlapExcess"], 2)
        self.assertEqual(joint["boundSlack"], 2)
        self.assertEqual(joint["boundCheck"], "passed")
        self.assertLessEqual(joint["fixedCoreCharge"], joint["bound"])
        witness = long_core_charge(mode="check", cutoff=3000, cores=[
            {"startProduct": "3017165", "endProduct": "4915085"},
            {"startProduct": "5377757", "endProduct": "6594623"},
        ], includeCertificate=True)
        replay = long_core_charge(mode="check", cutoff=3000, cores=[
            {"startProduct": "3017165", "endProduct": "4915085"},
            {"startProduct": "5377757", "endProduct": "6594623"},
        ], certificate=witness["certificate"])
        self.assertEqual(replay["suppliedCertificateCheck"], "passed")


if __name__ == "__main__":
    unittest.main()
