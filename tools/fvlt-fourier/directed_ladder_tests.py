from fractions import Fraction as F
import unittest

from directed_ladder import directed_readout, shifted_determinant, step
from engine import ToolError


def determinant(rows):
    """Independent exact row elimination, including row swaps."""
    matrix = [row.copy() for row in rows]
    result = F(1)
    for j in range(len(matrix)):
        pivot = next((r for r in range(j, len(matrix)) if matrix[r][j]), None)
        if pivot is None:
            return F(0)
        if pivot != j:
            matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
            result = -result
        result *= matrix[j][j]
        for r in range(j + 1, len(matrix)):
            factor = matrix[r][j] / matrix[j][j]
            matrix[r] = [x - factor * y for x, y in zip(matrix[r], matrix[j])]
    return result


class DirectedLadderTests(unittest.TestCase):
    def test_determinant_and_seed_rank(self):
        for top in range(6, 14):
            for gamma in (F(1), F(-1, 2)):
                for bulk in (False, True):
                    columns = []
                    krylov = []
                    state = {2: F(1)}
                    for e in range(1, top + 1):
                        image = step({e: F(1)}, top, gamma, bulk)
                        columns.append([image.get(j, F(0)) + (e == j) for j in range(1, top + 1)])
                        krylov.append([state.get(j, F(0)) for j in range(1, top + 1)])
                        state = step(state, top, gamma, bulk)
                    det = shifted_determinant(top, gamma, bulk)
                    self.assertEqual(det, determinant(columns))
                    self.assertEqual(bool(det), bool(determinant(krylov)))

    def test_remote_entries(self):
        for top in (6, 9, 21, 45):
            down, up = {top: F(1)}, {top - 2: F(1)}
            for _ in range(12):
                down = step(down, top, 1, False)
                up = step(up, top, 1, False)
                self.assertEqual((top - 2) * down.get(top - 2, 0), top * up.get(top, 0))

    def test_old_row_and_bounds(self):
        for top in (9, 21, 45, 99, 123):
            for sign in (-1, 1):
                result = directed_readout(top, sign)
                for name in ("first_slot", "bulk"):
                    self.assertEqual(F(result[name]["old_q_T_squared_X2"]), sign * F(3, 64))
                self.assertEqual(result["bulk"]["first_target_error_floor_squared"], "20/1083")
                self.assertEqual(result["first_slot"]["first_target_contractive_error_upper"], "8/19")

    def test_argument_bounds(self):
        for top, gamma in ((5, 1), (129, 1), (6, 0), (6, "1/129"), (6, "5/4")):
            with self.assertRaises(ToolError):
                directed_readout(top, gamma)
