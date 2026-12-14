"""One-way FVLT two-step lowering on all energies or just the first triple."""
from fractions import Fraction as F

from raised_ladder import edges, odd_witness
from transfer import gaussian_scalar_reader, invalid


WEIGHTS = (F(1,4), F(1,8))


def shortcut(e, strength, bulk):
    if e < 3 or (not bulk and e != 3):
        return F(0)
    return strength * F(e, e+1)


def step(state, top, strength, bulk):
    out = {}
    for e, x in state.items():
        for j, w in edges(e, top, WEIGHTS, 1):
            out[j] = out.get(j, 0) + x*w
        w = shortcut(e, strength, bulk)
        if w:
            out[e-2] = out.get(e-2, 0) + x*w
    return {j:x for j,x in out.items() if x}


def shifted_determinant(top, strength, bulk):
    """Leading minors of T+I, a Hessenberg matrix with two upper bands."""
    minors = [F(1)]
    for e in range(1,top+1):
        value = (1+(-1)**e)*minors[-1]
        if e >= 2:
            lower = WEIGHTS[e%2] * F(e,e+1)
            raise_prev = WEIGHTS[e%2] * F(e-1,e+1)
            value -= lower*raise_prev*minors[-2]
        if e >= 3:
            raise_prev2 = WEIGHTS[(e-1)%2] * F(e-2,e)
            value += shortcut(e,strength,bulk)*raise_prev*raise_prev2*minors[-3]
        minors.append(value)
    return minors[-1]


def directed_readout(top, strength):
    if type(top) is not int or not 6 <= top <= 128:
        invalid("directed_ladder cutoff is an inclusive energy from 6 to 128")
    strength = gaussian_scalar_reader()(strength)
    if not 0 < abs(strength) <= 1 or strength.denominator > 128:
        invalid("shortcut must be nonzero with magnitude at most 1 and denominator at most 128")
    report = {"mode":"directed_ladder", "cutoff":top, "shortcut":str(strength),
              "even":"1/4", "odd":"1/8", "raising":"1",
              "diagonal_reciprocity":False, "odd_supported_left_eigenrow":False,
              "all_pairs_reach":"undetermined", "three_site_slot_layout":top%3==0 and top>=9}
    for name,bulk in (("first_slot",False),("bulk",True)):
        det = shifted_determinant(top,strength,bulk)
        item = {"TX3_at_X1":str(shortcut(3,strength,bulk)), "TX1_at_X3":"0",
                "det_T_plus_I":str(det), "X2_cyclic":bool(det)}
        if top%2:
            q = list(map(F,odd_witness(top,WEIGHTS,1)["q_on_odd_X"]))
            second = step(step({2:F(1)},top,strength,bulk),top,strength,bulk)
            item["old_q_T_squared_X2"] = str(sum(q[(j-1)//2]*x for j,x in second.items() if j%2))
        if bulk:
            # [T,C] u5 = -gamma sqrt(15)/6 u1, C=|u1><u3|.
            norm_bound = F(11,8) + abs(strength)
            item["first_target_error_floor_squared"] = str(F(15,36)*strength**2/(4*norm_bound**2))
        else:
            item["last_target_error_floor"] = "1/2"
            if abs(strength) == 1:
                item["first_target_contractive_error_upper"] = "8/19"
        report[name] = item
    return report
