"""Pointwise scalar projections of the Liu paper and local Lean interfaces.

A row compares measurements or proposed budgets. Its source and block scope
specify whether it is a hypothesis, definition, consequence, or observation.
Input parameters and operator arguments are strings; powers have real exponents.
"""

def add(*xs): return ("add", *xs)
def mul(*xs): return ("mul", *xs)
def sub(x, y): return ("sub", x, y)
def div(x, y): return ("div", x, y)
def power(x, y): return ("pow", x, y)
def log(x): return ("log", x)
def exp(x): return ("exp", x)
def floor(x): return ("floor", x)
def absolute(x): return ("abs", x)
def sqrt(x): return ("sqrt", x)


LOG_B = log("b_p")
FA = mul("f", "a")
B_SQUARED = power("b_p", "2")
LOG_COST = log(add("1", mul("2", B_SQUARED)))
E0_FORM = mul(FA, power(LOG_B, "3"))
L_FORM = mul(FA, power(LOG_B, "4"))
I0_FORM = mul("10", E0_FORM, LOG_COST)
COST = mul("5", "D", LOG_COST)
RANK_FLOOR = mul(sub("1", div("4", B_SQUARED)), "D")
SHORT = mul("2", power("x1", "2"), B_SQUARED)
LENGTH = add(sub("A", mul("m", "R")), L_FORM)
INDEX_CAP = mul("2", "card_t", "dimS", E0_FORM)
XINT = ("max", "0", floor("y"))
RATE = add("-1/2", mul("6", "eps"))
ETA = div("1", mul("8", B_SQUARED))
GAP = sub(sub("beta", "1"), RATE)
STRIP_K = add(mul("2", add(mul("64", "phi"), "3")), mul("2", add(log("4"), "4")))

# Opt in only when working on the indicated common arithmetic realization.
DEFINITIONS = {
    "B": LOG_B,
    "a": mul("x", "b_p"),
    "E0": mul(FA, power("B", "3")),
    "L": mul(FA, power("B", "4")),
    "I0": mul("10", "E0", LOG_COST),
    "x": XINT,
    "b_short": SHORT,
    "s": sub("D", "n_d"),
    "phi": "3840",
}

Q = "Liu 2611.38136v1"
P1 = "PartIItoVInterface.lean / ProductFormulaLowerBoundWitness"
P2 = "PartIItoVInterface.lean / CovolumeUpperBoundWitness"
P3 = "PartIItoVInterface.lean / MultiplicityFloorAndScaleWitness"
STRIP = "PartIItoVInterface.lean / PartsIItoVAsymptoticObligation"
NORM = "Prop7_10Normalization.lean"
SPAN = "LiuSpan.lean"
BRIDGE = "Prop22_1Bridge.lean"
CONSTRAINTS = {}


def block(prefix, source, rows):
    """Install unique row IDs and attach the precise theorem or paper location."""
    for name, lhs, relation, rhs in rows:
        key = f"{prefix}.{name}"
        if key in CONSTRAINTS:
            raise ValueError(f"Duplicate comparison {key}")
        CONSTRAINTS[key] = (lhs, relation, rhs, source)


block("scale", f"{Q} §§4–5 pp.24–25, 29–30 (paper definitions)", [
    ("B", "B", "=", LOG_B),
    ("a", "a", "=", DEFINITIONS["a"]),
    ("E0", "E0", "=", DEFINITIONS["E0"]),
    ("L", "L", "=", DEFINITIONS["L"]),
    ("I0", "I0", "=", DEFINITIONS["I0"]),
])
block("pillar1", P1, [
    ("hb_p_ge", "3", "<=", "b_p"),
    ("hlog_bp", "128", "<=", LOG_B),
    ("hb_p_le", "b_p", "<=", L_FORM),
    ("hD_pos", "0", "<", "D"),
    ("hfa_nonneg", "0", "<=", FA),
    ("hprod", "0", "<=", add("c", mul("2", "delta"), mul("s", add(SHORT, "j_gamma")), "j_Z")),
    ("hjZ", "j_Z", "<=", mul("D", sub(add("b_p", L_FORM), "A"))),
    ("hj_gamma", "j_gamma", "<=", "b_p"),
    ("hx1_ge", "1", "<=", "x1"),
    ("hx1_pow4", power("x1", "4"), "<=", "b_p"),
    ("hs_nonneg", "0", "<=", "s"),
    ("hs_le", "s", "<=", div(mul("4", "D"), B_SQUARED)),
    ("hdelta", "delta", "<=", mul("D", I0_FORM)),
    ("hAL", "0", "<=", add("A", L_FORM)),
])
block("pillar2", P2, [
    ("hcov", "c", "<=", mul("n_d", LENGTH)),
    ("hn_lower", RANK_FLOOR, "<=", "n_d"),
    ("hn_upper", "n_d", "<=", "D"),
])
block("pillar3", P3, [
    ("hR_eq", "R", "=", add(mul("a", "v", sub("R_q0_floor_y", "R_q0_x1")), mul("a", "u", "R_1_x1"))),
    ("ha_pos", "0", "<", "a"),
    ("hv_pos", "0", "<", "v"),
    ("hm_pos", "0", "<", "m"),
    ("hu_nonneg", "0", "<=", "u"),
    ("huv", div("u", "v"), "<=", LOG_B),
    ("hf", "f", "=", mul("phi", "u")),
    ("hB_le", LOG_B, "<=", mul("2", power(XINT, "eps"))),
    ("hm_le", sqrt(XINT), "<=", "m"),
    ("h_aux1", absolute("R_q0_x1"), "<=", power(XINT, "-2")),
    ("h_aux2", absolute("R_1_x1"), "<=", power(XINT, "-2")),
])
block("strip", STRIP, [
    ("beta_lower", "1/2", "<", "beta"),
    ("beta_upper", "beta", "<", "1"),
    ("height", "0", "<", "H0"),
    ("eps_lower", "0", "<", "eps"),
    ("eps_upper", "eps", "<", "1/100"),
    ("exponent_gap", RATE, "<", sub("beta", "1")),
    ("phi", "0", "<=", "phi"),
    ("cutoff", "2", "<=", "X0"),
    ("absorption", STRIP_K, "<=", power("X0", GAP)),
    ("eventual_domain", "X0", "<=", "y"),
])

span_rows = [
    ("cost", mul("card_t", "dimS"), "<=", COST),
    ("rank", RANK_FLOOR, "<=", "n_d"),
]
marked_rows = [
    ("norm_sq", "marked_norm_sq", "<=", exp(LENGTH)),
    ("index", "marked_index", "<=", INDEX_CAP),
]
block("p5_1", f"{Q} Prop. 5.1 pp.30–31; {BRIDGE} / proposition5_1_of_moments_and_prop22_1",
      marked_rows + span_rows)
block("p5_1", f"{BRIDGE} / proposition5_1_of_moments_and_prop22_1 (extracted tuple)", [
    ("rank_upper", "n_d", "<=", "D"),
    ("gram_nonnegative", "0", "<=", "gram_det"),
    ("gram_upper", "gram_det", "<=", exp(mul("n_d", LENGTH))),
    ("clearing", "delta", "<=", mul("D", I0_FORM)),
])
block("p5_2", f"{Q} Prop. 5.2 p.31 and definitions p.30 (tuple hypotheses and conditional conclusion)", [
    ("rank", RANK_FLOOR, "<=", "n_d"),
    ("cov_input", "gram_det", "<=", exp("c")),
    ("index_input", "marked_index", "<=", "delta"),
    ("determinant", mul("D", sub("A", mul("3", L_FORM))), "<=", add("c", mul("2", "delta"))),
])
block("p5_2", f"{Q} §45 pp.545–546 (completion on SAME tuple)", [
    ("defect", "s", "=", sub("D", "n_d")),
    ("short_absorbed", mul("s", add(SHORT, "j_gamma")), "<=", mul("D", "b_p")),
])
block("p7_10", f"{Q} Prop. 7.10 pp.57–58; {NORM} / prop7_10_archimedean_norm_sq, prop7_10_log_cB_le, prop7_10_clearing_index_bound", [
    ("source_dim", "d_X", "<=", mul("2", "dimS")),
    ("unscaled_norm_sq", "unscaled_norm_sq", "<=", exp(add(sub("A", mul("m", "R")), mul("2", "sum_glogp"), mul("2", "E0"), power("x", "99")))),
    ("local_loss_nonnegative", "0", "<=", "e_p"),
    ("total_loss_nonnegative", "0", "<=", "sum_elogp"),
    ("total_loss", "sum_elogp", "<=", "E0"),
    ("local_det", "local_det_val", "<=", mul("d_X", "e_p")),
    ("local_gauge", "local_gauge", "<=", power("p", sub("e_p", "g_p"))),
    ("local_normalized_exponent", add(sub("e_p", "g_p"), floor(sub("g_p", "e_p"))), "<=", "0"),
    ("scalar_positive", "0", "<", "c_B"),
    ("scalar_log_identity", log("c_B"), "=", sub("0", "sum_floorlogp")),
    ("scalar_log_cap", log("c_B"), "<=", add(sub("0", "sum_glogp"), "E0", "sum_logp")),
    ("prime_log_cap", "sum_logp", "<=", add(power("x1", "2"), log("N"))),
    ("prime_log_absorbed", add(power("x1", "2"), log("N")), "<=", "b_p"),
    ("arch_margin", add(mul("4", "E0"), mul("2", "b_p"), power("x", "99")), "<=", L_FORM),
    ("block_det", "tuple_det_val", "<=", mul("card_t", "d_X", "e_p")),
    ("index_absorbed", mul("card_t", "d_X", "sum_elogp"), "<=", mul("2", "card_t", "dimS", "E0")),
    ("norm_rescale", "marked_norm_sq", "=", mul(power("c_B", "2"), "unscaled_norm_sq")),
])
block("p16_2", f"{Q} Prop. 16.2 pp.182–183; {SPAN} / proposition16_2_on_marked_datum", span_rows + [
    ("b_min", "9", "<=", "b_p"),
    ("D_pos", "0", "<", "D"),
    ("dX_pos", "0", "<", "d_X"),
    ("codim", sub("d_X", "dimS"), "<=", mul(power("b_p", "-8"), "d_X")),
])
block("p16_2", f"{SPAN} / FirstMoment, MixedMoment, SelectedProjectionBounds (individual probe)", [
    ("first_moment", sub("dimU", mul("5", power("b_p", "-4"), "d_X")), "<=", "projected_hs_sq"),
    ("mixed_moment", mul("D", "mean_mixed_hs_sq"), "<=", mul(add("1", mul("9", power("b_p", "-4"))), power("d_X", "2"))),
    ("selected_lower", sub("preimage_dim", mul(ETA, "d_X")), "<=", "compressed_energy"),
    ("selected_upper", power("compressed_energy", "2"), "<=", mul(div("dimF", "D"), add("1", ETA), power("d_X", "2"))),
])
block("p22_1", f"{Q} Prop. 22.1 p.264; {BRIDGE} / Prop22_1MarkedInput", marked_rows)
block("p44_3", f"{Q} Prop. 44.3 p.543 and §45 pp.545–546", [
    ("short_norm_sq", "short_norm_sq", "<=", exp(SHORT)),
    ("gamma_nonzero", "0", "<", "gamma_abs"),
    ("height", "j_gamma", "<=", "b_p"),
    ("short_budget", "b_short", "=", SHORT),
    ("cleared_gauge", "cleared_gauge_kappa", "<=", "1"),
    ("conjugate_cleared_gauge", "cleared_gauge_conjugate_kappa", "<=", "1"),
])
block("p47_1", f"{Q} Prop. 47.1 p.550 (paper progression and integer-to-real reduction)", [
    ("q0", "q0", "=", "18480"),
    ("d0", "d0", "=", "9239"),
    ("congruence", "d", "=", add("d0", mul("q0", floor(div("d", "q0"))))),
    ("epsilon_positive", "0", "<", "eps"),
    ("epsilon_upper", "eps", "<", "1/100"),
    ("integer_cutoff", "x", "=", XINT),
    ("totient", "phi", "=", "3840"),
    ("remainder_identity", "R", "=", add(mul("a", "v", sub("R_q0_x", "R_q0_x1")), mul("a", "u", "R_1_x1"))),
    ("cancellation", mul("m", "R"), "<=", mul(FA, power("B", "5"))),
    ("aux_scale", power("x", div("eps", "12")), "<=", log("x1")),
    ("AP_exponent", div("24", "eps"), "<", "AP_exponent"),
    ("integer_bound", "R_q0_x", "<=", mul(add(mul("64", "phi"), "3"), power("x", RATE))),
    ("real_domain", "2", "<=", "y"),
    ("real_interpolation", sub("R_q0_y", "R_q0_x"), "=",
     sub(div(mul("S_q0_x", sub("y", "x")), mul("x", "y")), div(log(div("y", "x")), "phi"))),
    ("real_bound", "R_q0_y", "<=", mul("C_remainder", power("y", RATE))),
])

SCOPE = {
    "scale": (
        "Paper b is b_p, the integer chosen in §4; B is log(b_p). The Lean three-pillar record allows real b_p. a=x b_p is a paper specialization.",
        "x=floor(y) concerns the §47 integer reduction; x1=floor(exp(W)) is a different auxiliary cutoff. The archimedean allowance in §7.10 uses x^99.",
        "eps is the strip or paper exponent; delta is the index allowance; A is the main covolume term, while AP_exponent is the unrelated arbitrary decay order in §47.",
        "The opted-in definition s=D−n_d applies to the shared §45 basis completion. The opted-in phi=3840 applies to the paper's q0=18480. The Lean strip permits existential real phi ≥ 0.",
    ),
    "pillar1": (
        "All fields are from one ProductFormulaLowerBoundWitness. hprod is the arithmetic product-formula lower bound, and hjZ requires determinant-ratio input on the actual lifts.",
        "delta bounds the clearing index; c bounds Gram covolume. Checking the two numbers does not exhibit the clearing matrices, an adelic height, or a lattice.",
    ),
    "pillar2": (
        "The covolume and rank bounds use the same b_p, A, D, f, a, c, m and R as the other pillars. The constructed tuple is common to the archimedean and finite-place inequalities.",
        "The raw interface uses real n_d. In the geometric application it is the integer length of the extracted independent tuple.",
    ),
    "pillar3": (
        "R_q0_floor_y denotes the specific Legendre AP remainder with Liu's constant evaluated at Nat.floor y (the real floor agrees for y≥2). R_q0_x1 and R_1_x1 must be the actual auxiliary remainders at the same x1 in the paper specialization.",
        "The integer-scale equality R_q0_floor_y=R_q0_x uses x=floor(y) and the same q0,d and subtraction constant. Comparing arbitrary input values cannot certify that provenance.",
        "sqrt(floor(y))≤m is a scale condition from §4 and §47. Prop. 44.3 itself supplies spanning vectors, their shortness, and height control.",
    ),
    "strip": (
        "For every beta∈(1/2,1) and H0>0, for every d∈LiuPrimeClass q0 d0 with Fact d.Prime, there exist eps, phi, X0 satisfying these constraints, followed by a witness at EVERY real y≥X0.",
        "eps, phi, X0 are chosen before y. A passing row at one cutoff does not establish the universal tail or construct a PartsIItoVThreePillarWitness for any cutoff.",
    ),
    "p5_1": (
        "For fixed d and eps, at each sufficiently large integer x one integral generating set spans S; the norm is bounded for every generator, translate g, and complex automorphism sigma. A zero squared norm is allowed.",
        "The index bound holds for every subset of translates and every independent tuple of their integral images. One selected t gives both the cost and span rank. For that extracted basis n_d equals the translated-span dimension.",
        "The Gram and clearing rows from Prop22_1Bridge concern one extracted y across all embeddings; gram_det and marked_norm_sq each observe one embedding or vector.",
    ),
    "p5_2": (
        "The paper asserts injectivity of the comparison lifts. Its numerical determinant conclusion assumes each tuple is independent, sufficiently long, and satisfies Cov(y)≤c and Ind(y)≤delta.",
        "gram_det≤exp(c) is one embedding of the universal Gram condition. Ind requires nonnegative prime charges independent of the embedding, every finite prime-subset budget, and simultaneous integral clearing over every allowed twist at each coefficient place.",
        "The same completion basis and the same auxiliary twist at each pair of conjugate places are required. Scalar product-formula and height fields are separately exposed in pillar1/pillar2.",
    ),
    "p7_10": (
        "One spanning set of everywhere integral forms gives the unscaled norm bound for all g and sigma. For each coefficient place and each finite tuple, one clearing matrix and a common submodule serve all translates and prime-to-p twists.",
        "F is the finite set of nonsplit primes below x1 together with N. Nonnegative e_p are supported on F. sum_elogp, sum_glogp, sum_floorlogp, sum_logp denote the actual sums of e_p log p, g_p log p, floor(g_p−e_p) log p, and log p over the SAME F. The scalar is the exact positive rational product of p^(-floor(g_p−e_p)).",
        "local_gauge and local_det_val observe one image and one clearing matrix. tuple_det_val is the block determinant on the whole tuple. p is a prime; v(p)=1. The common scalar carries every image Pg(S)=Ug(S), and the norm rescale row uses the same marked generator, g, and embedding.",
    ),
    "p16_2": (
        "The same good projection, full Petersson map, ramified source, normalized maps, and finite action define every moment. MarkedNormalization is equality of maps after scaling for EVERY g.",
        "FirstMoment is for EVERY subspace U of X. MixedMoment uses the exact uniform mean over all g. For EVERY subspace F of the good space there is a SINGLE g satisfying both selected bounds using its actual compressed energy.",
        "One finite subset t of translates supplies both final inequalities. b_p≥9 is a sufficient local Lean threshold for the conditional span theorem.",
    ),
    "p22_1": (
        "For each sufficiently large integer x for fixed d and eps, one set of everywhere integral forms spans S, and the length bound applies for every sigma, g, and generator of that set.",
        "The index bound applies to EVERY subset t and EVERY independent tuple of translated everywhere integral forms. At each coefficient place its clearing matrix works for EVERY allowed twist of level prime to the coefficient prime.",
        "Prop22_1MarkedInput in Lean takes S_gen, its span and inclusion, archimedean linear maps, and a scalar indBound(t). The paper's local matrix and integrality assertions require additional arithmetic data.",
    ),
    "p44_3": (
        "Choose the auxiliary twists of §38 at all coefficient places. One set Z spans the good space and has the short squared-norm bound for all z∈Z and sigma∈Aut(C).",
        "At every kappa one nonzero gamma_xi=c_xi/c_1 clears every z simultaneously at kappa and its conjugate. The two cleared_gauge values refer to the same vector in its respective unit-ball lattice gauges. j_gamma is the global height of the family of inverse norm factors (gamma_xi times its conjugate)^(-1), not one absolute value.",
    ),
    "p47_1": (
        "Fix prime d≡9239 mod 18480 and eps∈(0,1/100). There is one C_remainder depending only on q0,d,eps and an eventual threshold such that the signed upper bound holds for EVERY sufficiently large real y.",
        "R is the total arithmetic remainder, R_q0_x and R_q0_y are the actual one-sided AP remainders at x and y. The two auxiliary AP errors at x1 have absolute-value bounds. Their values and the subtraction constants cannot be supplied by scale algebra.",
        "S_q0_x is the actual sum of the AP coefficients through x=floor(y). The exact interpolation identity assumes y≥2. The coefficient 64*phi+3 belongs to the integer estimate. The interpolation to real y has a separate constant. The AP_exponent row is a choice in the proof's fixed-modulus prime-number-theorem estimate, and does not bound an error at one cutoff on its own.",
    ),
}

# Counts and integer-valued scales in their PAPER realizations. In particular
# s, n_d, f, m, u, v, x1 can be real in the stripped-down three-pillar record.
PAPER_NATURALS = (
    "x", "x1", "b_p", "a", "f", "D", "d_X", "dimS", "card_t", "n_d",
    "s", "m", "u", "v", "dimU", "dimF", "preimage_dim", "p", "N", "q0", "d0", "d",
)

# Count domains belong to the geometric blocks. The real-only pillar
# structures do not impose integer constraints on their witness parameters.
for section, counts, source in (
    ("p5_1", ("D", "n_d", "card_t", "dimS"), f"{Q} Prop. 5.1, dimensions, tuple lengths and cardinalities"),
    ("p5_2", ("D", "n_d", "s"), f"{Q} Prop. 5.2 and §45, basis and completion lengths"),
    ("p7_10", ("d_X", "dimS", "card_t", "x", "p", "N"), f"{Q} Prop. 7.10, dimensions, cardinalities and integer scale"),
    ("p16_2", ("D", "n_d", "card_t", "dimS", "d_X", "dimU", "dimF", "preimage_dim"), f"{SPAN} / MarkedPeterssonDatum (finrank and Finset.card)"),
    ("p22_1", ("card_t", "dimS"), f"{BRIDGE} / Prop22_1MarkedInput (Finset.card and finrank)"),
    ("p47_1", ("d", "q0", "d0", "x", "m", "u", "v", "f", "x1"), f"{Q} §§4–5, §47 (integer arithmetic realization)"),
):
    for count in counts:
        block(section, source, [
            (f"{count}_integer", count, "=", floor(count)),
            (f"{count}_nonnegative", "0", "<=", count),
        ])

opening = f"{Q} Prop. 5.1 p.30, definition of Ind(y)"
for name in ("p5_1", "p5_2", "p22_1"):
    block(name, opening, [
        ("charge_nonnegative", "0", "<=", "prime_charge"),
        ("charge_det", "clearing_det_val", "<=", "prime_charge"),
        ("finite_charge_sum", "sum_charge_logp", "<=", "delta" if name == "p5_2" else INDEX_CAP),
    ])
    SCOPE[name] += (
        "prime_charge is a single nonnegative a_ell, independent of the embedding over ell. clearing_det_val observes one v_kappa(det U_kappa). sum_charge_logp is the sum of a_ell log ell over a finite set U; the paper requires the bound for every such U with charges from the same certificate.",
    )
SCOPE["p22_1"] += (
    "The paper's projected length and clearing-index conclusions require its actual arithmetic maps. No auxiliary rank r(S) occurs in Prop. 22.1 or the marked-input interface. The separate d_X≤2 dimS comparison is used upstream in §7.10.",
)
