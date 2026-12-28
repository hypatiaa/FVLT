"""FVLT Fourier stdio MCP server using Python and NumPy (JSON-RPC 2.0).

Exposes read-only computational tools mirroring the FVLT / Fourier /
Pen / Horocycle / Curvature / Crystal / Oracle viewers for all agent seats
(Antigravity, Claude Code, Codex, and any standard MCP client).

Protocol: newline-delimited JSON-RPC 2.0 over stdin/stdout (no stdout noise).
"""

from __future__ import annotations

import json
from decimal import Decimal
import sys
from typing import Any, Callable, Dict, List, Optional, Tuple

import engine
import pens
from random_pick import PROPERTIES as RANDOM_PROPERTIES, random_pick
from transfer import conductor_transfer
from alpoge_example import alpoge_example
from fock_projection import PROPERTIES as FOCK_PROJECTION_PROPERTIES, fock_degreewise_projection
from dual_fock import dual_fock_crt
from gram_pairing import MAX_DIM, gram_pairing
from local_norm_fibre import PROPERTIES as NORM_FIBRE_PROPERTIES, local_norm_fibre
from dirichlet_l import PROPERTIES as L_FUNCTION_PROPERTIES, dirichlet_l_function
from even_shell import PROPERTIES as EVEN_SHELL_PROPERTIES, even_shell_imbalance
from rank_transport import PROPERTIES as TRANSPORT_PROPERTIES, rank_shell_transport
from long_core_charge import PROPERTIES as LONG_CORE_PROPERTIES, long_core_charge
from signed_cofactor import PROPERTIES as SIGNED_COFACTOR_PROPERTIES, signed_cofactor
from crystal_clip import crystal_clip, PROPERTIES as CLIP_PROPERTIES
from minimum_routing import minimum_routing, PROPERTIES as ROUTING_PROPERTIES
from vernier_cross_spectrum import PROPERTIES as VERNIER_CROSS_PROPERTIES, vernier_cross_spectrum
from padic_cartan import padic_cartan_coset_probe
from operator_symmetry import MAX_PERIOD, OPERATIONS, operator_symmetry
from scale_budget import scale_budget_probe
from index_tool import PROPERTIES as INDEX_PROPERTIES, index_calculus
from prop5_2_tuple_inspector import PROPERTIES as TUPLE_PROPERTIES, prop5_2_tuple_inspector
from liu_first_arrow import ROUTE_PROPERTIES
from virasoro_readout import PROPERTIES as VIRASORO_PROPERTIES, virasoro_readout
from garcia_torus import garcia_phase_torus
from lean_vector_tool import PROPERTIES as LEAN_VECTOR_PROPERTIES, lean_vector_translator

VERSIONS = ("2025-11-25", "2025-06-18", "2025-03-26", "2024-11-05")
MAX_LINE_BYTES = 1_048_576
SERVER_VERSION = "0.29.0"


def _tool_spec(
    name: str,
    description: str,
    properties: Dict[str, Any],
    required: Tuple[str, ...] = (),
    *,
    idempotent: bool = True,
    **schema_constraints: Any,
) -> Dict[str, Any]:
    return {
        "name": name,
        "description": description,
        "inputSchema": {
            "type": "object",
            "properties": properties,
            "required": list(required),
            "additionalProperties": False,
            **schema_constraints,
        },
        "annotations": {
            "readOnlyHint": True,
            "idempotentHint": idempotent,
            "destructiveHint": False,
            "openWorldHint": False,
        },
    }


_QUADRATIC_ENTRY = {"type": ["integer","array"], "minItems": 2, "maxItems": 2,
                    "items": {"type": "integer"}}
_QUADRATIC_ROW = {"type": "array", "minItems": 2, "maxItems": 2, "items": _QUADRATIC_ENTRY}

TOOLS: List[Dict[str, Any]] = [
    _tool_spec("CrystalClip", "Measure dyadic divisor faces, parity loss, and exact fixed-block scores.",
               CLIP_PROPERTIES, required=("primes",)),
    _tool_spec("MinimumRouting", "Minimize reserve reopenings on a prime cube. Omit vectors for the exchange fixture.",
               ROUTING_PROPERTIES),
    _tool_spec(
        "VernierCrossSpectrum",
        "Resolve the full 72-cell Vernier kernel by exact conductor. Measure signed off-diagonal "
        "Möbius populations, block cross-terms, and boundary jumps at a finite cutoff.",
        VERNIER_CROSS_PROPERTIES, required=("x", "w"),
    ),
    _tool_spec(
        "LeanVectorTranslator",
        "Translate exported Lean theorem vectors to precise English for Science and Technology (EST), "
        "or a shorter STE-inspired view. Use the bundled Init and FVLT Dice libraries or supply declaration "
        "packets from a compiled library. Also exposes proof IR, canonical walkthroughs, and prose checks.",
        LEAN_VECTOR_PROPERTIES,
    ),
    _tool_spec("RankShellTransport", "Exact finite shell matching and Hall certificates in the coprime-six Möbius band. Supports policy 3 and large-cutoff replay at a rational multiple of √X.", TRANSPORT_PROPERTIES),
    _tool_spec(
        "LongCoreCharge",
        "Inspect the finite signed Hall charge of selected cores, combining the all-rank interior, "
        "halo, higher-rank matching, and both collar terms. Overlapping cores are supported: shared "
        "Hall neighbors are counted once and the joint charge is tested against the individual sum "
        "plus the neighbor-overlap correction. Includes saved replays and certificate checks.",
        LONG_CORE_PROPERTIES,
    ),
    _tool_spec(
        "SignedCofactorReadout",
        "Enclose the signed short and long coprime-six Möbius cofactor sums with integer-outward bounds, "
        "and compare both centerings with the logarithm-weighted band at a finite cutoff.",
        SIGNED_COFACTOR_PROPERTIES,
    ),
    _tool_spec("EvenShellImbalance", "Match actual coprime-six Möbius shells at a finite cutoff. Compare fixed and window-optimal matching, signed imbalance, absolute unpaid weight, and exact paired or unpaid centers. Filters affect inspection only.", EVEN_SHELL_PROPERTIES),
    _tool_spec("DirichletLFunction", "Evaluate chi4 or the principal character modulo 3 in Sage. Compare twisted prefixes, dyadic differences and weighted Möbius sums. Reciprocal truncation bounds apply for Re(s)>1. Optional principal3 exponential smoothing encloses the full sum.", L_FUNCTION_PROPERTIES),
    _tool_spec("LocalNormFibre", "Push a compact-open test through a local quadratic norm at each residue depth. Returns exact regular and singular masses, vector and frequency Haar scales, and finite densities, including at 2.", NORM_FIBRE_PROPERTIES, ("p", "depth")),
    _tool_spec("RandomPick", "Draw uniform OS-backed integers, dice, coins, choices, samples, or shuffles. Integer draws can include FVLT rosette contact rings.", RANDOM_PROPERTIES, idempotent=False),
    _tool_spec(
        "VirasoroReadout",
        "Compute both orders of the full ambient Virasoro commutator on rational polynomial states, "
        "evaluate the geometric Hilbert-state example with exact tails, compare the polynomial Lean formula, inspect vacuum and first-mode paths, or test parity, raised, and directed two-step ladders against Reach and Split.",
        VIRASORO_PROPERTIES,
    ),
    _tool_spec(
        "IndexCalculus",
        "Collect and solve finite factor-base relations for a divisor atom, compare exact Clifford, Hopf and squeezed-sphere phase fibres, or push signed Mobius weights through a projection. See mode and source labels.",
        INDEX_PROPERTIES,
    ),
    _tool_spec(
        "Prop5_2TupleInspector",
        "Inspect marked coordinates, or select liu_first_arrow to test exact Petersson pairing "
        "observations on Liu's route without ambient coordinates. Omit observations to see missing data.",
        {**TUPLE_PROPERTIES, **ROUTE_PROPERTIES, "mode": {
            "type": "string", "enum": ["coordinates", "liu_first_arrow"]}},
    ),
    _tool_spec(
        "GarciaPhaseTorus",
        "Lift one generalized Kloosterman address to its labelled roots of unity on a cyclic unit subgroup. "
        "Returns the exact phase teeth, input fibre size, distinct phase tuple count and approximate complex sum.",
        {"q": {"type": "integer", "minimum": 2, "maximum": 61, "default": 7},
         "generator": {"type": "integer", "minimum": 1, "maximum": 60, "default": 2},
         "a": {"type": "integer", "minimum": 0, "maximum": 60, "default": 1},
         "b": {"type": "integer", "minimum": 0, "maximum": 60, "default": 1}},
    ),
    _tool_spec(
        "ScaleBudgetProbe",
        "Check named arithmetic scale inequalities using certified rational intervals. "
        "Supply exact parameters, select optional source constraints, and request named definitions "
        "with derive. The result records the bounds and status for each constraint.",
        {
            "parameters": {"type": "object","maxProperties": 256,
                           "description": "Named integer or rational/decimal-string values or [lower,upper] intervals. Use strings for nonintegers.",
                           "additionalProperties": {"type": ["integer","string","array"],"minItems": 2,"maxItems": 2,
                                                    "items": {"type": ["integer","string"]}}},
            "constraints": {"type": "array","maxItems": 256,"items": {"type": "string"},
                            "description": "List of constraint identifiers. Defaults to the catalogue."},
            "derive": {"type": "array","maxItems": 32,"items": {"type": "string"},
                       "description": "Named source definitions to evaluate as bindings."},
            "precision": {"type": "integer","minimum": 12,"maximum": 120,
                          "description": "Decimal working precision for outward enclosures, default 40."},
        }, required=("parameters",),
    ),
    _tool_spec(
        "OperatorSymmetry",
        "Compare full-conductor and coherent Ramanujan-line mean-square energies. Signal mode "
        "requires signal and operation. Supply the matching shift, unit, scale or integer tilt "
        "parameter; mirror takes none. Walk mode requires N and accepts optional steps, tilt "
        "(-1 to 1), conductor, s, t1, t2, n6, alpha_amp, phi1 and phi3 to compare the "
        "Walk Explorer's raw increments at zero and selected tilt.",
        {
            "mode": {"type": "string", "enum": ["signal", "walk"]},
            "signal": {"type": "array", "minItems": 1, "maxItems": MAX_PERIOD,
                       "description": "One-based samples: integers, rational strings, or [real,imaginary]. Maximum 32 digits per input integer and 1024 bits of common denominator.",
                       "items": {"type": ["integer","string","array"], "minItems": 2, "maxItems": 2,
                                 "items": {"type": ["integer","string"]}}},
            "operation": {"type": "string", "enum": list(OPERATIONS)},
            "shift": {"type": "integer", "description": "Cyclic right shift in samples."},
            "unit": {"type": "integer", "description": "Coprime address multiplier u, acting by y[u*t]=x[t] modulo the period."},
            "scale": {"type": ["integer","string"], "description": "Real rational amplitude factor."},
            "tilt": {"type": "number", "description": "Signal mode uses integer sample weight t^tilt, -8 to 8. Negative tilt allows up to 128 samples. Walk mode uses the selected spectral tilt."},
            **{key: {"type": "integer","minimum": lo,"maximum": hi} for key,lo,hi in (
                ("N",1,65536), ("steps",1,1000), ("t1",-5,5), ("t2",-1_000_000,1_000_000),
                ("n6",-1,1), ("phi1",-24,24), ("phi3",0,65536))},
            "conductor": {"type": "integer","minimum": 1, "description": "Divisor of the absolute effective shell."},
            "s": {"type": "number","minimum": -1_000_000,"maximum": 1_000_000, "description": "Walk spin."},
            "alpha_amp": {"type": "number","minimum": -2,"maximum": 2, "description": "Display amplitude exponent."},
        }, required=("mode",),
    ),
    _tool_spec(
        "PadicCartanCosetProbe",
        "Enumerate the rank-two Hermitian isometry group over O_D/(p^k), local residue flag "
        "and pro-unipotent stabilizers, exact conjugation averages, and Cartan root valuations. "
        "Finite mode requires p^k <= 11. At a split prime the flag and congruence use the selected "
        "projection. The split_gl mode computes general-rank split GL counting formulas over Q_p.",
        {
            "mode": {"type": "string","enum": ["unitary","split_gl"]},
            "p": {"type": "integer","minimum": 2,"maximum": 1_000_003},
            "k": {"type": "integer","minimum": 1,"maximum": 3},
            "discriminant": {"type": "integer","minimum": -1_000_000,"maximum": -3,
                             "description": "Negative fundamental discriminant, default -4. Use basis (1+sqrt(D))/2 if D is odd, sqrt(D/4) otherwise."},
            **{key: {"type": "array","minItems": 2,"maxItems": 2,"items": _QUADRATIC_ROW,
                     "description": desc} for key,desc in (
                     ("gram","Hermitian matrix of unit determinant, default hyperbolic."),
                     ("operator","Matrix to conjugate, default diag(1,0). Entries are integers or [a,b] for a+b*w."),
                     ("target","Congruence target, default operator."))},
            "flag": dict(_QUADRATIC_ROW, description="Primitive residue-isotropic generator, default [1,0]."),
            "flag_depth": {"type": "integer","minimum": 1,"maximum": 6},
            "test_depth": {"type": "integer","minimum": 1,"maximum": 6},
            "test_kind": {"type": "string","enum": ["matrix_target","iwahori","pro_unipotent"]},
            "split_component": {"type": "integer","minimum": 0,"maximum": 1,
                                "description": "Index in the ascending list of roots of the defining polynomial modulo p."},
            "exponents": {"type": "array","minItems": 1,"maxItems": 32,"items": {"type": "integer"}},
            "root": {"type": "array","minItems": 2,"maxItems": 2,"items": {"type": "integer","minimum": 0,"maximum": 1}},
            "coefficient": {"type": ["integer","string","array"],"minItems": 2,"maxItems": 2,"items": {"type": ["integer","string"]}},
            "depth": {"type": "integer","minimum": 1,"maximum": 32,"description": "Principal congruence depth in split_gl mode."},
        }, required=("p",),
    ),
    _tool_spec(
        "GramPairing",
        "Compute D=Y-F and the probe pairing P*HD over the Gaussian rationals. "
        "Supply exactly one of Y (image) or g (transporter, Y=gF); g also yields g*Hg-H. "
        "Compute the rank and a kernel basis of P*HS on the supplied independent directions. "
        "A star denotes conjugate transpose. Matrix and basis coordinates are row-major, indices zero-based.",
        {name: {"type": "array", "minItems": 1, "maxItems": MAX_DIM, "description": description,
                "items": {"type": "array", "minItems": minimum_columns, "maxItems": MAX_DIM,
                          "items": {"type": ["integer", "string", "array"], "minItems": 2, "maxItems": 2,
                                    "items": {"type": ["integer", "string"]}}}}
         for name, minimum_columns, description in (
             ("gram", 1, "Hermitian n by n form H. Entries in all matrices are integers, rational strings, or [real, imaginary]. Use at most 32 digits per input integer and 1024 common-denominator bits."),
             ("marked", 1, "n by m matrix F of marked columns."),
             ("transporter", 1, "n by n matrix g acting from the left."),
             ("image", 1, "n by m endpoint Y with the same shape as marked."),
             ("probes", 0, "Optional n by p matrix P. Defaults to F."),
             ("directions", 0, "Optional n by s matrix S with independent columns. Defaults to the identity."))},
        required=("gram", "marked"), oneOf=[{"required": ["transporter"]}, {"required": ["image"]}],
    ),
    _tool_spec(
        "FockDegreewiseProjection",
        "Project sparse simultaneous Fock coefficients by independent slot permutations in each factor. Returns exact orbit coefficients, per-degree squared norms, and an optional contractive tail bound.",
        FOCK_PROJECTION_PROPERTIES, required=("n1", "n2", "terms"),
    ),
    _tool_spec(
        "DualFockCRT",
        "Compute exact tensor-product and additive Fourier amplitudes for signals lifted from coprime periods. "
        "Returns primitive-bin counts, negation-orbit counts, and sum-scale energies for both signals and controls.",
        {
            "n1": {"type": "integer", "minimum": 1, "maximum": 1_000_000},
            "n2": {"type": "integer", "minimum": 1, "maximum": 1_000_000},
            **{name: {"type": "array", "maxItems": 1024,
                      "description": "Sparse normalized DFT rows [bin, real, imaginary]. Duplicate bins add. Use integers or rational strings (up to 32 digits per integer and 1024 bits of common denominator).",
                      "items": {"type": "array", "minItems": 3, "maxItems": 3,
                                "items": {"type": ["integer", "string"]}}}
               for name in ("modes1", "modes2")},
            "mode_limit": {"type": "integer", "minimum": 0, "maximum": 64,
                           "description": "Maximum number of nonzero sample bins per control. All energies and counts use the complete input. Defaults to 16."},
        }, required=("n1", "n2", "modes1", "modes2"),
    ),
    _tool_spec(
        "AlpogeCharacterProjection",
        "Evaluate the exact cyclic specialization of Alpöge's finite character sum (sum_A). Inspect surviving bins and phases with source links.",
        {
            "N": {"type": "integer", "minimum": 1, "maximum": 1024, "description": "Order of the cyclic group H."},
            "subgroup_order": {"type": "integer", "minimum": 1, "maximum": 1024, "description": "Order of A0, a divisor of N."},
            "s": {"type": "integer", "description": "Group coordinate in A0."},
            "t": {"type": "integer", "description": "Group coordinate."},
        }, required=("N","subgroup_order"),
    ),
    _tool_spec(
        "ConductorTransfer",
        "Inspect P_e T P_d on normalized Fourier amplitudes. Exact sum-scale energies, complex "
        "contributions, and zero-block status for the complete supplied operator. Unlisted cells are zero blocks.",
        {
            "N": {"type": "integer", "minimum": 1, "maximum": 1024},
            "modes": {"type": "array", "maxItems": 1024, "description": "Rows [bin, real, imaginary] of DFT(x)/N. Use integers or rational strings; duplicate rows add.",
                      "items": {"type": "array", "minItems": 3, "maxItems": 3, "items": {"type": ["integer", "string"]}}},
            "operator": {"type": "string", "enum": ["identity", "sparse", "witt", "isp_link", "subgroup_average"], "description": "Default identity. Sparse uses a complete bin matrix, omitted entries zero. Witt compresses ad(L_j) without wrapping. isp_link uses the four-slot invariant-subspace example. subgroup_average projects to bins trivial on a cyclic subgroup."},
            "subgroup_order": {"type": "integer", "minimum": 1, "maximum": 1024, "description": "Required for subgroup_average. Must divide N."},
            "entries": {"type": "array", "maxItems": 1024, "description": "For sparse only: [source bin, target bin, real, imaginary].",
                        "items": {"type": "array", "minItems": 4, "maxItems": 4, "items": {"type": ["integer", "string"]}}},
            "generator": {"type": "integer", "description": "For witt only: signed Witt label j in the centered window."},
        }, required=("N", "modes"),
    ),
    # --- v0.1 Core 7 ---
    _tool_spec(
        "FourierComb",
        "Evaluate the exact centered m-comb / Vernier gearbox (FourierHelix.lean, kernel II.5 / II.23.9 / FF-3): "
        "exact tooth offsets, gearbox labels k_c = N*t1 + c*t2, Clifford torus flows (p,q)_c, exact alignment and "
        "closure predicates, FF-3 Ford circle at x = t2*s/N, and ordered walk vertices (with v3.3.1 n6<0 y-reflection).",
        {
            "N": {"type": "integer", "minimum": 1, "description": "Positive integer shell N."},
            "s": {"type": ["integer", "number", "string"], "description": "Spin parameter (int or exact rational string like '7/3', default 1)."},
            "t1": {"type": "integer", "description": "Carrier gear integer t1 (default 1)."},
            "t2": {"type": "integer", "description": "Spread gear integer t2 (default 1)."},
            "m": {"type": "integer", "minimum": 1, "maximum": 256, "description": "Comb tooth count m (default 2)."},
            "alpha": {"type": "number", "description": "Amplitude exponent alpha in rho = |n6| * N^alpha (default 0)."},
            "n6": {"type": "number", "description": "Signed radius multiplier n6 (negative applies v3.3.1 y-reflection; default 1)."},
        },
        required=("N",),
    ),
    _tool_spec(
        "FareyFordOrbit",
        "Exact rational Stern-Brocot descent, Farey sequence F_B with determinant-1 Ford circle kiss points (FF-3), "
        "finite address-path classification (tangent/stall/break), and exact integer SL(2,Z) pen matrix orbits.",
        {
            "fraction": {"type": ["integer", "number", "string"], "description": "Rational fraction (e.g. '5/12') for Stern-Brocot descent and Ford circle."},
            "farey_order": {"type": "integer", "minimum": 1, "maximum": 100, "description": "Order B for Farey sequence F_B in [0,1]."},
            "address_path": {
                "type": "array",
                "items": {"type": ["integer", "number", "string"]},
                "description": "List of rational addresses to classify step-by-step into tangent (with exact kiss point), stall, or break.",
            },
            "pen_word": {"type": "string", "description": "SL(2,Z) word in generators S, R, r (=R^-1), L, l (=L^-1)."},
        },
    ),
    _tool_spec(
        "RamanujanSpectrum",
        "Compute the exact Rmk II.3a signature tensor X_sigma, prime-factored Ramanujan transform S_q = C_N X_sigma (Rmk II.3b), "
        "exact rational E_q^line and exact residue-folded E_q^full Parseval decomposition (Thm II.3c), exact Q-flattening ranks across prime cuts "
        "(checking X vs S invariance), and Thm II.3c unitary bridge Schmidt entanglement entropy S_u.",
        {
            "N": {"type": "integer", "minimum": 1, "maximum": 1000000, "description": "Positive integer shell N."},
            "signal": {"type": "string", "description": "Builtin signal name (const_1, mobius, mobius_shift1/2/6/30, squarefree_ind, liouville, liouville_shift1, totient, sigma_1, ramanujan_cN, prime_ind, twin_prime_ind, goldbach_pairs, linear_ramp_n, quadratic_n2, collatz_odd_mu, collatz_odd_v2)."},
            "signal_values": {"type": "array", "items": {"type": "integer"}, "description": "Optional custom integer signal [x(1), ..., x(L)]; overrides builtin signal."},
            "L": {"type": "integer", "minimum": 1, "maximum": 1000000, "description": "Signal length L (defaults to N for complete period)."},
            "compute_cuts": {"type": "boolean", "description": "Compute exact Q-flattening ranks and unitary Schmidt entropies across prime bipartitions (default true when 2 <= omega(N) <= 6)."},
        },
        required=("N",),
    ),
    _tool_spec(
        "DivisorCAT0",
        "Inspect the finite CAT(0) cube complex X(N) = prod [0, a_j]: exact f-vector, Euler characteristic, Sageev hyperplane count Omega(N), "
        "box Gaussian mean width W(X(N)) = Omega(N), Def 9.7 2D Minkowski-sum perimeter 2*sum(sin(pi/n_j)), optional CAT(1) vertex link Lk(d), "
        "and optional Gromov flag-link check on any down-closed divisor sub-poset.",
        {
            "N": {"type": "integer", "minimum": 1, "description": "Positive integer atom N."},
            "vertex": {"type": "integer", "minimum": 1, "description": "Optional divisor d | N to inspect CAT(1) vertex link Lk(d)."},
            "subposet": {"type": "array", "items": {"type": "integer"}, "description": "Optional list of divisors of N (containing 1) to test downward closure and Gromov's flag-link CAT(0) condition."},
        },
        required=("N",),
    ),
    _tool_spec(
        "KashiwaraCrystal",
        "Compute exact Kashiwara crystal readouts on Div(N): Reading 1 (commuting sl2^{oplus m}, Rmk 9.7j: eps_p, phi_p, centered weights, "
        "Lusztig-Schutzenberger involution xi(d)=N/d) and Reading 2 (diagonal sl2 symmetric chain decomposition, Rmk 9.7j.1: K_inc or K_dec "
        "geodesic strings, Clebsch-Gordan multiplicities, Sperner width, and exact match to FactorPath.upPath).",
        {
            "N": {"type": "integer", "minimum": 1, "description": "Positive integer atom N."},
            "vertex": {"type": "integer", "minimum": 1, "description": "Optional divisor d | N for Reading 1 operator readout."},
            "convention": {"type": "string", "enum": ["K_inc", "K_dec"], "description": "Prime ordering for Reading 2 tensor rule ('K_inc' ascending = Rmk 9.7j.1; 'K_dec' descending = FactorPath.upPath)."},
            "include_all_strings": {"type": "boolean", "description": "Return all Reading 2 chains when string count <= 128 (default true)."},
        },
        required=("N",),
    ),
    _tool_spec(
        "FactorOracleWalk",
        "Run the Lean-verified FactorSearch / FactorPath phase-order walk (probe(N, k) = N/gcd(N, k!), firstDrop, labels, distinct_directions, "
        "downPath, upPath) together with CAT(0) box dimensions (omega, Omega), ALG-5 dyadic valuation ladder v_2(N), and optional ALG-2 / ALG-3 readouts.",
        {
            "N": {"type": "integer", "minimum": 1, "description": "Positive integer shell N (<= 10^12)."},
            "alg2_s": {"type": "integer", "minimum": 1, "description": "Optional positive integer spin s for ALG-1 contact & ALG-2 cyclotomic orders (m0, m_plot, m1)."},
            "alg3_pair": {"type": "array", "items": {"type": "integer"}, "minItems": 2, "maxItems": 2, "description": "Optional [N1, N2] with N1 | N2 | N for ALG-3 continuous winding ratio and atomic Hasse cover test."},
        },
        required=("N",),
    ),
    _tool_spec(
        "ArithmeticFourierEnergy",
        "Compute the exact rational arithmetic Fourier energy ||D_{X,B}||_nu^2 = sum_{r<=X, (r,B)=1} j(r) S_B(floor(X/r))^2, "
        "coprime Mertens S_B(X), M(X), and top contributing terms (exact identity from ARITHMETIC_FOURIER_LEAN; no unconditional RH bound claimed).",
        {
            "X": {"type": "integer", "minimum": 1, "maximum": 25000, "description": "Upper cutoff X (1 <= X <= 25000)."},
            "B": {"type": "integer", "minimum": 1, "description": "Fixed integer modulus B >= 1 (default 1)."},
            "top_terms": {"type": "integer", "minimum": 0, "maximum": 50, "description": "Number of largest j(r)*S_B^2 terms to include (default 10)."},
        },
        required=("X",),
    ),
    # --- v0.2 New Pen & Geometry 7 ---
    _tool_spec(
        "MertensPen",
        "Exact Mertens pen tower (mertens_pen_viewer_v0_2.html): primitive-root rings landing at M(c), Gauss-Wilson unit-product sign, "
        "exact lcm(1..N) & Chebyshev wobble log(lcm)-N, plus optional Franel-order Farey walk and exact sum delta_k^2.",
        {
            "N": {"type": "integer", "minimum": 1, "maximum": 2000, "description": "Tower height N (1 <= N <= 2000)."},
            "include_rings": {"type": "boolean", "description": "Include per-rung details (default true; truncated to head/tail if N > 120)."},
            "include_franel_walk": {"type": "boolean", "description": "Also evaluate the Franel-order Farey walk on (0,1] (requires N <= 400; default false)."},
        },
        required=("N",),
    ),
    _tool_spec(
        "GaussPen",
        "Weighted Gauss / Sketchbook pen W(X; a/q, w) = sum_{n=1}^X w(n) exp(2*pi*i*a*n/q) (fvlt_pen_sketchbook_v0_4.html & "
        "FVLT_PEN_GAUSS_BRIDGE_SPEC): supports Legendre ('leg'), Mobius ('mu'), '|mu|' ('absmu'), constant ('one'), principal ('principal'), "
        "and Dirichlet character ('dirichlet') weights, with exact Q(zeta_M) cyclotomic verification of laws E2-E7 (|tau|^2=p, g^2=chi(-1)p, P_N=mu(N)).",
        {
            "q": {"type": "integer", "minimum": 1, "maximum": 5000, "description": "Modulus q."},
            "a": {"type": "integer", "description": "Frequency numerator a (default 1)."},
            "X": {"type": "integer", "minimum": 1, "maximum": 100000, "description": "Step count X (defaults to q)."},
            "weight": {"type": "string", "enum": ["leg", "mu", "absmu", "one", "principal", "dirichlet"], "description": "Weight sequence (default 'leg')."},
            "char_index": {"type": "integer", "minimum": 0, "description": "Character index k in 0..q-2 when weight='dirichlet' (0 = principal, default 1 except 0 at q=2)."},
            "exact_cyclotomic_check": {"type": "boolean", "description": "Verify exact Gauss-sum identities in Q(zeta_M) when X == q (default true)."},
        },
        required=("q",),
    ),
    _tool_spec(
        "CayleyHorocycleDisk",
        "Exact rational Cayley disk map (cayley_horocycle_disk_v0_1.html): horocycle Im z = 1/H center/radius, crossed Ford circle count, "
        "exact rational Cayley coordinates of Farey-Ford kiss points, exact Franel-Landau discrepancy D(n) = sum |r_i - i/m| with certified "
        "D(n)/sqrt(n) bounds, and certified Zagier horocycle integral bounds hBounds(H, Y).",
        {
            "n": {"type": "integer", "minimum": 1, "maximum": 60, "description": "Farey order n for disk Ford/kiss inspection (default 8)."},
            "H": {"type": "integer", "minimum": 2, "description": "Horocycle height denominator H in Im z = 1/H (defaults to n^2)."},
            "franel_n": {"type": "integer", "minimum": 1, "maximum": 400, "description": "Optional order nF for exact Franel-Landau discrepancy D(nF)."},
            "zagier_Y": {"type": "integer", "minimum": 1, "maximum": 1000000, "description": "Optional Y for certified Zagier horocycle bounds hBounds(H, Y)."},
        },
    ),
    _tool_spec(
        "FractionLink",
        "Exact Fraction Link (fraction_link_v0_1.html): atom phase-content fractions F(N) = {reduced e/(a+1)}, exact rational Cayley boundary "
        "point ((a^2-q^2)/(a^2+q^2), -2aq/(a^2+q^2)), all determinant-1 Farey neighbors up to order max(Q, selected denominator), and exact midpoint kiss identity check.",
        {
            "N": {"type": "integer", "minimum": 2, "description": "Positive integer atom N (default 720)."},
            "Q": {"type": "integer", "minimum": 2, "maximum": 30, "description": "Farey order Q for neighbor search (default 7)."},
            "selected": {"type": ["integer", "number", "string"], "description": "Selected fraction in [0,1] (default '1/2')."},
        },
    ),
    _tool_spec(
        "RosettePickerAutomaton",
        "Exact Rosette Automaton (fvlt_rosette_automaton_v0_1_3 AutoEnt: exact period L=lcm(1..W), truncated valuation law H_W, tick contact sets "
        "and plug-in entropy) and Rosette Picker (fvlt_rosette_picker_v0_2_16 exact BigInt spiral weights, naive vs fair marginal laws, and exact "
        "per-prime halving check E_naive[v_p] = (1/2) E_uniform[v_p]).",
        {
            "W": {"type": "integer", "minimum": 2, "maximum": 200, "description": "Ring count W for Rosette Automaton AutoEnt law."},
            "S": {"type": "integer", "minimum": 1, "maximum": 100000, "description": "Optional tick S for Rosette Automaton contact readout and plug-in entropy over 1..S."},
            "M": {"type": "integer", "minimum": 1, "maximum": 500, "description": "Max integer M for exact Rosette Picker naive vs fair spiral analysis."},
            "spiral_s": {"type": "integer", "minimum": 1, "description": "Optional shell s <= M for exact BigInt spiral weights L_s, w(d), W_s."},
        },
    ),
    _tool_spec(
        "AtomCoxeterWalk",
        "Exact skin rotation-system pen walk and right-angled Coxeter group W_w lift (walk_div30030_v0_8_2.html): exact lexnf reduced words, "
        "distinct skin vs lift vertices, true-loop vs folded revisits, return counts, and CAT(+1)/CAT(0)/CAT(-1) regime for any atom with 3 <= omega(N) <= 8.",
        {
            "N": {"type": "integer", "minimum": 6, "description": "Atom N with 3 <= omega(N) <= 8 (e.g. 30, 210, 720, 2310, 30030, 720720; default 30030)."},
            "steps": {"type": "integer", "minimum": 1, "maximum": 4096, "description": "Number of walk steps (default 512)."},
            "stream": {"type": "string", "enum": ["rule30", "rule150"], "description": "CA centre-pair sign stream (default 'rule30')."},
            "custom_signs": {"type": "array", "items": {"type": "integer", "enum": [-1, 1]}, "description": "Optional custom +1/-1 sign stream of length >= steps; overrides stream."},
        },
    ),
    _tool_spec(
        "CurvatureSpherePen",
        "Exact {p,q} curvature turtle across all three regimes (rule30_curvature_pen_v0_3_5.html & rule30_squeeze_sphere_pen_v0_1_15.html): "
        "CAT(+1) spherical finite flag machine & Platonic cover/Hamiltonian checks, CAT(0) exact Z[i]/Z[zeta_3] lattice walk, and CAT(-1) SU(1,1) "
        "Poincare disk turtle with hyperbolic distance and drift rate.",
        {
            "p": {"type": "integer", "minimum": 2, "maximum": 24, "description": "Face polygon sides p (default 5)."},
            "q": {"type": "integer", "minimum": 3, "maximum": 24, "description": "Vertex degree q (default 3)."},
            "steps": {"type": "integer", "minimum": 1, "maximum": 4096, "description": "Number of steps (default 200)."},
            "stream": {"type": "string", "enum": ["rule30", "rule150", "icosian"], "description": "Sign stream: 'rule30', 'rule150', or Hamilton's 'icosian' word (default 'rule30')."},
            "custom_signs": {"type": "array", "items": {"type": "integer", "enum": [-1, 1]}, "description": "Optional custom +1/-1 sign stream of length >= steps; overrides stream."},
        },
    ),
]

TOOL_HANDLERS: Dict[str, Callable[..., Dict[str, Any]]] = {
    "LeanVectorTranslator": lean_vector_translator,
    "LocalNormFibre": local_norm_fibre,
    "DirichletLFunction": dirichlet_l_function,
    "EvenShellImbalance": even_shell_imbalance,
    "RankShellTransport": rank_shell_transport,
    "LongCoreCharge": long_core_charge,
    "SignedCofactorReadout": signed_cofactor,
    "RandomPick": random_pick,
    "VirasoroReadout": virasoro_readout,
    "DualFockCRT": dual_fock_crt,
    "FockDegreewiseProjection": fock_degreewise_projection,
    "GramPairing": gram_pairing,
    "PadicCartanCosetProbe": padic_cartan_coset_probe,
    "OperatorSymmetry": operator_symmetry,
    "IndexCalculus": index_calculus,
    "Prop5_2TupleInspector": prop5_2_tuple_inspector,
    "GarciaPhaseTorus": garcia_phase_torus,
    "ScaleBudgetProbe": scale_budget_probe,
    "AlpogeCharacterProjection": alpoge_example,
    "ConductorTransfer": conductor_transfer,
    "FourierComb": engine.fourier_comb,
    "FareyFordOrbit": engine.farey_ford_orbit,
    "RamanujanSpectrum": engine.ramanujan_spectrum,
    "CrystalClip": crystal_clip,
    "MinimumRouting": minimum_routing,
    "VernierCrossSpectrum": vernier_cross_spectrum,
    "DivisorCAT0": engine.divisor_cat0,
    "KashiwaraCrystal": engine.kashiwara_crystal,
    "FactorOracleWalk": engine.factor_oracle_walk,
    "ArithmeticFourierEnergy": engine.arithmetic_fourier_energy,
    "MertensPen": pens.mertens_pen,
    "GaussPen": pens.gauss_pen,
    "CayleyHorocycleDisk": pens.cayley_horocycle_disk,
    "FractionLink": pens.fraction_link,
    "RosettePickerAutomaton": pens.rosette_picker_automaton,
    "AtomCoxeterWalk": pens.atom_coxeter_walk,
    "CurvatureSpherePen": pens.curvature_sphere_pen,
}


def _reject_nonfinite(token: str) -> None:
    raise ValueError(f"{token} is not a JSON number")


def load_json(data: str) -> Any:
    return json.loads(data, parse_float=Decimal, parse_constant=_reject_nonfinite)


def _validate_value(value: Any, spec: Dict[str, Any], path: str) -> None:
    kinds = spec["type"]
    if isinstance(kinds, str):
        kinds = [kinds]
    kind = {bool: "boolean", int: "integer", str: "string", list: "array", dict: "object",
            Decimal: "number", float: "number"}.get(type(value))
    if kind not in kinds and not (kind == "integer" and "number" in kinds):
        raise engine.ToolError("INVALID_ARGUMENT", f"{path} must have type {' or '.join(kinds)}")
    if "enum" in spec and value not in spec["enum"]:
        raise engine.ToolError("INVALID_ARGUMENT", f"{path} must be one of {spec['enum']}")
    if kind == "object":
        if "maxProperties" in spec and len(value) > spec["maxProperties"]:
            raise engine.ToolError("INVALID_ARGUMENT", f"{path} has too many properties")
        child = spec.get("additionalProperties")
        if isinstance(child, dict):
            for key, item in value.items():
                _validate_value(item, child, f"{path}.{key}")
    elif kind == "array":
        if len(value) < spec.get("minItems", 0) or ("maxItems" in spec and len(value) > spec["maxItems"]):
            raise engine.ToolError("INVALID_ARGUMENT", f"{path} has an invalid number of items")
        for i, item in enumerate(value):
            _validate_value(item, spec["items"], f"{path}[{i}]")
    elif kind in ("integer", "number"):
        if ("minimum" in spec and value < (Decimal(str(spec["minimum"])) if path in ("rho","sigma") and isinstance(value,Decimal) else spec["minimum"])) or ("maximum" in spec and value > (Decimal(str(spec["maximum"])) if path=="sigma" and isinstance(value,Decimal) else spec["maximum"])):
            raise engine.ToolError("OUT_OF_RANGE", f"{path} is outside the advertised range")


def validate_arguments(spec: Dict[str, Any], arguments: Dict[str, Any]) -> None:
    schema = spec["inputSchema"]
    extra = set(arguments) - set(schema["properties"])
    missing = set(schema["required"]) - set(arguments)
    if extra or missing:
        if spec.get('name') in ('MultiscaleSignedEnergy','ArithmeticInteractionSpectrum','ProofBudget','OrbitGuard','CombinedFourierInstrument'):
            raise engine.ToolError('INVALID_ARGUMENT','Check the documented fields.')
        raise engine.ToolError("TOOL_ARGUMENTS_INVALID", f"extra={sorted(extra)}, missing={sorted(missing)}")
    for key, value in arguments.items():
        _validate_value(value, schema["properties"][key], key)


class FVLTFourierServer:
    def __init__(self) -> None:
        self.initialized = False
        self.protocol_version = None

    def handle(self, request: Any) -> Optional[Dict[str, Any]]:
        if not isinstance(request, dict) or request.get("jsonrpc") != "2.0" or not isinstance(request.get("method"), str):
            return {"jsonrpc": "2.0", "id": None, "error": {"code": -32600, "message": "INVALID_REQUEST"}}

        method = request["method"]
        params = request.get("params", {})

        if "id" not in request:
            if method == "notifications/initialized":
                self.initialized = True
            return None

        if type(request["id"]) not in (int, str):
            return {"jsonrpc": "2.0", "id": None, "error": {"code": -32600, "message": "INVALID_REQUEST"}}
        reply: Dict[str, Any] = {"jsonrpc": "2.0", "id": request["id"]}

        if method == "initialize":
            version = params.get("protocolVersion") if isinstance(params, dict) else None
            self.protocol_version = version if version in VERSIONS else VERSIONS[0]
            self.initialized = True
            reply["result"] = {
                "protocolVersion": self.protocol_version,
                "capabilities": {"tools": {}},
                "serverInfo": {"name": "fvlt-fourier", "title": "FVLT Fourier", "version": SERVER_VERSION},
                "instructions": (
                    f"Read-only computational workbench ({len(TOOLS)} tools) for OS-backed random draws, Virasoro commutators, Hilbert examples and conductor readouts, finite index calculus, Clifford and Hopf fibres, Prop 5.2 tuples, García phase tori, arithmetic scale budgets, operator symmetries, local norm fibres with Haar scales, local Cartan and unitary computations, Hermitian pairings, dual Fock CRT energies, finite-conductor Ramanujan/Fourier analysis, "
                    "centered combs, Farey/Ford circles, Cayley horocycles, fraction links, CAT(0) divisor cube complexes, "
                    "Kashiwara crystals, Factorial Oracle walks, Mertens/Gauss pens, finite cancellation diagnostics, Rosette picker/automaton, "
                    "right-angled Coxeter atom walks, {p,q} curvature/sphere pens, and exact arithmetic Fourier energy. "
                    "Exact predicates and rational energies are accompanied by numerical geometry and diagnostics."
                ),
            }
            return reply

        if method == "ping":
            reply["result"] = {}
            return reply

        if not self.initialized:
            reply["error"] = {"code": -32000, "message": "MCP_NOT_INITIALIZED"}
            return reply

        if method == "tools/list":
            reply["result"] = {"tools": TOOLS}
            return reply

        if method == "tools/call":
            if not isinstance(params, dict):
                reply["result"] = {"content": [{"type": "text", "text": "INVALID_PARAMS"}], "isError": True}
                return reply
            name = params.get("name")
            arguments = params.get("arguments", {})
            spec = next((item for item in TOOLS if item["name"] == name), None)
            if spec is None or not isinstance(arguments, dict):
                reply["result"] = {"content": [{"type": "text", "text": "TOOL_OR_ARGUMENTS_INVALID"}], "isError": True}
                return reply
            try:
                validate_arguments(spec, arguments)
                result = TOOL_HANDLERS[name](**arguments)
                reply["result"] = {
                    "content": [{"type": "text", "text": json.dumps(result, ensure_ascii=True, allow_nan=False)}],
                    "isError": False,
                }
                if name in (
                    "OperatorSymmetry", "ScaleBudgetProbe", "GarciaPhaseTorus", "VirasoroReadout",
                    "RandomPick", "DirichletLFunction", "EvenShellImbalance", "RankShellTransport",
                    "LeanVectorTranslator", "LongCoreCharge", "SignedCofactorReadout", "VernierCrossSpectrum", "CrystalClip", "MinimumRouting",
                    "StageReplay", "FormulaAudit", "DagExport", "PairedFourier", "KnotPhase", "JEPA", "Comparator", "Rule30TernaryPen", "MultiscaleSignedEnergy", "ArithmeticInteractionSpectrum", "ProofBudget", "OrbitGuard", "CombinedFourierInstrument",
                ) and self.protocol_version and self.protocol_version >= "2025-06-18":
                    reply["result"]["structuredContent"] = result
            except engine.ToolError as exc:
                reply["result"] = {
                    "content": [{"type": "text", "text": json.dumps({"error": exc.code, "message": exc.message})}],
                    "isError": True,
                }
            except Exception as exc:
                reply["result"] = {
                    "content": [{"type": "text", "text": json.dumps({"error": "INTERNAL_ERROR", "type": type(exc).__name__})}],
                    "isError": True,
                }
            return reply

        reply["error"] = {"code": -32601, "message": "METHOD_NOT_FOUND"}
        return reply


def main() -> int:
    server = FVLTFourierServer()
    for raw_line in sys.stdin.buffer:
        if not raw_line.strip():
            continue
        try:
            if len(raw_line) > MAX_LINE_BYTES:
                raise ValueError("oversize")
            req = load_json(raw_line.decode("utf-8"))
            resp = server.handle(req)
        except Exception:
            resp = {"jsonrpc": "2.0", "id": None, "error": {"code": -32700, "message": "PARSE_ERROR"}}
        if resp is not None:
            sys.stdout.buffer.write((json.dumps(resp, ensure_ascii=True) + "\n").encode("utf-8"))
            sys.stdout.buffer.flush()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
