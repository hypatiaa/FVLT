"""Command-line interface for the FVLT Fourier math and pen tools.

Examples:
  python -B cli.py list
  python -B cli.py dual_fock_crt --json '{"n1":720,"n2":1001,"modes1":[[1,1,0]],"modes2":[[1,1,0]]}'
  python -B cli.py mertens_pen --json '{"N": 30, "include_franel_walk": true}'
  python -B cli.py gauss_pen --json '{"q": 13, "weight": "leg"}'
  python -B cli.py atom_coxeter_walk --json '{"N": 30030, "steps": 512}'
  python -B cli.py curvature_sphere_pen --json '{"p": 5, "q": 3, "steps": 20, "stream": "icosian"}'
"""

from __future__ import annotations

import argparse
import json
import sys
from typing import Any, Callable, Dict

import engine
import pens
from mcp_server import SERVER_VERSION, TOOLS, TOOL_HANDLERS, load_json, validate_arguments
from random_pick import random_pick
from transfer import conductor_transfer
from alpoge_example import alpoge_example
from fock_projection import fock_degreewise_projection
from dual_fock import dual_fock_crt
from gram_pairing import gram_pairing
from local_norm_fibre import local_norm_fibre
from dirichlet_l import dirichlet_l_function
from even_shell import even_shell_imbalance
from rank_transport import rank_shell_transport
from long_core_charge import long_core_charge
from signed_cofactor import signed_cofactor
from padic_cartan import padic_cartan_coset_probe
from operator_symmetry import operator_symmetry
from scale_budget import scale_budget_probe
from index_tool import index_calculus
from virasoro_readout import virasoro_readout
from prop5_2_tuple_inspector import prop5_2_tuple_inspector
from garcia_torus import garcia_phase_torus
from lean_vector_tool import lean_vector_translator

DISPATCH: Dict[str, Callable[..., Dict[str, Any]]] = {
    "lean_vector_translator": lean_vector_translator,
    "rank_shell_transport": rank_shell_transport,
    "long_core_charge": long_core_charge,
    "signed_cofactor_readout": signed_cofactor,
    "even_shell_imbalance": even_shell_imbalance,
    "dirichlet_l_function": dirichlet_l_function,
    "local_norm_fibre": local_norm_fibre,
    "random_pick": random_pick,
    "virasoro_readout": virasoro_readout,
    "index_calculus": index_calculus,
    "prop5_2_tuple_inspector": prop5_2_tuple_inspector,
    "garcia_phase_torus": garcia_phase_torus,
    "scale_budget_probe": scale_budget_probe,
    "operator_symmetry": operator_symmetry,
    "padic_cartan_coset_probe": padic_cartan_coset_probe,
    "gram_pairing": gram_pairing,
    "dual_fock_crt": dual_fock_crt,
    "fock_degreewise_projection": fock_degreewise_projection,
    "alpoge_character_projection": alpoge_example,
    "conductor_transfer": conductor_transfer,
    "fourier_comb": engine.fourier_comb,
    "farey_ford_orbit": engine.farey_ford_orbit,
    "ramanujan_spectrum": engine.ramanujan_spectrum,
    "divisor_cat0": engine.divisor_cat0,
    "kashiwara_crystal": engine.kashiwara_crystal,
    "factor_oracle_walk": engine.factor_oracle_walk,
    "arithmetic_fourier_energy": engine.arithmetic_fourier_energy,
    "mertens_pen": pens.mertens_pen,
    "gauss_pen": pens.gauss_pen,
    "cayley_horocycle_disk": pens.cayley_horocycle_disk,
    "fraction_link": pens.fraction_link,
    "rosette_picker_automaton": pens.rosette_picker_automaton,
    "atom_coxeter_walk": pens.atom_coxeter_walk,
    "curvature_sphere_pen": pens.curvature_sphere_pen,
}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=f"FVLT Fourier v{SERVER_VERSION} exact math & pen CLI")
    parser.add_argument("tool", choices=["list", "panel", *DISPATCH.keys()])
    parser.add_argument("--port", type=int, default=0, help="Loopback port for the interactive panel (default: auto)")
    parser.add_argument("--json", dest="json_args", default="{}", help="JSON object of tool arguments")
    args = parser.parse_args(argv)

    if args.tool == "panel":
        from panel import serve
        if not 0 <= args.port <= 65535:
            parser.error("port must be between 0 and 65535")
        serve(args.port)
        return 0

    if args.tool == "list":
        print(json.dumps({"name": "fvlt-fourier", "title": "FVLT Fourier", "version": SERVER_VERSION, "count": len(DISPATCH), "tools": list(DISPATCH.keys())}, indent=2))
        return 0

    try:
        kwargs = load_json(args.json_args)
        if not isinstance(kwargs, dict):
            raise engine.ToolError("INVALID_ARGUMENT", "--json must decode to a JSON object")
        spec = next(item for item in TOOLS if TOOL_HANDLERS[item["name"]] is DISPATCH[args.tool])
        validate_arguments(spec, kwargs)
        result = DISPATCH[args.tool](**kwargs)
        print(json.dumps(result, indent=2, allow_nan=False))
        return 0
    except engine.ToolError as exc:
        print(json.dumps({"error": exc.code, "message": exc.message}, indent=2), file=sys.stderr)
        return 2
    except (TypeError, ValueError) as exc:
        print(json.dumps({"error": "INVALID_ARGUMENTS", "message": str(exc)}, indent=2), file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
