"""Bounded Dirichlet L-function readout. Sage is only needed for this tool."""
from decimal import Decimal
from importlib.util import find_spec
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from engine import ToolError


MAX_CUTOFF = 100000
PROPERTIES = {
    "character": {"type": "string", "enum": ["chi4", "principal3"], "default": "chi4"},
    "smooth_scales": {"type": "array", "minItems": 1, "maxItems": 8,
                      "items": {"type": "integer", "minimum": 1, "maximum": 5000},
                      "description": "For principal3, enclose the exponential sum at each integer scale X (prefix N=48X)."},
    "s_re": {"type": "number", "minimum": 0, "maximum": 8, "default": 2},
    "s_im": {"type": "number", "minimum": -100, "maximum": 100, "default": 0},
    "cutoffs": {"type": "array", "minItems": 1, "maxItems": 16,
                "items": {"type": "integer", "minimum": 1, "maximum": MAX_CUTOFF}},
    "precision_bits": {"type": "integer", "minimum": 53, "maximum": 256, "default": 96},
}


def _coordinate(value, low, high):
    if isinstance(value, bool) or not isinstance(value, (int, float, Decimal)):
        raise ToolError("INVALID_ARGUMENT", "s_re and s_im must be JSON numbers")
    x = Decimal(str(value))
    if not x.is_finite() or not low <= x <= high:
        raise ToolError("OUT_OF_RANGE", "spectral coordinate outside supported range")
    if x.is_zero():
        return "0"
    if x.adjusted() < -300 or len(x.as_tuple().digits) > 80:
        raise ToolError("OUT_OF_RANGE", "use at most 80 digits and modulus at least 1e-300 per nonzero coordinate")
    return format(x, "f")


def _sage_command():
    worker = ["-B", str(Path(__file__).with_name("dirichlet_l_worker.py"))]
    configured = os.environ.get("FVLT_SAGE_PYTHON")
    if configured:
        return [configured, *worker]
    if find_spec("sage") and find_spec("sage.all"):
        return [sys.executable, *worker]
    sage = shutil.which("sage")
    if sage:
        return [sage, "-python", *worker]
    host_file = Path.home() / ".config/fvlt-fourier/sage-ssh-host"
    if host_file.is_file():
        host = host_file.read_text(encoding="ascii").strip()
        if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]{0,252}", host):
            raise ToolError("SAGE_UNAVAILABLE", "Invalid configured Sage SSH host alias")
        return ["ssh", "-T", "-o", "BatchMode=yes", "-o", "ConnectTimeout=8", "--",
                host, ".local/bin/fvlt-chi4-sage"]
    raise ToolError("SAGE_UNAVAILABLE", "Run the server with Sage Python, install sage on PATH, or set FVLT_SAGE_PYTHON to a Sage Python executable.")


def dirichlet_l_function(character="chi4", s_re=2, s_im=0, cutoffs=None, precision_bits=96, smooth_scales=None):
    if character not in ("chi4", "principal3"):
        raise ToolError("INVALID_ARGUMENT", "Supported characters: chi4 and principal3")
    if smooth_scales is not None:
        if character != "principal3":
            raise ToolError("INVALID_ARGUMENT", "smooth_scales requires principal3")
        if (not isinstance(smooth_scales, list) or not 1 <= len(smooth_scales) <= 8
                or any(type(x) is not int or not 1 <= x <= 5000 for x in smooth_scales)):
            raise ToolError("OUT_OF_RANGE", "Supply 1 to 8 integer smooth_scales from 1 to 5000")
    if cutoffs is None:
        cutoffs = [10, 100, 1000]
    if (not isinstance(cutoffs, list) or not 1 <= len(cutoffs) <= 16
            or any(type(x) is not int or not 1 <= x <= MAX_CUTOFF for x in cutoffs)):
        raise ToolError("OUT_OF_RANGE", "Supply 1 to 16 integer cutoffs from 1 to 100000")
    if type(precision_bits) is not int or not 53 <= precision_bits <= 256:
        raise ToolError("OUT_OF_RANGE", "precision_bits must be an integer from 53 to 256")
    request = {"s_re": _coordinate(s_re, 0, 8), "s_im": _coordinate(s_im, -100, 100),
               "cutoffs": cutoffs, "precision_bits": precision_bits, "character": character}
    if smooth_scales is not None:
        request["smooth_scales"] = smooth_scales
    command = _sage_command()
    try:
        proc = subprocess.run(command, input=json.dumps(request), text=True, capture_output=True, timeout=75)
    except OSError as exc:
        raise ToolError("SAGE_UNAVAILABLE", "Cannot start the configured Sage runtime") from exc
    except subprocess.TimeoutExpired as exc:
        raise ToolError("SAGE_TIMEOUT", "Sage exceeded the 75-second calculation limit") from exc
    if proc.returncode:
        if "No module named 'sage" in proc.stderr:
            raise ToolError("SAGE_UNAVAILABLE", "The selected Python has no Sage installation")
        raise ToolError("SAGE_EVALUATION_FAILED", "Sage could not evaluate this input")
    result = json.loads(proc.stdout)
    if result.get("character") != character or (smooth_scales is not None and "smoothed" not in result):
        raise ToolError("SAGE_WORKER_MISMATCH", "The configured Sage worker does not support this request")
    return result
