"""Locate the Node runtime used by the two shell instruments."""
import os
from pathlib import Path
import shutil


def shell_node():
    configured = os.environ.get("FVLT_NODE")
    if not configured:
        path_file = Path.home() / ".config" / "fvlt-fourier" / "node-path"
        if path_file.is_file():
            configured = path_file.read_text(encoding="utf-8").strip()
    return shutil.which(configured or "node")
