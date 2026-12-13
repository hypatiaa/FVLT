"""Build the standalone ZIP using the reviewed FVLT files only."""
import hashlib
from pathlib import Path
import zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NAME = "hermes-fvlt-0.22.1"
GUIDES = "arithmetic cancellation exploration formalization fourier geometry operators".split()
CORE = ".gitattributes README.md build.py check.py examples.json install.py requirements.txt server.sha256 test_install.py".split()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def files():
    result = {}
    for row in (HERE / "server.sha256").read_text(encoding="utf-8").splitlines():
        expected, name = row.split("  ", 1)
        if not (name in ("LICENSE", "NOTICE") or name.startswith("tools/fvlt-fourier/")):
            raise ValueError(name)
        path = ROOT / name
        if not path.resolve().is_relative_to(ROOT) or ".." in path.parts or path.is_symlink():
            raise ValueError(name)
        data = path.read_bytes()
        if sha(data) != expected and path.suffix != ".gz":
            data = data.replace(b"\r\n", b"\n")
        if sha(data) != expected:
            raise ValueError(f"Changed upstream file {name}. Use the matching checkout.")
        result[name] = data
    if len(result) != 143:
        raise ValueError("Expected 141 server files, LICENSE and NOTICE")
    for name in CORE + [f"guides/fvlt-{g}/SKILL.md" for g in GUIDES]:
        path = HERE / name
        if path.is_symlink() or not path.resolve().is_relative_to(HERE):
            raise ValueError(name)
        result["tools/hermes-fvlt/"+name] = path.read_bytes().replace(b"\r\n", b"\n")
    result["README.md"] = b"# FVLT Fourier for Hermes Agent\n\nOpen [the setup guide](tools/hermes-fvlt/README.md). Keep both tools folders together.\n"
    result["SHA256SUMS"] = "".join(f"{sha(v)}  {k}\n" for k, v in sorted(result.items())).encode()
    return result


if __name__ == "__main__":
    entries = files()
    output = Path(NAME + ".zip")
    with zipfile.ZipFile(output, "w") as z:
        for name, data in sorted(entries.items()):
            meta = zipfile.ZipInfo(NAME+"/"+name, (2026, 12, 13, 0, 0, 0))
            meta.create_system = 3
            meta.external_attr = 0o100644 << 16
            z.writestr(meta, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    line = f"{sha(output.read_bytes())}  {output.name}\n"
    output.with_suffix(".zip.sha256").write_bytes(line.encode())
    print(line, end="")
