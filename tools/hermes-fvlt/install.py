"""Preview, install or restore the Hermes FVLT integration for one explicit profile."""
import argparse
from copy import deepcopy
import hashlib
from io import StringIO
import json
import os
from pathlib import Path
import stat
import tempfile

from check import KEY, require, settings, stdio


def digest(data):
    return hashlib.sha256(data).hexdigest()


def merge(raw, config):
    from ruamel.yaml import YAML
    from ruamel.yaml.scalarstring import DoubleQuotedScalarString

    def quoted(value):
        if isinstance(value, str):
            return DoubleQuotedScalarString(value)
        if isinstance(value, list):
            return [quoted(v) for v in value]
        if isinstance(value, dict):
            return {k: quoted(v) for k, v in value.items()}
        return value

    yaml = YAML(typ="rt")
    yaml.preserve_quotes = True
    yaml.width = 4096
    yaml.line_break = "\r\n" if b"\r\n" in raw else "\n"
    data = yaml.load(raw.decode("utf-8-sig"))
    if data is None:
        require(not raw.strip(), "Empty YAML document with comments or directives. Use manual setup.")
        data = {}
    require(isinstance(data, dict), "Expected a YAML mapping")
    before = deepcopy(data)
    servers = data.setdefault("mcp_servers", {})
    skills = data.setdefault("skills", {})
    require(isinstance(servers, dict) and isinstance(skills, dict), "Expected server and skill mappings")
    dirs = skills.setdefault("external_dirs", [])
    require(isinstance(dirs, list), "skills.external_dirs must be a list")
    server = config["mcp_servers"][KEY]
    guide = config["skills"]["external_dirs"][0]
    require(KEY not in servers or servers[KEY] == server,
            "Existing fvlt-fourier entry differs. Review it manually with preview.")
    if KEY not in servers:
        servers[KEY] = quoted(server)
    if guide not in dirs:
        dirs.append(quoted(guide))
    if data == before:
        return raw
    buf = StringIO()
    yaml.dump(data, buf)
    updated = buf.getvalue().encode("utf-8")
    if raw.startswith(b"\xef\xbb\xbf"):
        updated = b"\xef\xbb\xbf" + updated
    # Compare independent plain values to catch changes through YAML aliases.
    safe = YAML(typ="safe")
    expected = safe.load(raw) or {}
    expected["mcp_servers"] = dict(expected.get("mcp_servers", {}), **{KEY: server})
    old_skills = expected.get("skills", {})
    previous = list(old_skills.get("external_dirs", []))
    expected["skills"] = dict(old_skills, external_dirs=previous if guide in previous else previous+[guide])
    require(safe.load(updated) == expected, "Other settings would change. Use manual setup.")
    return updated


def replace(cfg, original, new):
    mode = stat.S_IMODE(cfg.stat().st_mode)
    with tempfile.NamedTemporaryFile(dir=cfg.parent, delete=False) as f:
        temp = Path(f.name)
        try:
            f.write(new)
            f.flush()
            os.fsync(f.fileno())
        except BaseException:
            f.close()
            temp.unlink(missing_ok=True)
            raise
    try:
        if os.name != "nt":
            os.chmod(temp, mode & 0o600)
        require(cfg.read_bytes() == original, "Profile changed during setup. No replacement.")
        os.replace(temp, cfg)
    finally:
        temp.unlink(missing_ok=True)


def edit(home, undo=False):
    cfg = home / "config.yaml"
    backup = home / ".fvlt-config.backup"
    stamp = home / ".fvlt-install.json"
    require(cfg.is_file() and not any(p.is_symlink() for p in (cfg, backup, stamp)),
            "Use an initialized Hermes profile with a regular config.yaml and no linked setup files.")
    raw = cfg.read_bytes()
    if undo:
        state = json.loads(stamp.read_text(encoding="utf-8"))
        previous = backup.read_bytes()
        require(digest(previous) == state["original"] and digest(raw) == state["installed"],
                "Config or backup changed. Restore the FVLT entries manually to preserve later edits.")
        replace(cfg, raw, previous)
        backup.unlink()
        stamp.unlink()
        print("Restored the original config.yaml. Restart Hermes.")
        return
    new = merge(raw, settings())
    if raw == new:
        print("Already configured. No changes.")
        return
    require(not backup.exists() and not stamp.exists(), "Existing FVLT backup. Review before installing.")
    stdio(False)
    # Store the original only in this profile. It may contain credentials.
    with open(backup, "xb", opener=lambda p, f: os.open(p, f, 0o600)) as out:
        out.write(raw)
        out.flush()
        os.fsync(out.fileno())
    with stamp.open("x", encoding="utf-8") as out:
        json.dump({"original": digest(raw), "installed": digest(new)}, out)
    replace(cfg, raw, new)
    print("Configured FVLT. Keep this folder in place and restart Hermes.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=("preview", "install", "undo"), nargs="?", default="preview")
    p.add_argument("--home", type=Path, help="Hermes profile directory containing config.yaml")
    args = p.parse_args()
    if args.action == "preview":
        print(json.dumps(settings(), indent=2))
    elif not args.home:
        p.error("--home is required for install and undo")
    else:
        try:
            edit(args.home.expanduser().resolve(), args.action == "undo")
        except (OSError, RuntimeError, ImportError, ValueError) as exc:
            raise SystemExit(str(exc))
        except Exception as exc:
            # A YAML parser error can contain unredacted configuration values.
            raise SystemExit("Setup stopped. Check YAML and dependencies (" + type(exc).__name__ + ").")
