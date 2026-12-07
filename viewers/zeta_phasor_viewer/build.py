"""Inline zeta-core.js and energy-core.js into the template -> zeta_phasor_viewer.html, and write SHA256SUMS.txt."""
import hashlib
from pathlib import Path
d = Path(__file__).resolve().parent
tpl = (d / "viewer.template.html").read_text(encoding="utf-8")
core = (d / "zeta-core.js").read_text(encoding="utf-8")
energy = (d / "energy-core.js").read_text(encoding="utf-8")
assert tpl.count("/*ZETA_CORE*/") == 1 and tpl.count("/*ENERGY_CORE*/") == 1
(d / "zeta_phasor_viewer.html").write_text(tpl.replace("/*ZETA_CORE*/", core).replace("/*ENERGY_CORE*/", energy),
                                           encoding="utf-8", newline="\n")
names = ["zeta-core.js", "energy-core.js", "viewer.template.html", "build.py", "make_reference.py", "reference_mpmath.json",
         "test-core.cjs", "make_energy_reference.py", "reference_energy.json", "test-energy.cjs", "make_reference_zeta.py", "reference_zeta.json", "test-zeta.cjs", "zeta_phasor_viewer.html"]
(d / "SHA256SUMS.txt").write_text("".join(f"{hashlib.sha256((d / n).read_bytes()).hexdigest()}  {n}\n" for n in names),
                                  encoding="utf-8", newline="\n")
print("built")
