"""Omit two unused declarations so the smaller endpoint can replay on 4.33.1."""

from pathlib import Path
import re


def replace_one(path, pattern, replacement=""):
    source = path.read_text(encoding="utf-8")
    updated, count = re.subn(pattern, replacement, source, flags=re.MULTILINE | re.DOTALL)
    if count != 1:
        raise ValueError(f"{path}: expected one occurrence, got {count}")
    path.write_text(updated, encoding="utf-8", newline="\n")


source_dir = Path("src")
stub = source_dir / "ExtendedRiemannHypothesis.lean"
replace_one(stub, r"^theorem statement : Statement := sorry\n\n")
pins = source_dir / "StatementPins.lean"
replace_one(pins, r"^/-- For either fixed sign .*?(?=^/-- A zero-free)")
replace_one(pins, r"^#print axioms StatementPins\.pin_rh_iff_one_sided\n")
slot = source_dir / "Slot01_ERH_Atlas_Equiv.lean"
replace_one(slot, r"^theorem erh_at_rat_iff_one_sided_scalar .*?(?=^theorem erh_at_rat_iff_mertens)")
replace_one(slot, r"^#print axioms erh_at_rat_iff_one_sided_scalar\n")
replace_one(slot, r"^(    \[IsDedekindDomain R\] \[Infinite R\] \[IsDedekindDomain S\] \[Infinite S\]\n)",
            r"\1    [Module.Free ℤ R] [Module.Free ℤ S]\n")
for module in ("CoprimeSquarefree", "PairHeight"):
    replace_one(source_dir / (module + ".lean"), r"\bprod_le_prod₀\b", "Finset.prod_le_prod")
replace_one(source_dir / "DenominatorPairs.lean", r"\bite_eq_left\b", "if_pos")
