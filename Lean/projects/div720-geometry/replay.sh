set -eu
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=2
src=$(cd "$(dirname "$0")" && pwd)
project=${MATHLIB_PROJECT:?Set MATHLIB_PROJECT to the pinned Lake project}
export ELAN_TOOLCHAIN=$(cat "$project/lean-toolchain")
export LEAN_PATH=$(find "$project/.lake/packages" -maxdepth 5 -path "*/.lake/build/lib/lean" -type d | paste -sd:)
cd "$src"
sha256sum -c SOURCES.sha256
work=$(mktemp -d)
echo "$work"
cp *.lean *.py Join.txt "$work/"
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH"
lean --version
git -C "$project/.lake/packages/mathlib" rev-parse HEAD
python3 assemble.py
cmp ScoutGeometry.lean "$src/ScoutGeometry.lean"
python3 exact.py
python3 verify.py
python3 audit.py
for mod in ScoutGeometry Projective Spaces Bridge Orders Infinity; do
 echo "lean -DwarningAsError=true -o $mod.olean $mod.lean"
 lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
 echo "leanchecker $mod"
 leanchecker "$mod"
 echo "PASS $mod"
done
lean -DwarningAsError=true Audit.lean >axioms.txt
cat axioms.txt
python3 - <<'PY'
from pathlib import Path
import re
queries=Path('Audit.lean').read_text().splitlines()[1:]
results=Path('axioms.txt').read_text().splitlines()
assert len(queries)==len(results)>35
for q,r in zip(queries,results):
 n=q.split()[-1]
 assert r.startswith("'"+n+"' "),r
 if 'does not depend on any axioms' in r:continue
 assert set(re.search(r'\[(.*)\]',r)[1].split(', ')) <= {'propext','Classical.choice','Quot.sound'},r
print('PASS',len(results),'axiom reports')
PY
echo 'REPLAY PASS'
