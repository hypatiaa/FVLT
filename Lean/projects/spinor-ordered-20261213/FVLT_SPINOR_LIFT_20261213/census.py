from pathlib import Path
import subprocess, shlex, sys
here=Path(__file__).resolve().parent
script=r"""
set -euo pipefail
w=$(mktemp -d /tmp/fvlt-cofactors.XXXXXXXX)
cd "$w"
cat > census.cpp
sha256sum census.cpp >&2
g++ -std=c++17 -O3 -Wall -Wextra -Werror census.cpp -o census
./census
"""
p=subprocess.run(['ssh','-o','BatchMode=yes','-o','StrictHostKeyChecking=yes','nucleus','bash -c '+shlex.quote(script)],input=(here/'census.cpp').read_bytes(),capture_output=True)
sys.stdout.buffer.write(p.stderr)
if not p.returncode:
 (here/'CELLS.tsv').write_bytes(p.stdout)
 (here/'SUMMARY.tsv').write_bytes(p.stderr)
sys.exit(p.returncode)
