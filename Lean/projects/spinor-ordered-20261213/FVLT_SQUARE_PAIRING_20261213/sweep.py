from pathlib import Path
import subprocess,shlex,sys
here=Path(__file__).resolve().parent
cmd="""set -euo pipefail
cd "$(mktemp -d /tmp/square-sweep.XXXXXXXX)"
cat > sweep.cpp
sha256sum sweep.cpp
g++ --version | head -1
g++ -std=c++17 -O3 -Wall -Wextra -Werror sweep.cpp -o sweep
nice -n 10 ./sweep
"""
r=subprocess.run(['ssh','-o','BatchMode=yes','nucleus','bash -c '+shlex.quote(cmd)],input=(here/'sweep.cpp').read_bytes(),stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
sys.stdout.buffer.write(r.stdout)
if not r.returncode:(here/'SWEEP.txt').write_bytes(r.stdout)
sys.exit(r.returncode)
