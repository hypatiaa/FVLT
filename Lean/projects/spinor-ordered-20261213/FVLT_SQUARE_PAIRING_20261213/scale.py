from pathlib import Path
import subprocess,shlex,sys
here=Path(__file__).resolve().parent
cmd="""set -euo pipefail
cd "$(mktemp -d /tmp/square-scale.XXXXXXXX)"
cat > scale.cpp
sha256sum scale.cpp
g++ --version | head -1
g++ -std=c++17 -O3 -Wall -Wextra -Werror scale.cpp -o scale
nice -n 10 ./scale
"""
r=subprocess.run(['ssh','-o','BatchMode=yes','nucleus','bash -c '+shlex.quote(cmd)],input=(here/'scale.cpp').read_bytes(),stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
sys.stdout.buffer.write(r.stdout)
if not r.returncode:(here/'SCALE.txt').write_bytes(r.stdout)
sys.exit(r.returncode)
