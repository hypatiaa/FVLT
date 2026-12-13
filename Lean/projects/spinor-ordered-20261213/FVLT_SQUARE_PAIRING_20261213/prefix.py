from pathlib import Path
import subprocess,shlex,sys
here=Path(__file__).resolve().parent
cmd="""set -euo pipefail
cd "$(mktemp -d /tmp/square-prefix.XXXXXXXX)"
cat > prefix.cpp
sha256sum prefix.cpp
g++ --version | head -1
g++ -std=c++17 -O3 -Wall -Wextra -Werror prefix.cpp -o prefix
nice -n 10 ./prefix
"""
r=subprocess.run(['ssh','-o','BatchMode=yes','nucleus','bash -c '+shlex.quote(cmd)],input=(here/'prefix.cpp').read_bytes(),stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
sys.stdout.buffer.write(r.stdout)
if not r.returncode:(here/'PREFIX.txt').write_bytes(r.stdout)
sys.exit(r.returncode)
