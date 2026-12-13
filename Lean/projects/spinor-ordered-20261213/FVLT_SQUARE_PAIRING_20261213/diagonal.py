from pathlib import Path
import subprocess,shlex,sys
here=Path(__file__).resolve().parent
cmd="""set -euo pipefail
cd "$(mktemp -d /tmp/square-diagonal.XXXXXXXX)"
cat > diagonal.cpp
sha256sum diagonal.cpp
g++ --version | head -1
g++ -std=c++17 -O3 -Wall -Wextra -Werror diagonal.cpp -o diagonal
nice -n 10 ./diagonal
"""
r=subprocess.run(['ssh','-o','BatchMode=yes','nucleus','bash -c '+shlex.quote(cmd)],input=(here/'diagonal.cpp').read_bytes(),stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
sys.stdout.buffer.write(r.stdout)
if not r.returncode:(here/'DIAGONAL.txt').write_bytes(r.stdout)
sys.exit(r.returncode)
