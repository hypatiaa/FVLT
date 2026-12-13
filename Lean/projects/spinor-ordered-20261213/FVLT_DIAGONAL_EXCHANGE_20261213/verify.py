from pathlib import Path
import hashlib,io,tarfile,shlex,subprocess,sys
p=Path(__file__).resolve().parent
src=p.parent/'FVLT_SQUARE_PAIRING_20261213'
assert hashlib.sha256((src/'scale.cpp').read_bytes()).hexdigest() in (src/'SCALE.txt').read_text()
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w') as t:
 for f in [src/'scale.cpp',p/'verify.cpp',p/'terms.tsv',p/'events.tsv']:
  t.add(f,arcname=f.name,recursive=False)
cmd="""set -euo pipefail
cd "$(mktemp -d /tmp/diagonal-control.XXXXXXXX)"
pwd
tar -xf -
sha256sum scale.cpp verify.cpp events.tsv terms.tsv
sed '/^int main()/,$d' scale.cpp > one.cpp
echo 'int main(){init();test(70750000000LL);}' >> one.cpp
for k in one verify; do g++ -std=c++17 -Wall -Wextra -Werror -O3 "$k.cpp" -o "$k"; done
nice -n 10 ./one | tee scale.out
nice -n 10 ./verify
"""
r=subprocess.run(['ssh','-o','BatchMode=yes','nucleus','bash -c '+shlex.quote(cmd)],input=buf.getvalue(),stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
sys.stdout.buffer.write(r.stdout)
r.check_returncode()
(p/'VERIFY.txt').write_bytes(r.stdout)
