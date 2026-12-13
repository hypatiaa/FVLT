from pathlib import Path
import subprocess,shlex,hashlib,tarfile,io,sys
root=Path(__file__).resolve().parent
pin=root.parent/'FVLT_SQUARE_PAIRING_20261213'
files=[pin/'diagonal.cpp',root/'exchange.py']
assert hashlib.sha256(files[0].read_bytes()).hexdigest() in (pin/'DIAGONAL.txt').read_text()
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w') as archive:
 for f in files:archive.add(f,arcname=f.name,recursive=False)
cmd="""set -euo pipefail
cd "$(mktemp -d /tmp/fvlt-exchange.XXXXXXXX)"
pwd
tar -xf -
sha256sum diagonal.cpp exchange.py
g++ -O3 -Wall -Wextra -Werror -std=c++17 diagonal.cpp -o diagonal
nice -n 10 ./diagonal | tee rows
nice -n 10 python3 -Bu exchange.py
sha256sum events.tsv terms.tsv
"""
def call(cmd,data=None):return subprocess.run(['ssh','-o','BatchMode=yes','nucleus','bash -c '+shlex.quote(cmd)],input=data,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
r=call(cmd,buf.getvalue())
sys.stdout.buffer.write(r.stdout)
r.check_returncode()
w=r.stdout.decode().splitlines()[0]
assert w.startswith('/tmp/fvlt-exchange.') and w.split('.')[-1].isalnum()
for file in ['events.tsv','terms.tsv']:
 a=call('cat '+shlex.quote(w+'/'+file))
 a.check_returncode()
 assert hashlib.sha256(a.stdout).hexdigest() in r.stdout.decode()
 (root/file).write_bytes(a.stdout)
(root/'NATIVE.txt').write_bytes(r.stdout)
