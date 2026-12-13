import subprocess,sys
from pathlib import Path
here=Path(__file__).resolve().parent
r=subprocess.run(['ssh','-o','BatchMode=yes','-o','StrictHostKeyChecking=yes','nucleus','python3 -B -'],input=(here/'witness.py').read_bytes(),stdout=subprocess.PIPE)
sys.stdout.buffer.write(r.stdout)
if not r.returncode:(here/'WITNESS.txt').write_bytes(r.stdout)
sys.exit(r.returncode)
