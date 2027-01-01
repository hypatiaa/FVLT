"""Signed conductor-six check on the peak PrimeDepth window. Run next to depth210.py."""
import contextlib,io,runpy
from pathlib import Path
with contextlib.redirect_stdout(io.StringIO()):
 d=runpy.run_path(str(Path(__file__).with_name('depth210.py')))
a=1175313
for flip in (False,True):
 U=V=0
 for q,xs in d['owners'].items():
  b=[x for x in xs if a<=x<a+8192]
  sign=-1 if flip and sum(int(d['mu'][x]) for x in b)<0 else 1
  U+=sign*sum(int(d['mu'][x]) for x in b if x%6==1)
  V+=sign*sum(int(d['mu'][x]) for x in b if x%6==5)
 print(flip,U,V,U+V,U-V,(U+V)**2-2551,(U*U+V*V-U*V))
