from pathlib import Path
import re
mods='ScoutGeometry Projective Spaces Bridge Orders Infinity'.split()
names=[]
for mod in mods:
 text=Path(mod+'.lean').read_text()
 assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',text)
 for line in text.splitlines():
  if line.startswith('namespace '):ns=line.split()[1]
  if line.startswith('theorem '): names.append(ns+'.'+line.split()[1])
assert len(names)==len(set(names))
Path('Audit.lean').write_text('import Infinity\n'+''.join('#print axioms '+n+'\n' for n in names))
print(len(names),'theorems')

