import pathlib,re
root=pathlib.Path(__file__).resolve().parent
parts=[(root/f).read_text().removeprefix('import Mathlib\n') for f in
       ('Relations.lean','MarkedGeometry.lean','PoleGenus.lean','Join.txt')]
data='import Mathlib\n'+'\n'.join(parts)
assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',data)
names=[]
for line in data.splitlines():
    if line.startswith('namespace '): ns=line.split()[1]
    if line.startswith('theorem '): names.append(ns+'.'+line.split()[1])
assert len(names)==len(set(names))
(root/'ScoutGeometry.lean').write_text(data)
(root/'Inspect.lean').write_text('import ScoutGeometry\n'+''.join('#print axioms '+x+'\n' for x in names))
print(len(names),'theorem queries')
