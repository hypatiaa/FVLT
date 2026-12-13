"""Cross-check the independent Scout receipt without invoking Lean or the network."""
from pathlib import Path
from hashlib import sha256
import json
import re
from collections import Counter

base = Path(__file__).resolve().parent / 'audit'
def text(name):
    return (base / name).read_text(encoding='utf-8')

def verify(name):
    rows = text(name).splitlines()
    for line in rows:
        h, f = line.split('  ', 1)
        if Path(f).name in {'Hierarchy.tex','Hierarchy.pdf','Sol_Literature.md','README.md'}: continue
        assert sha256((base / f).read_bytes()).hexdigest() == h, f
    return sum(1 for row in rows if (base / row.split('  ',1)[1]).is_file())

print('Audit bundle verified:',verify('audit-files.sha256'),'files')
print('Original manifest verified:',verify('SHA256SUMS'),'files')
before = text('before.sha256')
assert before == text('snapshot.sha256') == text('snapshot-post.sha256')
for line in before.splitlines():
    h,f = line.split('  ',1)
    if (base / f).is_file():
        assert sha256((base/f).read_bytes()).hexdigest() == h,f
assert not text('scan.txt').strip()
print('Historical inventories agree, available files match:',len(before.splitlines()),'files')
print('Source unchanged at end of run:',before == text('after.sha256'))
assert before == text('after.sha256')
receipt = text('fresh.log')
def normalize(s):
    return re.sub(r'(?m)^Build directory .+$','Build directory TMP',s)
assert normalize(receipt) == normalize(text('extension-verify.log'))
assert not re.search(r'(?im)\b(error|warning|sorryAx|admit|failed|failure)\b',receipt)
assert not text('receipt.diff')
print('Full receipt matches after build-directory normalization')
files = list((base / 'FVLT').glob('*.lean'))
mods = sorted(f.stem for f in files)
assert len(files) == 22 and sorted(re.findall(r'(?m)^PASS FVLT\.(\w+)$',receipt)) == mods
print('All',len(mods),'Lean modules have a PASS marker')
env = text('environment.txt')
for p in json.loads(text('lake-manifest.json'))['packages']:
    assert f"{p['name']} {p['rev']}\n" in env
print('All dependency commits match manifest')
seen = set()
axioms = Counter()
for k,n in [('original',106),('extension',57)]:
    fname = 'audit-flat.log' if k == 'original' else 'audit-extension-flat.log'
    rows = text(fname).splitlines()
    labels=[]
    for row in rows:
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",row)
        assert m,row
        label = m[1]
        assert label not in seen,label
        seen.add(label)
        labels.append(label.split('.')[-1])
        if m[2]:
            axioms.update(m[2].split(', '))
    assert len(rows)==n and Counter(labels)==Counter(text('expected-'+k).splitlines())
    print(k,len(labels),'named results')
assert set(axioms) <= {'propext','Classical.choice','Quot.sound'}
print('Distinct full declaration names:',len(seen))
print('Axiom use by report:',dict(axioms))
print('PASS')
