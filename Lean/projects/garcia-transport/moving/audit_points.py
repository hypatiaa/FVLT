from check_cutoff import *
from pathlib import Path
import hashlib,csv
for line in Path("frozen.sha256").read_text().splitlines():
    h,name=line.split()
    assert hashlib.sha256(Path(name).read_bytes()).hexdigest()==h
assert hashlib.sha256(Path('Moving.lean').read_bytes()).hexdigest() in Path('moving.log').read_text()
for name in ['points.csv','holdout.csv']:
    for row in csv.DictReader(open(name)):
        b=int(row['height'])
        if b not in [92149,93335,106841,400000,400001,1000000]: continue
        l,h=coeff_enclosure(b,*sieve(b))
        assert int(row['T_lo' if name=='points.csv' else 'Tlow'])<=l<=h<=int(row['T_hi' if name=='points.csv' else 'Thigh'])
        if b==93335:assert l*10**6>=-273689*S
        print(b,'PASS',l,h,flush=True)
