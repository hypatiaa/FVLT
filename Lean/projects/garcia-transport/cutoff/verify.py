from pathlib import Path
import hashlib,re,subprocess,sys
p=Path(__file__).resolve().parent
log=(p/'cutoff.log').read_text()
for mod in ['ExplicitCutoff','CutoffFactors','Cutoff149']:
 b=(p/(mod+'.lean')).read_bytes()
 assert 'compile '+mod+' PASS SHA-256 '+hashlib.sha256(b).hexdigest() in log
 assert 'leanchecker '+mod+': PASS' in log
 names=re.findall(r'^theorem (\w+)',b.decode(),re.M)
 assert 'PASS '+mod+' '+str(len(names)) in log
 for n in names:
  m=re.search("'AtlasPairs."+n+r"' depends on axioms: \[(.*?)\]",log)
  assert m and set(m[1].split(', ')) <= {'propext','Classical.choice','Quot.sound'}
 print(mod,len(names),'PASS')
assert subprocess.check_output([sys.executable,p/'check_cutoff.py'],text=True).splitlines()==(p/'results.txt').read_text().splitlines()
print('Integer output PASS')
