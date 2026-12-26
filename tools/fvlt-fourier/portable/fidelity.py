"""Definition checks for FVLT. No model-generated code is executed."""
import hashlib, json, math
from pathlib import Path

FULL = 'WindCap.supp/v1'
DIV = 'WindCap.supp/divisor-only'
SOURCE = '1688c5f9a3a733d511edd2fc7544a4e563b62ffa9bbd4ed9dddda5bb82eb558b'
CASES = [(62,7),(1024,5),(6561,7),(30030,5),(36,5),(12,5),(900,1)]

def digest(x):
    return hashlib.sha256(json.dumps(x,sort_keys=True,separators=(',',':')).encode()).hexdigest()

def row(x,d,mode):
    h = math.isqrt(3*x)
    def good(n):
        return math.gcd(n,6)==1 and all(n%(i*i) for i in range(2,math.isqrt(n)+1))
    return [e for e in range(d+1,h+1) if good(d) and good(e) and d*e>h
            and (mode==FULL or x%e==0)]

def reference(x,d):
    # Separate square sieve and squared inequalities. No divisibility by x.
    limit = math.isqrt(3*x)
    bad = {n for m in range(2,limit+1) for n in range(m*m,limit+1,m*m)}
    ok = {k for k in range(1,limit+1) if k%6 in (1,5) and k not in bad}
    return sorted(e for e in ok if d in ok and d<e and (d*e)**2>3*x)

def validate_row(probe):
    if not isinstance(probe,list) or len(probe)>13 or not all(type(e)==int and 1<=e<=13 for e in probe):
        raise ValueError('Supply probe_row for x=62,d=7 as a list of integer entries')

def review(intent,reading,binding,probe=None):
    if not all(isinstance(x,str) and 0<len(x.strip())<=2000 for x in (intent,reading)):
        raise ValueError('Supply the intended definition and an independent reading')
    report = dict(intent=intent,reading=reading,match=intent==reading,
                  scope='Exact declaration agreement only. Semantic review remains open.',
                  binding=binding,checker=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    if intent.startswith('M1::'):
        import structure253 as st
        changes=st.compare(intent,reading) if reading.startswith('M1::') else {'format':'expected M1:: JSON'}
        report.update(match=not changes,changes=changes,scope='Ordered binders, domain, exact rational parameters and declared dependency sets. No proof of semantic equivalence.',structure_sha256=st.digest(Path(st.__file__)))
    if intent==FULL:
        validate_row(probe)
        report.update(probe_row=probe,probe_matches=sorted(probe)==reference(62,7))
        report['match']=report['match'] and report['probe_matches']
        report.update(source_sha256=SOURCE,scope='Finite support probes only. No weight, implementation or uniform bound certified.')
        if reading in (FULL,DIV):
            differences=[]
            for x,d in CASES:
                a,b=reference(x,d),row(x,d,reading)
                if a!=b:
                    differences.append(dict(x=x,d=d,expected_count=len(a),observed_count=len(b),
                        omitted=sorted(set(a)-set(b))[:4],extra=sorted(set(b)-set(a))[:4]))
            report.update(probes=len(CASES),differences=differences,match=report['match'] and not differences)
    if report['match']:
        report['receipt']=digest(report)
    return report

def require_pass(report,receipt):
    if not report['match'] or not receipt or receipt!=report.get('receipt'):
        raise ValueError('Definition check missing, changed or failed. Run fidelity before freeze.')
