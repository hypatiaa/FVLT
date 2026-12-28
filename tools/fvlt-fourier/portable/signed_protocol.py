"""Bounded, explicit forecasting protocols. No user code or filesystem inputs."""
from array import array
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
import hashlib, json, math, re

S=10**6
D='wheel50/v2'
G='sample-sum/v2'
REV='signed-v2.2'

def check(ok):
    if not ok:
        raise ValueError('Invalid typed contract, history, evidence or recipe')

def integer(x,a,b):
    check(type(x) is int and a<=x<=b)
    return x

def plain(x):
    return json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False)

def token(x):
    check(type(x)==str and re.fullmatch('[a-z][a-z0-9-]{0,47}',x))
    return x

def ppm(a,b):
    return round(F(S*a,b))

def contract(c):
    check(type(c)==dict and set(c)=={'kind','family','xs','limit'})
    token(c['family'])
    k=c['kind']
    check(k in (G,D))
    xs=c['xs']
    check(type(xs)==list and 1<=len(xs)<=8)
    for x in xs:
        if k==D:
            integer(x,120,6000000)
        else:
            integer(x,1,256)
    check(xs==sorted(set(xs)) and sum(xs)<=(8000000 if k==D else 512))
    integer(c['limit'],0,S)
    return c

@lru_cache(32)
def counts(x):
    # Public arithmetic features only. No summation of signed band terms.
    def cop(t):return (t+1)//6+(t+5)//6
    n=0
    for i in range(1,math.isqrt(x)+1):
        if math.gcd(i,6)!=1:continue
        r=i;sign=1
        for p in range(2,math.isqrt(i)+1):
            if r%p==0:
                sign=-sign;r//=p
                if r%p==0:sign=0;break
        if r>1:sign=-sign
        n+=sign*(cop(x//(i*i))-cop((x//2)//(i*i)))
    primes=bytearray([1])*(x+1)
    for p in range(2,math.isqrt(x)+1):
        if primes[p]:
            primes[p*p::p]=bytes((x-p*p)//p+1)
    return n,sum(primes[x//2+1:])

def features(c):
    return [[x,*counts(x)] if c['kind']==D else [x,x,0] for x in c['xs']]

def render(c,rows):
    # Mass witnesses [V,A13,C17,A23,C29]. Predicted masses need not
    # encode a realizable allocation. N and P are fixed across wheels.
    check(type(rows)==list and len(rows)==len(c['xs']))
    vals=[];primary=[];controls=[];diag=[]
    for (x,n,p),r in zip(features(c),rows):
        check(type(r)==list and len(r)==(5 if c['kind']==D else 1))
        v=integer(r[0],-n,n)
        primary.append(ppm(v,n))
        if c['kind']==G:
            vals.append(v)
            continue
        # For squarefree endpoints the q-pair merge is exactly the next
        # prime wheel. The 19 and 23 merges can only decrease L1 mass.
        floor=max(p,abs(v))
        integer(r[1],n,n)
        integer(r[2],floor,n)
        integer(r[3],floor,r[2])
        integer(r[4],floor,r[3])
        for j,y in enumerate((13,23)):
            a,b=r[1+2*j:3+2*j]
            z=[ppm(a,n),ppm(p,a),ppm(b,a),ppm(abs(v),n)]
            vals.extend(z)
            controls.append([x,y,'prime_count',p])
            if y==13:controls.append([x,y,'A/N',S])
            else:diag.append([x,y,'A/N',z[0]])
            diag.extend([[x,y,'P/A',z[1]],[x,y,'C/A',z[2]]])
    return dict(values=vals,primary=primary,diagnostics=diag,controls=controls,rows=rows)

def validate(c,rows,values):
    result=render(contract(c),rows)
    check(type(values)==list and all(type(v)==int for v in values) and result['values']==values)
    return result

def forecast(c,train):
    # Exact local constant regression on cutoff, no phase or neural model.
    rows=[];used=[]
    for x,n,p in features(c):
        if not train:
            rows.append([0,n,n,n,n] if c['kind']==D else [0])
            continue
        near=sorted(train,key=lambda z:(abs(z[0]-x),z[0]))[:3]
        used.append([z[0] for z in near])
        def estimate(i):
            return round(n*sum(F(r[i],m) for _,m,r in near)/len(near))
        v=estimate(0)
        if c['kind']==G:rows.append([v])
        else:
            # All coordinates have the same neighbors and denominator.
            # Retain their weak order under ties-to-even and a new prime floor.
            floor=max(p,abs(v))
            c17=min(n,max(floor,estimate(2)))
            a23=min(c17,max(floor,estimate(3)))
            c29=min(a23,max(floor,estimate(4)))
            rows.append([v,n,c17,a23,c29])
    return render(c,rows),used

def unique(pairs):
    check(len(pairs)==len(dict(pairs)))
    return dict(pairs)

def independent(xs):
    # Separate interval Mobius sieve. Never read supplied ppm as truth.
    top=max(xs)
    mu=array('b',[1])*(top+1)
    prime=bytearray([1])*(top+1)
    for p in range(2,top+1):
        if not prime[p]:continue
        if p*p<=top:
            prime[p*p::p]=bytes(top//p-p+1)
            mu[p*p::p*p]=array('b',[0])*(top//(p*p))
        for i in range(p,top+1,p):mu[i]=-mu[i]
    rows=[]
    for x in xs:
        n=sum(abs(mu[i]) for i in range(x//2+1,x+1) if math.gcd(i,6)==1)
        p=sum(prime[x//2+1:x+1])
        check((n,p)==counts(x))
        for y,q in ((13,17),(23,29)):
            w=math.factorial(y);h=Counter()
            for i in range(x//2+1,x+1):
                if i%2 and i%3 and mu[i]:h[i//math.gcd(i,w)]+=mu[i]
            b=sum(abs(h[k]+h[k*q]) for k in h if k%q)+sum(abs(h[k]) for k in h if not k%q and k//q not in h)
            rows.append(dict(X=x,y=y,q=q,N_band=n,P_fib=p,V_X=sum(h.values()),A_abs=sum(map(abs,h.values())),C_q=b))
            del h
    return rows

def reproduce(c,evidence,digest):
    check(type(evidence)==str and len(evidence.encode())<=18000 and
          hashlib.sha256(evidence.encode()).hexdigest()==digest)
    obj=json.loads(evidence,object_pairs_hook=unique,parse_constant=lambda _:check(False))
    check(type(obj)==dict and type(obj.get('cases'))==list)
    cases=obj['cases'];xs=c['xs']
    rows=[]
    if c['kind']==G:
        check(set(obj)=={'cases'} and len(cases)==len(xs))
        for x,a in zip(xs,cases):
            check(type(a)==dict and set(a)=={'X','samples'} and integer(a['X'],x,x)==x)
            seq=a['samples']
            check(type(seq)==list and len(seq)==x)
            rows.append([sum(integer(v,-1,1) for v in seq)])
    else:
        check(len(cases)==2*len(xs))
        ref=independent(xs)
        for a,b in zip(cases,ref):
            check(type(a)==dict and all(type(a.get(k))==int and a[k]==v for k,v in b.items()))
        for a,b in zip(ref[::2],ref[1::2]):
            rows.append([a['V_X'],a['A_abs'],a['C_q'],b['A_abs'],b['C_q']])
    out=render(c,rows)
    if c['kind']==D:
        for j,a in enumerate(cases):
            if 'ppm' in a:check(plain(a['ppm'])==plain(out['values'][4*j:4*j+4]))
    return dict(target=out,evidence=evidence,evidence_sha256=digest,
                trust=dict(digest='matched UTF8 bytes',reproduction='recomputed declared fields',
                           blinding='retrospective' if c['kind']==D else 'not established',
                           origin='unauthenticated'))

def scores(c,p,t):
    primary=[];diag={}
    for (x,n,_),r,a,b in zip(features(c),t['rows'],t['primary'],p['primary']):
        # Test the upper bound BEFORE rounding. Positive excess is in ppm.
        excess=max(F(0),F(abs(r[0])*S,n)-c['limit'])
        primary.append(dict(X=x,V=r[0],actual=a,prediction=b,error=b-a,
                            violation=bool(excess),excessPPM=str(excess)))
    for (x,y,k,u),(_,_,_,v) in zip(t['diagnostics'],p['diagnostics']):
        diag.setdefault(str(y)+'/'+k,[]).append(v-u)
    return dict(primary=primary,primaryMAE=str(F(sum(abs(z['error']) for z in primary),len(primary))),
                diagnosticsErrors=diag,controlsExcluded=t['controls'],
                violations=sum(z['violation'] for z in primary),
                worstExcessPPM=str(max(F(z['excessPPM']) for z in primary)),
                boundPPM=c['limit'])

def chain(db,tid):
    events=[];prev='0'*64
    for idx,seq,raw,h in db.execute('SELECT rowid,seq,data,digest FROM events WHERE id=? ORDER BY seq',(tid,)):
        e=json.loads(raw)
        check(seq==len(events) and e['trial']==tid and e['prev']==prev and
              e['op']==('mask','predict','freeze','reveal')[seq] and
              hashlib.sha256(plain(e).encode()).hexdigest()==h)
        prev=h;events.append((idx,h,e['data']))
    return events

def train_rows(db,ids,trial,c,before):
    check(type(ids)==list and 1<=len(ids)<=16)
    seen=set(c['xs']);families={c['family']};out=[];refs=[]
    for tid in ids:
        check(type(tid)==str and re.fullmatch('[0-9a-f]{32}',tid) and tid!=trial)
        items=chain(db,tid)
        check(len(items)==4 and items[-1][0]<before)
        mask=items[0][2]['public']
        check(mask.get('protocol')==REV and mask['source']==source())
        tc=contract(mask['contract'])
        check(tc['kind']==c['kind'] and tc['family'] not in families and not seen.intersection(tc['xs']))
        families.add(tc['family']);seen.update(tc['xs'])
        rev=items[-1][2]
        check(rev['freeze']==items[2][1] and rev['trust']['reproduction']=='recomputed declared fields')
        check(hashlib.sha256(rev['evidence'].encode()).hexdigest()==rev['evidence_sha256'])
        target=rev['target']
        check(render(tc,target['rows'])==target)
        refs.append(dict(trial=tid,reveal=items[-1][1],family=tc['family'],digest=rev['evidence_sha256']))
        out.extend([x,n,r] for (x,n,_),r in zip(features(tc),target['rows']))
    return out,refs

def source():
    from pathlib import Path
    return {p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in
            [Path(__file__),Path(__file__).with_name('jepa.py')]}

def predict(db,trial,visible,recipe,before):
    c=visible['contract']
    check(type(recipe)==dict)
    model=recipe['model']
    note=recipe['assumptions']
    check(type(note)==str and 0<len(note.strip())<=400)
    training=[];refs=[];used=[]
    if model=='knn3':
        check(set(recipe)=={'model','assumptions','training'})
        training,refs=train_rows(db,recipe['training'],trial,c,before)
        if len(training)<3 or len(refs)<2:return None
        result,used=forecast(c,training)
    elif model=='fixed':
        check(set(recipe)=={'model','assumptions','rows'})
        result=render(c,recipe['rows'])
    else:
        check(model=='baseline' and set(recipe)=={'model','assumptions'})
        result=forecast(c,[])[0]
    return dict(recipe=recipe,revision=REV,features=features(c),training=refs,
                neighbors=used,forecast=result,baseline=forecast(c,[])[0],
                rules=visible['rules'],source=source())

def handle(db,op,trial,history,prev,add,kw):
    if op=='mask':
        import secrets
        check(not history and set(kw)=={'contract'})
        c=contract(kw['contract'])
        rules=dict(primary='signed V/N ppm once per X',denominator='N = sample length or coprime-six squarefree band count',
                   rounding='nearest ties to even',
                   wheelOrder='N=A13>=C17>=A23>=C29>=max(P,abs(V)), clamp top down after rounding',model='equal-weight three nearest X, ties smaller X, mean mass fractions',
                   baseline='zero signed, no mass savings, public prime count',scale=S,
                   bound='abs(V)/N <= limit/1000000 before rounding',limit=c['limit'])
        public=dict(protocol=REV,contract=c,features=features(c),rules=rules,source=source(),
                    baseline=forecast(c,[])[0],blind=False)
        return dict(add(dict(public=public,salt=secrets.token_hex(32))),visible=public)
    items=chain(db,trial)
    v=items[0][2]['public'];c=v['contract'];size=len(items)
    trust=dict(chain=True,digest='pending',reproduction='pending',blinding='not established')
    if size==4:
        r=items[-1][2]
        check(hashlib.sha256(r['evidence'].encode()).hexdigest()==r['evidence_sha256'])
        trust.update(r['trust'])
    if op=='observe':
        check(not kw)
        return dict(trial=trial,visible=v)
    if op=='audit':
        check(not kw)
        return dict(trial=trial,trust=trust,visible=v,chain_valid=True,
            events=[{'op':e['op'],'utc':e['utc'],'receipt':h if size==4 or e['op']!='freeze' else 'withheld'}
                    for e,(_,h,_) in zip(history,items)],
            prediction=items[1][2] if size>=2 else None,
            target=items[3][2]['target'] if size==4 else None)
    check(v['source']==source() and v['protocol']==REV)
    if op=='predict':
        check(size==1 and set(kw)=={'recipe'})
        prediction=predict(db,trial,v,kw['recipe'],items[0][0])
        if prediction is None:return dict(trial=trial,abstain=True,reason='Need three prior cutoffs from at least two families')
        return dict(add(prediction),prediction=prediction)
    if op in ('fidelity','freeze','replay'):
        check(size>=2 and (op=='replay' or size==2))
        p=items[1][2]
        check(p==predict(db,trial,v,p['recipe'],items[0][0]))
        token_hash=hashlib.sha256(plain([trial,items[0][1],items[1][1],p]).encode()).hexdigest()
        if op=='fidelity':
            check(not kw)
            return dict(match=True,receipt=token_hash,scope='executable contract and predictor replay')
        if op=='freeze':
            check(kw=={'fidelity_receipt':token_hash})
            return dict(add(dict(recipe=p,prediction_hash=prev,fidelity=token_hash)),prediction=p)
        check(not kw and size>=3 and items[2][2]==dict(recipe=p,prediction_hash=items[1][1],fidelity=token_hash))
        if size==4:
            check(r['freeze']==items[2][1] and reproduce(c,r['evidence'],r['evidence_sha256'])['target']==r['target'])
        return dict(trial=trial,match=True,prediction=p,trust=trust)
    if op=='reveal':
        check(size==3 and set(kw)=={'commitment','evidence','evidence_sha256'} and kw['commitment']==prev)
        result=reproduce(c,kw['evidence'],kw['evidence_sha256'])
        result.update(freeze=prev)
        return dict(add(result),target=result['target'],trust=dict(result['trust'],chain=True))
    check(op=='score' and size==4 and not kw)
    p=items[1][2]
    return dict(trial=trial,trust=trust,
                prediction=scores(c,p['forecast'],r['target']),
                baseline=scores(c,p['baseline'],r['target']),scope='finite, no uniform inference')

