"""Exact knotB0 median phase predictor. No target evaluations before reveal."""
import hashlib, json, math, os, random
VERSION="knotB0/1"
def F(t):return (t+5)//6+(t+1)//6
def D(t):return F(t)-F(t//2)
def K(i):return D(i//3)+D(i//2)-5*D(i//6)
TABLE=tuple(K(i) for i in range(72))
def weights(h):
    w=[1]*(h+1)
    primes=[True]*(h+1)
    for p in range(2,h+1):
        if primes[p]:
            for i in range(p,h+1,p):
                w[i]*=-1
                primes[i]=False
            for i in range(p*p,h+1,p*p):w[i]=0
    return {i:w[i] for i in range(1,h+1) if w[i] and i%2 and i%3}
def rows(x):
    h=math.isqrt(3*x)
    ws=weights(h)
    for d,u in ws.items():
        yield d,[a for e,v in ws.items() if d<e and d*e>h and (a:=u*v*TABLE[(6*x//(d*e))%72])]
def phase(v,q):
    k=len(v)//2
    if not k:return 0
    return max(0,2*sum(v[:k])**2+2*sum(v[k:])**2-q)
def predict(x,seed):
    A=P=S=U=0
    for d,v in rows(x):
        if len(v)<2:continue
        a=list(map(abs,v));q=sum(z*z for z in a)
        signs=[1 if z>0 else -1 for z in v]
        random.Random(seed+x*10000+d).shuffle(signs)
        P+=phase(v,q);A+=sum(a)**2-q
        S+=phase([z*t for z,t in zip(a,signs)],q);U+=phase(a,q)
    return dict(x=x,magnitude=A,phase=P,shuffled=S,all_positive=U)
def knot_phase(operation="predict",x=1418,seed=731,commitment=""):
    """Proof Atlas knotB0. Predict an upper bound for positive row excess using the signed median split, with magnitude, shuffled-sign and all-positive controls. Save the returned commitment before reveal with identical x and seed. A finite bound cannot establish an improved growth exponent."""
    if type(x)!=int or not 1<=x<=5000000 or type(seed)!=int or not 0<=seed<=2147483647:
        raise ValueError("Expected x in 1..5000000 and seed in 0..2147483647")
    if operation not in ('predict','reveal'):raise ValueError("Unknown operation")
    data=dict(method=VERSION,seed=seed,**predict(x,seed))
    digest=hashlib.sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    data.update(commitment=digest,operation=operation,scope="Finite certificate only. The uniform cancellation estimate remains open.")
    if operation=="predict":
        if commitment:raise ValueError("Only reveal accepts a commitment")
        return data
    if operation=="reveal" and os.environ.get("FVLT_JEPA_ISOLATED")=="1":
        raise PermissionError("KnotPhase reveal is disabled when FVLT_JEPA_ISOLATED=1.")
    if commitment!=digest:raise ValueError("Missing or mismatched prediction commitment")
    B=R=0
    for _,v in rows(x):
        b=sum(v)**2-sum(z*z for z in v)
        B+=b;R+=max(0,b)
    if R>min(data['phase'],data['magnitude']):raise ArithmeticError("Bound failed")
    return dict(data,B0=B,positive_excess=R,phase_slack=data['phase']-R)
def install(wire):
    def invoke(**kw):
        try:return knot_phase(**kw)
        except PermissionError as exc:raise wire.engine.ToolError('ISOLATED_MODE',str(exc)) from exc
        except ValueError as exc:raise wire.engine.ToolError('INVALID_ARGUMENT',str(exc)) from exc
    fields=dict(operation=dict(type="string",enum=["predict","reveal"],default="predict"),
        x=dict(type="integer",minimum=1,maximum=5000000,default=1418),
        seed=dict(type="integer",minimum=0,maximum=2147483647,default=731),
        commitment=dict(type="string",description="SHA-256 from predict, required for reveal"))
    wire.TOOLS.append(dict(name="KnotPhase",description=knot_phase.__doc__,inputSchema=dict(type="object",properties=fields,required=[],additionalProperties=False),
        annotations=dict(readOnlyHint=True,idempotentHint=True,destructiveHint=False,openWorldHint=False)))
    wire.TOOL_HANDLERS["KnotPhase"]=invoke

