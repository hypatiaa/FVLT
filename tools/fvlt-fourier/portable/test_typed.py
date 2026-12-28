"""Use a disposable ledger and real stdio. Run beside unified.py or portable mcp_server.py."""
import os,sys,subprocess,tempfile,json,hashlib
from pathlib import Path
root=Path(__file__).resolve().parent
server=root/('unified.py' if (root/'unified.py').exists() else 'mcp_server.py')
def start(iso=False):
    global p
    p=subprocess.Popen([sys.executable,'-B',server],stdin=subprocess.PIPE,stdout=subprocess.PIPE,
        text=True,env=dict(os.environ,FVLT_JEPA_DB=db,FVLT_JEPA_ISOLATED=str(int(iso))))
    rpc('initialize',protocolVersion='2025-06-18',capabilities={},clientInfo={'name':'check','version':'1'})
    tools=rpc('tools/list')['tools']
    assert len(tools)==50 and any(t['name']=='OrbitGuard' for t in tools)
def stop():
    p.stdin.close()
    assert p.wait(timeout=10)==0
def rpc(m,**a):
    p.stdin.write(json.dumps(dict(jsonrpc='2.0',id=1,method=m,params=a))+'\n')
    p.stdin.flush()
    return json.loads(p.stdout.readline())['result']
def call(op,tid=None,bad=False,**args):
    if tid:args['trial']=tid
    r=rpc('tools/call',name='JEPA',arguments=dict(operation=op,**args))
    assert bool(r.get('isError'))==bad,(op,str(r)[:145])
    if not bad:return r['structuredContent']
def mask(f,xs,kind='sample-sum/v2',limit=100000):
    return call('mask',contract=dict(kind=kind,family=f,xs=xs,limit=limit))['trial']
def freeze(t):
    fid=call('fidelity',t)['receipt']
    call('freeze',t,bad=True,fidelity_receipt='wrong')
    return call('freeze',t,fidelity_receipt=fid)['receipt']
def reveal(t,receipt,ev):
    args=dict(commitment=receipt,evidence=ev,evidence_sha256=hashlib.sha256(ev.encode()).hexdigest())
    call('reveal',t,bad=True,**dict(args,evidence_sha256='0'*64))
    result=call('reveal',t,**args)
    assert call('replay',t)['match']
    return result
def lesson(f,xs,sign):
    t=mask(f,xs)
    call('predict',t,recipe=dict(model='baseline',assumptions='zero'))
    reveal(t,freeze(t),json.dumps({'cases':[dict(X=x,samples=[sign]*x) for x in xs]}))
    return t
def run():
    start()
    early=mask('early',[9])
    a=lesson('alpha',[2,4],1);b=lesson('beta',[6],1)
    c=lesson('gamma',[3,5],-1);d=lesson('delta',[7],-1)
    stop();start()
    def learn(t,ids,bad=False):
        return call('predict',t,bad=bad,recipe=dict(model='knn3',training=ids,assumptions='transfer only across families'))
    learn(early,[a,b],True)
    learn(mask('alpha',[8]),[a,b],True)
    learn(mask('unused',[6]),[a,b],True)
    t=mask('holdout',[8])
    for ids in [[t,b],[a,a],[a,'0'*32]]:learn(t,ids,True)
    assert learn(t,[a])['abstain']
    assert learn(t,[a,b])['prediction']['forecast']['primary']==[1000000]
    t2=mask('holdout',[8])
    assert learn(t2,[c,d])['prediction']['forecast']['primary']==[-1000000]
    for trial in [t,t2]:
        f=freeze(trial)
        call('score',trial,bad=True)
        call('reveal',trial,commitment=f,evidence='{}',evidence_sha256=hashlib.sha256(b'{}').hexdigest(),bad=True)
        reveal(trial,f,json.dumps({'cases':[{'X':8,'samples':[1]*8}]}))
    assert call('score',t)['prediction']['primaryMAE']=='0'
    s=call('score',t2)
    assert s['prediction']['primaryMAE']=='2000000' and s['baseline']['primaryMAE']=='1000000'
    assert s['prediction']['worstExcessPPM']=='900000'
    stop();start(True)
    call('mask',bad=True,contract=dict(kind='sample-sum/v2',family='new',xs=[2],limit=1))
    call('reveal',early,bad=True)
    assert call('replay',t)['match']
    stop();start()
    print('PASS restart, history sensitivity, held-out scoring, leakage, abstention, isolation, evidence and replay')
    # A trained wheel predictor on disjoint small cutoffs.
    from signed_protocol import independent
    hist=[]
    for fam,xs in [('small-a',[200,404]),('small-b',[608])]:
        ident=mask(fam,xs,'wheel50/v2')
        call('predict',ident,recipe=dict(model='baseline',assumptions='control'))
        reveal(ident,freeze(ident),json.dumps({'cases':independent(xs)}))
        hist.append(ident)
    probe=mask('small-c',[812],'wheel50/v2')
    m=learn(probe,hist)['prediction']
    assert m['neighbors']==[[608,404,200]] and m['forecast']!=m['baseline']
    reveal(probe,freeze(probe),json.dumps({'cases':independent([812])}))
    print('PASS disjoint wheel history and replay',flush=True)
    ctr=dict(kind='wheel50/v2',family='d-fifty',xs=[1200000,6000000],limit=1000)
    call('mask',bad=True,definition='Fin16',discovery=True,visible='demo',baseline=[0])
    vals=[1000000,240383,999254,1097]
    rows=[[-200,182376,182240,178634,176294],[125,911893,911167,893191,881449]]
    from signed_protocol import render
    values=render(ctr,rows)['values']
    assert values[:4]==vals[:4]
    for i in [0,1,4,5,7,12]:
        v=values[:];v[i]+=1
        call('validate',bad=True,contract=ctr,values=v,rows=rows)
    call('validate',bad=True,contract=ctr,values=[2000000],rows=rows)
    call('validate',contract=ctr,values=values,rows=rows)
    t=call('mask',contract=ctr)['trial']
    for wrong in [[[1]], [[0,182375,1,178634,1],rows[1]],[[0,182376,2000000,178634,1],rows[1]]]:
        call('predict',t,bad=True,recipe=dict(model='fixed',rows=wrong,assumptions='test'))
    from signed_protocol import ppm,forecast,counts
    # Use individually consistent ppm vectors so the rejection specifically
    # tests the cross-wheel constraints, not malformed payloads.
    single=dict(ctr,xs=[1200000])
    for witness in [[0,182376,182374,182376,182376],
                    [0,182376,182376,182376,43839],
                    [-43841,182376,182376,182376,43840]]:
        v0,n,u,a,b=witness
        vec=[1000000,ppm(43840,n),ppm(u,n),ppm(abs(v0),n),
             ppm(a,n),ppm(43840,a),ppm(b,a),ppm(abs(v0),n)]
        call('validate',bad=True,contract=single,values=vec,rows=[witness])
        call('predict',t,bad=True,recipe=dict(model='fixed',rows=[witness,rows[1]],assumptions='rejected'))
    good=[-43840,182376,43840,43840,43840]
    edge=call('mask',contract=single)['trial']
    call('predict',edge,recipe=dict(model='fixed',rows=[good],assumptions='equality edge'))
    freeze(edge)
    assert call('replay',edge)['match']
    # Force a larger destination prime fraction than the training fraction.
    train=[]
    for x0 in (20000,30000,40000):
        n0,p0=counts(x0)
        train.append([x0,n0,[0,n0,p0,p0,p0]])
    for x0 in range(120,221):
        n0,p0=counts(x0)
        res,_=forecast(dict(ctr,xs=[x0]),train)
        assert res['rows']==[[0,n0,p0,p0,p0]]
    print('PASS cross-wheel inversion, C29 prime floor, signed floor, equality and 101 kNN projections')
    call('predict',t,recipe=dict(model='baseline',assumptions='retrospective'))
    f=freeze(t)
    cases=[]
    for x,r,p0 in zip(ctr['xs'],rows,[43840,196033]):
        for j,(y,q) in enumerate([(13,17),(23,29)]):
            cases.append(dict(X=x,y=y,q=q,N_band=r[1],A_abs=r[1+2*j],C_q=r[2+2*j],P_fib=p0,V_X=r[0]))
    ev=Path(sys.argv[1]).read_bytes().decode() if len(sys.argv)>1 else json.dumps({'cases':cases})
    wrong=json.loads(ev);wrong['cases'][0]['V_X']=200
    forged=json.dumps(wrong)
    call('reveal',t,bad=True,commitment=f,evidence=forged,evidence_sha256=hashlib.sha256(forged.encode()).hexdigest())
    r=reveal(t,f,ev)
    assert r['target']['values']==values and r['trust']['blinding']=='retrospective'
    result=call('score',t)['prediction']
    assert [a['V'] for a in result['primary']]==[-200,125] and result['violations']==1
    print('PASS D50 16 fields, V=-200,+125, two primaries, forged sign rejected, retrospective only',flush=True)
    stop()
if __name__=='__main__':
    with tempfile.TemporaryDirectory() as home:
        db=str(Path(home)/'test.sqlite3')
        try:run()
        finally:
            if 'p' in globals() and p.poll() is None:p.kill();p.wait()

