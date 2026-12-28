"""Local, append-only experiment protocol. Blinding is procedural, not access isolation."""
import hashlib,json,os,sqlite3,secrets,datetime,contextlib,sys
from pathlib import Path
import knot_phase as kp
import signed_protocol as sp
import fidelity as fd
import structure253 as st
DEFAULT_DB=Path(__file__).resolve().parent.parent/'jepa-v1.sqlite3'
DB=DEFAULT_DB
def db_path():
    if DB!=DEFAULT_DB:return Path(DB)
    env=os.environ.get('FVLT_JEPA_DB','').strip()
    return Path(env).expanduser() if env else DEFAULT_DB
def isolated_mode():return os.environ.get('FVLT_JEPA_ISOLATED')=='1'
def pack(x):return json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False)
def sha(x):return hashlib.sha256(pack(x).encode()).hexdigest()
def require(b,msg):
    if not b:raise ValueError(msg)
def vector(x,n=None):
    require(isinstance(x,list) and 1<=len(x)<=128 and all(type(i)==int and abs(i)<2**53 for i in x) and (n is None or len(x)==n),'Expected matching nonempty integer vectors up to 128 entries')
    return x
def score(a,y,metric):
    d=[p-t for p,t in zip(a,y)]
    return dict(absolute_error_sum=sum(map(abs,d)),squared_error_sum=sum(v*v for v in d),underestimates=sum(v<0 for v in d),overestimates=sum(v>0 for v in d),**({"violations":sum(v<0 for v in d)} if metric=="upper_bound" else {}),signed_gap=sum(d))
def version():
    return {p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in map(Path,[__file__,kp.__file__,fd.__file__,st.__file__])}
def run(operation,trial='',**kw):
    """JEPA 0.26.0. For a registered research target pass challenge at mask (e.g. cubicIngham). Definition auto-loaded from Comparator show. Read it independently at predict. Custom M1:: JSON contracts compare quantifier order, exact rationals and dependency sets. Plain strings remain lexical only. For unknown results use mask with discovery=true, visible, definition, baseline vector and metric, omit target. After freeze use reveal with commitment, target, evidence_source and evidence_sha256 (hex digest of external results). This records provenance supplied by the caller without independently verifying it. At mask supply definition (WindCap.supp/v1 or exact custom clause). At predict supply reading. For WindCap include probe_row, the row your implementation returns for x=62,d=7. After predict call fidelity with reading (WindCap.supp/v1, WindCap.supp/divisor-only or exact clause). Repeat reading and supply fidelity_receipt at freeze. mask with cutoffs (KnotPhase positive_excess hidden) OR visible text, target integer vector and baseline from a separate curator. Use returned trial for observe, predict (method, assumptions, values or default phase), freeze, reveal (supply freeze receipt as commitment), score, formalize (Lean source only), audit. Set FVLT_JEPA_DB for a private ledger path and FVLT_JEPA_ISOLATED=1 in predictor sessions to disable mask, reveal, and KnotPhase reveal on that server process. Protocol does not prevent filesystem or out-of-band lookup."""
    require(len(pack(kw))<=24000,'Payload too large')
    if isolated_mode() and operation in ('mask','reveal'):
        raise PermissionError('JEPA mask and reveal are disabled when FVLT_JEPA_ISOLATED=1. Use a separate curator session.')
    if operation=='validate':
        require(not trial and set(kw)=={'contract','rows','values'},'Supply contract, rows and values')
        return sp.validate(kw['contract'],kw['rows'],kw['values'])
    if operation=='mask':
        require(not trial,'New trials receive random IDs')
        trial=secrets.token_hex(16)
    with contextlib.closing(sqlite3.connect(db_path(),timeout=15)) as db,db:
        db.execute('CREATE TABLE IF NOT EXISTS events(id TEXT,seq INTEGER,data TEXT,digest TEXT,PRIMARY KEY(id,seq))')
        db.execute('BEGIN IMMEDIATE')
        history=[];prev='0'*64
        for raw,h in db.execute('SELECT data,digest FROM events WHERE id=? ORDER BY seq',(trial,)):
            e=json.loads(raw)
            require(e['prev']==prev and e['trial']==trial and sha(e)==h,'Broken event chain')
            history.append(e);prev=h
        def add(data):
            e=dict(trial=trial,prev=prev,op=operation,utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),data=data)
            h=sha(e)
            db.execute('INSERT INTO events VALUES(?,?,?,?)',(trial,len(history),pack(e),h))
            return dict(trial=trial,operation=operation,receipt=h,utc=e['utc'])
        if (operation=='mask' and 'contract' in kw) or (history and history[0]['data']['public'].get('protocol')==sp.REV):
            return sp.handle(db,operation,trial,history,prev,add,kw)
        if operation=='mask':
            require(not history,'ID collision')
            kw_definition=kw.pop('definition',None)
            if isinstance(kw_definition,str) and ('d50commonfibre' in kw_definition.lower() or ''.join(kw_definition.lower().split())=='fin16'):
                raise ValueError('Use typed contract for D50 or Fin16')
            if isinstance(kw_definition,str) and kw_definition.startswith('M1::'):
                meta=json.loads(kw_definition[4:])
                if isinstance(meta,dict) and isinstance(meta.get('normalization'),dict) and 'vector_len' in meta['normalization']:
                    declared=meta['normalization']['vector_len']
                    require(str(declared)==str(len(kw.get('baseline',[]))),'Typed dimension mismatch')
            challenge=kw.pop("challenge",None)
            if challenge is not None:
                import comparator
                target=comparator.run('show',challenge)
                require('frontier' in target and not 'cutoffs' in kw and kw_definition in (None,target["definition"]),"Need a registered frontier with matching definition")
                kw_definition=target['definition']
            if isinstance(kw_definition,str) and kw_definition.startswith('M1::'):st.canonical(kw_definition)
            discovery=kw.pop("discovery",False)
            require(type(discovery)==bool and not (discovery and ("target" in kw or "cutoffs" in kw)),"Discovery prohibits prefilled answers and cutoffs")
            if 'cutoffs' in kw:
                require(kw_definition in (None,'KnotPhase.positive_excess/v1'),'Cutoffs require the KnotPhase definition')
                xs=vector(kw.pop('cutoffs')); seed=kw.pop('seed',731)
                require(len(set(xs))==len(xs)<=16 and min(xs)>0 and max(xs)<=5000000 and sum(xs)<=16000000,'Use 1-16 distinct cutoffs from 1 to 5000000 totaling at most 16000000')
                rows=[kp.knot_phase(x=x,seed=seed) for x in xs]
                public=dict(cutoffs=xs,seed=seed,metric='upper_bound',target_quantity='positive_excess',phase=[r['phase'] for r in rows],controls={k:[r[k] for r in rows] for k in ['magnitude','shuffled','all_positive']})
                private=[r['commitment'] for r in rows]
            else:
                private=None if discovery else vector(kw.pop('target',None))
                public=dict(visible=kw.pop('visible',''),metric=kw.pop('metric','absolute_error_sum'),controls={'baseline':vector(kw.pop('baseline',None),None if discovery else len(private))})
                require(isinstance(public['visible'],str) and public['visible'].strip() and public['metric'] in ('absolute_error_sum','upper_bound'),'Supply nonblank visible context and valid metric')
            require(not kw,'Unexpected mask parameters')
            if challenge:public.update(challenge=challenge,challenge_digest=target["digest"])
            if discovery:public['discovery']=True
            definition=kw_definition
            if 'cutoffs' in public:
                definition='KnotPhase.positive_excess/v1'
            require(st.valid_length(definition),'Declare the intended definition at mask')
            public.update(definition=definition,source=version(),python=sys.version.split()[0])
            return dict(add(dict(public=public,private=private,salt=secrets.token_hex(32))),visible=public)
        require(history,'Unknown trial on this host')
        mask=history[0]['data'];v=mask['public'];phase='cutoffs' in v
        n=len(next(iter(v['controls'].values())))
        if operation=='audit':
            revealed=len(history)>=4
            events=[dict(op=e['op'],utc=e['utc'],receipt=sha(e) if (revealed or e['op']!='freeze') else '<withheld until reveal>') for e in history]
            return dict(trial=trial,chain_valid=True,trust=dict(chain=True,digest='not verified',reproduction='not verified',blinding='not established'),fidelity=history[2]['data'].get('fidelity') if len(history)>2 else None,events=events,visible=v,prediction=history[1]['data'] if len(history)>1 else None,revealed=history[3]['data'] if revealed else None)
        if v.get("challenge") and operation in ("fidelity","freeze","reveal"):
            import comparator
            require(comparator.run('show',v["challenge"])["digest"]==v["challenge_digest"],"Target has drifted")
        if operation=='observe':return dict(trial=trial,visible=v)
        if operation=='predict':
            require(len(history)==1,'Only one prediction per trial')
            reading=kw.pop('reading','')
            require(st.valid_length(reading),'Declare reading at predict')
            probe=kw.pop('probe_row',None)
            if v.get('definition')==fd.FULL:fd.validate_row(probe)
            values=vector(kw.pop('values',v.get('phase')),n)
            method=kw.pop('method',''); assumptions=kw.pop('assumptions','')
            require(method.strip() and assumptions.strip() and not kw,'Supply method and assumptions')
            return dict(add(dict(probe_row=probe,reading=reading,values=values,method=method,assumptions=assumptions)),values=values)
        if operation in ('fidelity','freeze'):
            require(len(history)==2 and 'definition' in v,'Start a defined trial and predict once')
            require(version()==v['source'],'Trial source changed')
            reading=kw.pop('reading','')
            require(reading==history[1]['data'].get('reading'),'Reading differs from prediction. Start a new trial.')
            report=fd.review(v['definition'],reading,dict(trial=trial,prediction_hash=prev),history[1]['data'].get('probe_row'))
            if operation=='fidelity':return report
            fd.require_pass(report,kw.pop('fidelity_receipt',''))
        if operation=='freeze':
            require(len(history)==2 and not kw,'Predict once before freezing')
            return dict(add(dict(prediction_hash=prev,fidelity=report)),prediction=history[1]['data'])
        if operation=='reveal':
            if v.get("discovery"):
                require(len(history)==3 and kw.pop("commitment",None)==prev,"Supply exact freeze receipt once")
                require(version()==v["source"],"Trial source changed")
                y=vector(kw.pop("target",None),n)
                label=kw.pop("evidence_source",None)
                digest=kw.pop("evidence_sha256",None)
                require(isinstance(label,str) and 0<len(label.strip())<=500 and isinstance(digest,str) and len(digest)==64 and all(c in '0123456789abcdef' for c in digest) and not kw,"Provide evidence_source and lowercase SHA256")
                result=dict(target=y,evidence_source=label,evidence_sha256=digest,attestation="Caller supplied, not independently verified",freeze=prev)
                return dict(add(result),**result)
            require(len(history)==3 and kw=={'commitment':prev},'Supply exact freeze receipt once')
            require(version()==v['source'],'Source changed since mask')
            if phase:
                rows=[kp.knot_phase('reveal',x,v['seed'],c) for x,c in zip(v['cutoffs'],mask['private'])]
                result=dict(target=[r['positive_excess'] for r in rows],B0=[r['B0'] for r in rows])
            else:result=dict(target=mask['private'])
            return dict(add(result),**result)
        require(len(history)>=4 and not kw,'Reveal first')
        y=history[3]['data']['target'];a=history[1]['data']['values']
        if operation=='score':
            s={k:score(b,y,v["metric"]) for k,b in dict(v['controls'],prediction=a).items()}
            return dict(trial=trial,metric=v['metric'],count=n,results=s,reveal=prev)
        require(operation=='formalize','Unknown operation')
        if v['metric']=='absolute_error_sum':
            b=v['controls']['baseline']
            p_terms=' + '.join(f'Int.natAbs (({p} : Int) - ({t}))' for p,t in zip(a,y))
            b_terms=' + '.join(f'Int.natAbs (({bv} : Int) - ({t}))' for bv,t in zip(b,y))
            passed=sum(abs(p-t) for p,t in zip(a,y))<=sum(abs(bv-t) for bv,t in zip(b,y))
            prop=f'({p_terms}) ≤ ({b_terms})'
        else:
            claims=[f'({t} : Int) ≤ ({p})' for p,t in zip(a,y)]
            passed=all(t<=p for p,t in zip(a,y))
            prop=' ∧ '.join(claims)
        return dict(trial=trial,scope='Sample numerals only. Check separately in Lean. No claim on generation or asymptotics.',holds=passed,lean='import Init\nexample : '+('' if passed else '¬ ')+f'({prop}) := by decide')
def install(wire):
    def invoke(**kw):
        try:return run(**kw)
        except PermissionError as e:raise wire.engine.ToolError('ISOLATED_MODE',str(e)) from e
        except (ValueError,TypeError,AttributeError,sqlite3.Error,OSError,KeyError,IndexError,RecursionError,ArithmeticError) as e:
            msg='Invalid typed input, evidence, receipt or history'
            if type(e)==ValueError and len(str(e))<=160 and 'contract' not in kw and 'recipe' not in kw and 'evidence' not in kw:msg=str(e)
            raise wire.engine.ToolError('INVALID_ARGUMENT',msg) from None
    fields={k:dict(type='string') for k in 'operation trial challenge method assumptions commitment visible metric definition reading fidelity_receipt evidence_source evidence_sha256'.split()}
    fields['operation']['enum']='mask observe predict fidelity freeze reveal score formalize audit validate replay'.split()
    fields.update(contract=dict(type='object',description='Typed mask with kind sample-sum/v2 or wheel50/v2, family, sorted distinct xs and limit ppm'),
        recipe=dict(type='object',description='model baseline, fixed with rows, or knn3 with prior training IDs. Include assumptions.'),
        evidence=dict(type='string',description='UTF8 JSON text with cases. Separate evidence_sha256 required.'),
        rows=dict(type='array',items=dict(type='array',items=dict(type='integer'))))
    fields['discovery']=dict(type='boolean')
    fields['seed']=dict(type='integer')
    for k in ['cutoffs','values','target','baseline','probe_row']:fields[k]=dict(type='array',items=dict(type='integer'))
    wire.TOOLS.append(dict(name='JEPA',description="Typed v2 trials use mask(contract), predict(recipe), fidelity, freeze, reveal(evidence text and digest), score, audit, replay. validate checks witness rows. Legacy trials are attestation only. "+run.__doc__,inputSchema=dict(type='object',properties=fields,required=['operation'],additionalProperties=False),
        annotations=dict(readOnlyHint=False,idempotentHint=False,destructiveHint=False,openWorldHint=False)))
    wire.TOOL_HANDLERS['JEPA']=invoke
