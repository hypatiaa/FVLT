"""Formal monomial accounting on a declared DAG, never a proof checker."""
from signed_energy import Q,encode,rational,require,label



def audit(nodes,target):
    require(1<=len(nodes)<=64)
    graph={}
    for r in nodes:
        require(set(r)<={'id','op','deps','power','log','cost','uniform','standing','evidence','assumptions','equivalentTo'})
        name=label(r['id'])
        require(type(name) is str and name not in graph)
        graph[name]=r
    require(target in graph)
    stack=[];memo={};flags=[];cycles=[];missing=set()

    aliases=[]
    diagnostic=set()
    declarations={}
    def visit(k):
        if k in stack:
            cycles.append(stack[stack.index(k):]+[k])
            return None
        if k in memo:
            return memo[k]
        if k not in graph:
            missing.add(k)
            return None
        stack.append(k)
        r=graph[k]
        op=r.get('op','input')
        deps=r.get('deps',[])
        require(type(deps) is list and len(deps)<=8 and all(type(label(v)) is str for v in deps))
        require(op in ('input','multiply','sum','transfer') and
                ((not deps) if op=='input' else (len(deps)==1 if op=='transfer' else bool(deps))))
        status=r.get('standing','unknown')
        require(status in ('verified','conditional','diagnostic','unknown'))
        if status=='diagnostic':
            diagnostic.add(k)
        evidence=label(r.get('evidence','unspecified'))
        require(type(evidence) is str)
        if status=='verified' and evidence=='unspecified':
            flags.append([k,'missing evidence']);status='unknown'
        uniform=r.get('uniform','unknown')
        require(uniform in ('yes','no','unknown'))
        declarations[k]=dict(uniform=uniform,standing=r.get('standing','unknown'))
        if uniform!='yes':
            flags.append([k,'declared uniformity',uniform])
        assumptions=r.get('assumptions',[])
        require(type(assumptions) is list and len(assumptions)<=12 and
                all(type(label(s)) is str for s in assumptions))
        for s in assumptions:
            flags.append([k,'principal-window or RH input' if s in ('principal-window','RH','GRH') else 'declared assumption',s])
        if 'equivalentTo' in r:
            ref=label(r['equivalentTo'])
            require(type(ref) is str)
            if evidence=='unspecified':
                flags.append([k,'unjustified equivalence'])
                if status!='diagnostic':status='unknown'
            else:
                aliases.append((k,ref))
                flags.append([k,'declared equivalence',ref,evidence])
                if ref in ('RH','GRH','principal-window'):
                    flags.append([k,'declared equivalent to sensitive input',ref])
                    assumptions=assumptions+[ref]
                if ref==target and k!=target:
                    flags.append([k,'target-equivalent input']);assumptions=assumptions+[ref]
        power,logs,cost=[rational(r.get(name,d)) for name,d in [('power',0),('log',0),('cost',1)]]
        require(cost>0)
        parents=[visit(v) for v in deps]
        stack.pop()
        if None in parents:
            memo[k]=None
            return None
        if op=='sum':
            # Componentwise maxima are safe even when the log powers differ.
            power+=max(v['power'] for v in parents)
            logs+=max(v['log'] for v in parents)
            cost*=sum(v['cost'] for v in parents)
        else:
            for v in parents:
                power+=v['power'];logs+=v['log'];cost*=v['cost']
                require(max(cost.numerator.bit_length(),cost.denominator.bit_length())<=1024)
        require(all(max(z.numerator.bit_length(),z.denominator.bit_length())<=1024 for z in [power,logs,cost]))
        statuses=[status]+[v['standing'] for v in parents]
        constants=[uniform]+[v['uniform'] for v in parents]
        # Derive standing from every local declaration before reducing the
        # joint uniformity (where 'no' outranks 'unknown').
        if uniform=='unknown':statuses.append('unknown')
        if uniform=='no':statuses.append('conditional')
        uniform=next(s for s in ('no','unknown','yes') if s in constants)
        if assumptions:statuses.append('conditional')
        status=next(s for s in ('diagnostic','unknown','conditional','verified') if s in statuses)
        memo[k]=dict(power=power,log=logs,cost=cost,standing=status,uniform=uniform,
                     declaredUniform=declarations[k]['uniform'],declaredStanding=declarations[k]['standing'],
                     deps=deps,op=op,evidence=evidence,assumptions=assumptions)
        return memo[k]
    result=visit(target)
    # Collapse explicitly evidenced equivalences only within target ancestry.
    # A cycle can span two branches, even if neither is circular on its own.
    parent={}
    def root(v):
        while v in parent:
            v=parent[v]
        return v
    for k,ref in aliases:
        a,b=root(k),root(ref)
        if a!=b:
            parent[a]=b
    links={root(k):set() for k in memo}
    for k in memo:
        links[root(k)].update(root(i) for i in graph[k].get('deps',[]) if i in memo)
    equivalentCycles=[]
    if aliases and not cycles:
        for key in sorted(links):
            todo=[(key,[key])]
            seen={key}
            while todo:
                v,path=todo.pop()
                if key in links[v]:
                    equivalentCycles.append(path+[key])
                    break
                for u in sorted(links[v]-seen):
                    seen.add(u)
                    todo.append((u,path+[u]))
    affected={cycle[0] for cycle in equivalentCycles}
    if affected:
        while True:
            expanded=affected|{k for k,vs in links.items() if vs & affected}
            if affected==expanded:break
            affected=expanded
        for k,item in memo.items():
            if root(k) in affected:
                flags.append([k,'circular support under declared equivalence'])
                if item and item['standing']=='verified':
                    item['standing']='conditional'
    return encode(dict(target=target,result=result,
        standing='diagnostic' if diagnostic else result['standing'] if result else 'unknown',
        declarations=declarations,
        uniformityObligations={u:sorted(k for k,d in declarations.items() if d['uniform']==u)
                               for u in ('no','unknown')},
        equivalenceCycles=equivalentCycles,
        flags=flags,cycles=cycles,missing=sorted(missing),path=memo,
        outsideTarget=sorted(set(graph)-set(memo)),
        evidenceChecked=False,uniformEstimateProved=False,
        scope='For x >= e, declared C*x^p*log(x)^l. Verified means arithmetic on supplied provenance only. No proof, equivalence or independence inferred.'))


def budget(operation='audit',**kw):
    """Audit exact powers, logs, constants and explicit assumptions on a target DAG. Scalar mode uses ScaleBudgetProbe."""
    if operation=='scalar':
        from scale_budget import scale_budget_probe
        require(set(kw)<={'parameters','constraints','precision','derive'})
        import json
        require(len(json.dumps(kw))<=16384)
        return scale_budget_probe(**kw)
    require(operation=='audit')
    return audit(**kw)

