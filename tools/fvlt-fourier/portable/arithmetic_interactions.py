"""Group signed records within their original packets."""
from collections import defaultdict
from signed_energy import Q, encode, rational, require, integer, tags, label
import math


def spectrum(operation='matrix', **kw):
    """Exact packet Gram matrix. Group by named labels or explicitly split overlapping memberships."""
    if operation=='vernier':
        require(set(kw)=={'conductors','detail'})
        page=kw['detail']
        qs=kw['conductors']
        require(qs==[q for q in range(1,73) if 72%q==0])
        require(page['kind']=='blocks' and page['offset']==0 and page['next_offset'] is None)
        require(1<=len(page['items'])==page['count']<=512//len(qs))
        records=[]
        for i,item in enumerate(page['items']):
            require(type(item['G']) is list and len(item['G'])==len(qs))
            records.extend(dict(value=v,packet=i,labels={'conductor':q})
                           for q,v in zip(qs,item['G']))
        return spectrum(records=records,groupBy=['conductor'])
    require(operation=='matrix' and set(kw)<={'records','groupBy','memberships','normalization'})
    records=kw['records']
    require(1<=len(records)<=512)
    group=kw.get('groupBy',[])
    multi=kw.get('memberships',False)
    require(type(multi) is bool and (not group if multi else 1<=len(group)<=4))
    require(len(set(group))==len(group))
    mode=kw.get('normalization','none')
    require(mode in ('none','weight','diagonal'))
    ids={}
    vectors=defaultdict(lambda:defaultdict(Q))
    weights={}
    original=defaultdict(Q)
    counts=defaultdict(int)
    overlaps=duplicates=0
    diagonal=0
    denom=1
    for r in records:
        require(set(r)<={'packet','value','weight','labels','members'})
        p=label(r.get('packet','all'))
        require(not isinstance(p,list))
        w=rational(r.get('weight',1))
        value=rational(r['value'])
        denom=math.lcm(denom,value.denominator,w.denominator)
        require(denom.bit_length()<=192)
        require(w>0 and weights.setdefault(p,w)==w)
        original[p]+=value
        counts[p]+=1
        diagonal+=w*value**2
        fields=tags(r.get('labels',{}))
        if multi:
            members=r['members']
            require(type(members) is list and 1<=len(members)<=8)
            parts=[(label(k),) for k in members]
            require(len(set(parts))==len(parts))
            overlaps+=int(len(parts)>1)
            duplicates+=len(parts)-1
        else:
            require('members' not in r)
            parts=[tuple(tuple(fields[k]) if isinstance(fields[k],list) else fields[k] for k in group)]
        for key in parts:
            idx=ids.setdefault(key,len(ids))
            require(len(ids)<=32)
            vectors[p][idx]+=value/len(parts)
    n=len(ids)
    matrix=[[Q(0) for _ in ids] for _ in ids]
    positive=[[Q(0) for _ in ids] for _ in ids]
    negative=[[Q(0) for _ in ids] for _ in ids]
    pos=neg=0
    for p,v in vectors.items():
        require(sum(v.values())==original[p])
        for i,a in v.items():
            for j,b in v.items():
                term=weights[p]*a*b
                matrix[i][j]+=term
                if i!=j:
                    positive[i][j]+=max(term,0)
                    negative[i][j]+=min(term,0)
                    pos+=max(term,0)
                    neg+=min(term,0)
    total=sum(weights[p]*s*s for p,s in original.items())
    trace=sum(matrix[i][i] for i in range(n))
    require(total==trace+pos+neg==sum(map(sum,matrix)))
    div={'none':1,'weight':sum(weights.values()),'diagonal':diagonal}[mode]
    require(div>0)
    return encode(dict(groups=[list(k) for k in ids],groupBy=group,matrix=matrix,trace=trace,
        positiveMatrix=positive,negativeMatrix=negative,positiveCross=pos,negativeCross=neg,energy=total,endpointDiagonal=diagonal,
        withinGroupResidual=trace-diagonal,acrossGroupCancellation=-neg,
        normalization=mode,divisor=div,normalizedEnergy=total/div,
        normalizedMatrix=[[a/div for a in r] for r in matrix] if mode!='none' else None,
        overlappingRecords=overlaps,extraMemberships=duplicates,
        assignment='equal mass split' if multi else 'disjoint tuples',
        records=len(records),packets=len(weights),occupiedCells=sum(map(len,vectors.values())),
        mergedRecords=sum(counts.values())+duplicates-sum(map(len,vectors.values())),
        verified=True,scope='Exact Gram sums. Label aggregation loses individual identities and order. No eigenvalue or uniform inference.'))

