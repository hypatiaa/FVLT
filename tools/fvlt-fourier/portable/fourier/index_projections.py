"""Exact fibre keys for sampled Clifford, Hopf and zero-major-radius sphere maps."""
from fractions import Fraction
from math import gcd, lcm

from index_calculus import fail, rational, signed_groups


def spinor_readout(samples):
    if not isinstance(samples,list) or not 1<=len(samples)<=512:
        fail("Supply 1 through 512 rational spinors")
    labels,weights,s3,s2=[],[],[],[]
    for row in samples:
        if not isinstance(row,dict) or not {"label","z1","z2"}<=row.keys() or row.keys()-{"label","z1","z2","weight"}:
            fail("A spinor requires label,z1,z2 and optionally weight")
        label=row["label"]
        if not isinstance(label,str) or not 1<=len(label)<=512 or label in labels:
            fail("Spinor labels must be unique nonempty strings of up to 512 characters")
        weight=row.get("weight",1)
        if type(weight) is not int or abs(weight)>10**12:
            fail("Invalid spinor weight")
        pairs=[row["z1"],row["z2"]]
        if any(not isinstance(z,list) or len(z)!=2 for z in pairs):
            fail("Each spinor component requires [real,imaginary]")
        coords=[rational(t) for z in pairs for t in z]
        scale=lcm(*(v.denominator for v in coords))
        ints=[int(v*scale) for v in coords]
        common=gcd(*ints)
        if not common:
            fail("The zero spinor has no normalized point on S3")
        a,b,c,d=(v//common for v in ints)
        norm=a*a+b*b+c*c+d*d
        xyz=(2*(a*c+b*d),2*(b*c-a*d),a*a+b*b-c*c-d*d)
        labels.append(label)
        weights.append(weight)
        s3.append(tuple(map(str,(a,b,c,d))))
        s2.append(tuple(str(Fraction(k,norm)) for k in xyz))
    return {"S3":signed_groups(s3,weights,labels),"hopf_S2":signed_groups(s2,weights,labels)}


def sphere_key(u,v):
    # Longitude u, latitude angle v, both measured in turns.
    if v in (Fraction(1,4),Fraction(3,4)):
        return ("pole", "north" if v==Fraction(1,4) else "south")
    if Fraction(1,4)<v<Fraction(3,4):
        u,v=(u+Fraction(1,2))%1,(Fraction(1,2)-v)%1
    return (str(u),str(v))


def phase_readout(samples, *, common_leaf=None):
    if not isinstance(samples,list) or not 1<=len(samples)<=512:
        fail("Supply 1 to 512 labelled samples")
    labels,weights,clifford,hopf,sphere=[],[],[],[],[]
    for s in samples:
        if not isinstance(s,dict) or not {"label","u","v"}<=s.keys() or s.keys()-{"label","u","v","height","weight"}:
            fail("A phase sample requires label,u,v and optionally height,weight")
        label=s["label"]
        if not isinstance(label,str) or not label or len(label)>512 or label in labels:
            fail("Sample labels must be unique nonempty strings of up to 512 characters")
        u,v=rational(s["u"])%1,rational(s["v"])%1
        height=common_leaf if common_leaf is not None else rational(s.get("height",0))
        if height!="shared interior leaf" and not -1<=height<=1:
            fail("Hopf height must be between -1 and 1")
        weight=s.get("weight",1)
        if type(weight) is not int or abs(weight)>10**12:
            fail("Supply signed integer weights of magnitude at most 10^12")
        h=str(height)
        clifford.append((h,str(u) if height!=-1 else None,str(v) if height!=1 else None))
        hopf.append((h,str((u-v)%1) if height not in (-1,1) else None))
        sphere.append(sphere_key(u,v))
        labels.append(label)
        weights.append(weight)
    return {"S3":signed_groups(clifford,weights,labels),
            "hopf_S2":signed_groups(hopf,weights,labels),
            "squeezed_pair_S2":signed_groups(sphere,weights,labels)}


def viewer_samples(doc):
    if not isinstance(doc,dict) or doc.get("schema") not in ("fv-comb-hopf-lift/0.2","fv-comb-hopf-lift/0.3"):
        fail("Expected an FVLT comb/Hopf lift export with exact carrier and offset")
    teeth=doc.get("teeth")
    if not isinstance(teeth,list) or not 1<=len(teeth)<=512:
        fail("The lift export needs 1 through 512 teeth")
    if "rho" not in doc:
        fail("Missing common-leaf radius rho")
    # The viewer writes rho as a floating-point string. Use it only to decide
    # whether the recorded leaf is collapsed. Never infer an exact latitude.
    from decimal import Decimal, InvalidOperation
    try:
        rho=Decimal(str(doc["rho"]))
    except (InvalidOperation, ValueError):
        fail("Invalid viewer radius")
    if not rho.is_finite() or rho<0:
        fail("Expected a finite nonnegative radius")
    samples=[]
    for t in teeth:
        if not isinstance(t,dict) or not {"c","carrier","offset"}<=t.keys():
            fail("A tooth lacks its label or exact pi-unit phases")
        samples.append({"label":str(t["c"]),"u":rational(t["carrier"])/2,
                        "v":rational(t["offset"])/2})
    return samples,"shared interior leaf" if rho else -1
