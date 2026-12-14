"""Multiplicative convolution of signed divisor measures on two coprime shells."""
from math import gcd

from dual_fock import dual_fock_crt
from engine import factorize
from index_calculus import calibration, fail, integral, mobius, signed_groups, wheel


def divisor_measure(n):
    values=[(1,1)]
    for q,cap in factorize(n):
        values=[(d*q**e,mu*mobius([e])) for d,mu in values for e in range(cap+1)]
    return values


def dual_readout(n1,n2,p,generator,modes1,modes2,cutoff=None):
    integral(n1,1,1000000,"n1")
    integral(n2,1,1000000,"n2")
    if gcd(n1,n2)!=1:
        fail("Dual CRT shells require coprime periods")
    g=wheel(p,generator)
    if (modes1 is None)!=(modes2 is None):
        fail("Supply both sparse Fourier inputs or omit both for the unit-tone example")
    if modes1 is None:
        modes1,modes2=[[1%n1,1,0]],[[1%n2,1,0]]
    left,right=divisor_measure(n1),divisor_measure(n2)
    def bins(pairs):
        return signed_groups((d%p for d,_ in pairs),(mu for _,mu in pairs))
    sources=[bins(x) for x in (left,right)]
    # Carry the three sign counts, including zero, through the multiplication map.
    merged={}
    for a in sources[0]["fibres"]:
        for b in sources[1]["fibres"]:
            residue=a["key"]*b["key"]%p
            count=a["count"]*b["count"]
            pos=a["positive"]*b["positive"]+a["negative"]*b["negative"]
            neg=a["positive"]*b["negative"]+a["negative"]*b["positive"]
            acc=merged.setdefault(residue,[0,0,0])
            acc[0]+=count
            acc[1]+=pos
            acc[2]+=neg
    direct=divisor_measure(n1*n2)
    total=bins(direct)
    actual={row["key"]:[row["count"],row["positive"],row["negative"]] for row in total["fibres"]}
    if actual!=merged:
        raise ArithmeticError("Signed residue convolution disagrees with direct divisor enumeration")
    fourier=dual_fock_crt(n1,n2,modes1,modes2)
    cert,_=calibration(p,g,[q for q,_ in factorize(n1*n2)],p-1)
    report=dict(n1=n1,n2=n2,N=n1*n2,p=p,generator=g,calibration=cert,divisor_counts=[len(left),len(right),len(direct)],
                factor_measures=sources,product_measure=total,convolution_verified=True,
                fourier=fourier)
    if cutoff is not None:
        integral(cutoff,0,n1*n2,"X")
        report["cutoff_divisor_measure"]=bins([(d,mu) for d,mu in direct if d<=cutoff])
    return report
