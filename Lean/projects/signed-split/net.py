"""Run beside the pinned knot_phase module on Nucleus after the JEPA reveal."""
from knot_phase import rows
for x in (10007,40009,160001,640007,2560009,65,2347,3911):
    B = R = P = G = 0
    for _,v in rows(x):
        q = sum(z*z for z in v)
        b = sum(v)**2-q
        B += b
        R += max(0,b)
        if len(v)<2:
            assert b==0
            continue
        k=len(v)//2
        l,r=sum(v[:k]),sum(v[k:])
        G += (l-r)**2
        P += max(0,2*l*l+2*r*r-q)
    print(x,B,R,P,G,max(0,B+G))
