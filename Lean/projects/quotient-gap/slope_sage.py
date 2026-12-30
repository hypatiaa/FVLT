"""Run with Sage Python on Nucleus."""
from sage.all import ZZ, QQ, vector, matrix
for k in range(2,10):
    m=2**k
    X=[]; Y=[]; S=0
    for j in range(2,k+1):
        L=2**j; q=L//4
        for b in range(0,m,L):
            x=vector(ZZ,[0]*b+[1]*(2*q)+[-1]*(2*q)+[0]*(m-L-b))
            y=vector(ZZ,[0]*b+([1]*q+[-1]*(2*q)+[1]*q)+[0]*(m-L-b))
            v=vector(ZZ,list(__import__('itertools').accumulate(y)))
            assert x*v==2*q*q
            X.append(x);Y.append(y);S+=QQ(x*v)/L
    for rows in [X,Y]:
        G=matrix(ZZ,rows)
        assert (G*G.transpose()).is_diagonal()
    assert 8*S==m*(k-1)
    print((m,len(X),2*S))
