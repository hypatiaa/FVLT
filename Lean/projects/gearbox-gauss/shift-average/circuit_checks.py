"""Independent state-vector simulation. NumPy required. No Lean imports."""
import numpy as np
from math import sqrt

def retained(L, r, u, v):
    m = L**2
    x = [u//m**i % m for i in reversed(range(r))]
    y = [v//m**i % m for i in range(r)]
    return sum(a*b/m for a,b in zip(x,y)) + sum(
        a*(b//L)/(m*L) for a,b in zip(y,x[1:]))

def test(L, r, seed):
    n = L**(2*r)
    rng = np.random.default_rng(seed)
    h = rng.normal(size=(n*2,n*2)) + 1j*rng.normal(size=(n*2,n*2))
    U = np.linalg.qr(h)[0]
    A = U[::2,::2]
    z = np.arange(n)
    S = np.exp(2j*np.pi*np.outer(z,z)/n)/sqrt(n)
    V = np.array([[np.exp(2j*np.pi*retained(L,r,x,y))/sqrt(n)
                   for x in z] for y in z])
    residual = S/V
    target = np.vdot(V,A)/n*S
    # Input columns in parallel. Prepare memory label u and copy to data.
    state = np.zeros((n,2*n),complex)
    state[z,2*z] = S[:,0]
    state = state @ U.T
    state *= np.repeat(V.conj().T*sqrt(n),2,axis=1)
    ancilla = S.conj().T @ state[:,::2] @ S.conj()
    reference = S*ancilla[0,0]
    # Memory register is projected on the uniform state after the joint phase.
    joint = np.zeros_like(A)
    for x in z:
        a = np.zeros((n*2,n),complex)
        a[2*x,x] = 1
        a = U @ a
        a *= np.repeat(residual,2,axis=0)
        joint[:,x] = (a @ S[:,0].conj())[::2]
    # Apply each controlled branch to basis vectors before recombining.
    def run(B,reverse=False):
        answer = np.zeros_like(B)
        for a in z:
            for t in z:
                pre = np.roll(np.diag(S[t,:]*sqrt(n)),a,axis=0)
                post = np.roll(np.diag(S[:,a].conj()*sqrt(n)),
                               -t if reverse else t,axis=0)
                answer += abs(S[a,0]*S[t,0])**2*(post @ B @ pre)
        return answer
    direct = run(joint)
    err = max(np.max(abs(reference-target)),np.max(abs(direct-target/sqrt(n))),
              np.max(abs(joint-residual*A/sqrt(n))))
    wrong = np.max(abs(run(joint,True)-target/sqrt(n)))
    assert err < 1e-12 and wrong > 1e-6
    print(f'L={L} r={r} N={n} max error {err:.3g}, reversed output shift {wrong:.3g}')

for params in [(2,1,33),(3,1,41),(2,2,77),(3,2,96)]:
    test(*params)
