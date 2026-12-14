"""Finite factor-base relations and exact labelled fibres for FVLT readouts."""
from fractions import Fraction
from math import isqrt, lcm, prod
from itertools import islice

from engine import ToolError, arithmetic_sieve, factorize


def fail(message):
    raise ToolError("INVALID_ARGUMENT", message)


def integral(x, lo, hi, label):
    if type(x) is not int or not lo <= x <= hi:
        fail(f"{label} must be an integer from {lo} through {hi}")
    return x


def rational(x):
    if isinstance(x,Fraction):
        if max(x.numerator.bit_length(),x.denominator.bit_length())>4096:
            fail("Combined rational phase exceeds 4096 bits")
        return x
    if type(x) not in (str, int) or len(str(x)) > 128:
        fail("Expected an integer or an exact rational string (up to 128 characters)")
    try:
        return Fraction(x)
    except (ValueError, ZeroDivisionError):
        fail("Invalid rational value")


def prime(x):
    return x >= 2 and all(x % d for d in range(2, isqrt(x) + 1))


def wheel(p, g):
    integral(p, 2, 4093, "p")
    if not prime(p):
        fail("The modular wheel requires a prime modulus")
    order = p - 1
    checks = [q for q, _ in factorize(order)]
    def primitive(a):
        return all(pow(a, order // q, p) != 1 for q in checks)
    if g is None:
        g = next(a for a in range(1, p) if primitive(a))
    integral(g, 1, p - 1, "generator")
    if not primitive(g):
        fail("The supplied generator must have order p-1")
    return g


def solve_component(rows, width, q, exp):
    """Unit pivots over Z/q^exp; selected original rows certify full rank mod q."""
    mod = q ** exp
    pivots = {}
    used = []
    for index, (coeff, rhs, _) in enumerate(rows):
        v = [x % mod for x in (*coeff, rhs)]
        for col, basis in pivots.items():
            scale = v[col]
            v = [(a - scale*b) % mod for a,b in zip(v,basis)]
        col = next((j for j in range(width) if v[j] % q), None)
        if col is None:
            continue
        inv = pow(v[col], -1, mod)
        v = [a*inv % mod for a in v]
        for j, basis in pivots.items():
            scale = basis[col]
            pivots[j] = [(a - scale*b) % mod for a,b in zip(basis,v)]
        pivots[col] = v
        used.append(index)
        if len(pivots) == width:
            break
    answers = [pivots[j][-1] for j in range(width)] if len(pivots) == width else None
    return mod, used, answers


def calibration(p, g, seats, steps):
    # Include primes in the canonical representatives of all unit seats. Thus
    # a complete wheel contains at least the degree-one rows for this basis.
    representatives = {s:s % p for s in seats if s % p}
    base = sorted({q for r in representatives.values() for q,_ in factorize(r)})
    order = p - 1
    rows = []
    residue = 1
    for k in range(steps):
        n = residue
        coeff = []
        for q in base:
            e = 0
            while n % q == 0:
                e += 1
                n //= q
            coeff.append(e)
        if n == 1 and any(coeff):
            rows.append((coeff,k,residue))
        residue = residue*g % p
    parts = [solve_component(rows,len(base),q,e) for q,e in factorize(order)]
    selected = sorted({i for _,indices,_ in parts for i in indices})
    complete = all(solution is not None for _,_,solution in parts)
    result = dict(factor_base=base, steps_scanned=steps, smooth_relation_count=len(rows),
                  status="calibrated" if complete else "insufficient_relations",
                  component_ranks={str(m):len(idx) for m,idx,_ in parts},
                  relations=[dict(coefficients=rows[i][0],exponent=rows[i][1],
                                  representative=rows[i][2]) for i in selected])
    if not complete:
        return result, {}
    logs = {q:sum(sol[i]*(order//m)*pow(order//m,-1,m) for m,_,sol in parts) % order
            for i,q in enumerate(base)}
    seat_logs = {s:sum(e*logs[q] for q,e in factorize(r)) % order
                 for s,r in representatives.items()}
    if any(pow(g,k,p) != s % p for s,k in seat_logs.items()):
        raise ArithmeticError("Calibration failed independent modular exponentiation")
    result.update(base_steps=logs, seat_steps=seat_logs)
    return result, seat_logs


def seat_integer(x):
    if type(x) is str and x.isascii() and x.isdecimal() and len(x)<=128:
        x=int(x)
    return integral(x,2,10**128-1,"prime")


def verify_seat(q,certificates,checked):
    if q in checked:
        return
    if q<=2**32-1:
        if not prime(q):
            fail("Composite factor in atom or certificate")
    else:
        cert=certificates.get(str(q))
        if not isinstance(cert,dict) or set(cert)!={"witness","factors"}:
            fail(f"Supply a Lucas primality certificate for {q}")
        w=seat_integer(cert["witness"])
        terms=cert["factors"]
        if not isinstance(terms,list) or not 1<=len(terms)<=128 or not w<q:
            fail("Malformed Lucas certificate")
        remaining=q-1
        if pow(w,q-1,q)!=1:
            fail("Lucas witness fails the order check")
        for pair in terms:
            if not isinstance(pair,list) or len(pair)!=2:
                fail("A certificate factor requires [prime, multiplicity]")
            t=seat_integer(pair[0])
            m=integral(pair[1],1,q.bit_length(),"multiplicity")
            if t>=q or remaining%t or pow(w,(q-1)//t,q)==1:
                fail("Invalid Lucas factor or witness")
            for _ in range(m):
                if remaining%t:
                    fail("Invalid factor multiplicity")
                remaining//=t
            verify_seat(t,certificates,checked)
        if remaining!=1:
            fail("The certificate must factor all of prime minus one")
    checked.add(q)


def atom_factors(N, factors, certificates):
    if not isinstance(certificates,dict) or (factors is None and certificates):
        fail("Prime certificates accompany factored atoms")
    if factors is None:
        return factorize(integral(720 if N is None else N,1,10**12,"N"))
    if N is not None:
        fail("Supply N or factors, not both")
    if not isinstance(factors,list) or len(factors)>64:
        fail("Supply at most 64 distinct prime seats")
    result = []
    checked=set()
    for pair in factors:
        if not isinstance(pair,list) or len(pair)!=2:
            fail("Each factor is [prime, exponent cap]")
        q = seat_integer(pair[0])
        a = integral(pair[1],1,10**6,"exponent cap")
        verify_seat(q,certificates,checked)
        if any(s==q for s,_ in result):
            fail("Seat primes must be distinct")
        result.append((q,a))
    return result


def mobius(address):
    return 0 if any(e>1 for e in address) else (-1)**sum(address)


def signed_groups(keys, weights, labels=None):
    groups = {}
    for i,(key,weight) in enumerate(zip(keys,weights,strict=True)):
        if key not in groups:
            groups[key] = dict(key=key, count=0, positive=0, negative=0, zero=0, net=0)
            if labels is not None:
                groups[key]["members"] = []
        row = groups[key]
        row["count"] += 1
        row["positive"] += max(weight,0)
        row["negative"] += max(-weight,0)
        row["zero"] += weight==0
        row["net"] += weight
        if labels is not None:
            row["members"].append(labels[i])
    bins = list(groups.values())
    return dict(fibres=bins, signed_total=sum(r["net"] for r in bins),
                within_fibre_cancelled_pairs=sum(min(r["positive"],r["negative"]) for r in bins),
                absolute_net_bound=sum(abs(r["net"]) for r in bins))


def atom_readout(N, factors, p, generator, relation_steps, start, limit, certificates):
    fac = atom_factors(N,factors,certificates)
    primes = [s for s,_ in fac]
    size = prod(cap+1 for _,cap in fac)
    if type(start) is str and start.isascii() and start.isdecimal() and len(start)<=len(str(size)):
        start=int(start)
    if type(start) is not int or not 0<=start<size:
        fail("start must be an integer address index inside the atom")
    limit = integral(limit,1,512,"limit")
    g = wheel(p,generator)
    steps = p-1 if relation_steps is None else integral(relation_steps,0,p-1,"relation_steps")
    cert,logs = calibration(p,g,primes,steps)
    points = []
    for index in range(start,min(size,start+limit)):
        n = index
        address = []
        for _,cap in fac:
            n,e = divmod(n,cap+1)
            address.append(e)
        residue = prod(pow(q,e,p) for q,e in zip(primes,address)) % p
        j = None
        if residue and cert["status"]=="calibrated":
            j = sum(e*logs[q] for q,e in zip(primes,address) if e) % (p-1)
        # Very large divisors remain exactly represented by their exponents.
        value = (str(prod(q**e for q,e in zip(primes,address)))
                 if sum(e*q.bit_length() for q,e in zip(primes,address)) <= 256 else None)
        points.append(dict(index=str(index), address=address, value=value, residue=residue,
                           wheel_position=j, mobius=mobius(address)))
    stop = start+len(points)
    return dict(prime_powers=fac,p=p,generator=g,wheel_order=p-1,calibration=cert,
                total_addresses=str(size),whole_atom=start==0 and stop==size,
                next_start=str(stop) if stop<size else None,points=points,
                residue_fibres=signed_groups((v["residue"] for v in points),
                    (v["mobius"] for v in points),[v["index"] for v in points]))


def mertens_readout(X,p,generator,harmonic=False):
    X=integral(X,0,1000000,"X")
    g=wheel(p,generator)
    mu=arithmetic_sieve(X)[1] if X else [0]
    report=signed_groups((n%p for n in range(1,X+1)),islice(mu,1,None))
    powers={pow(g,j,p):j for j in range(p-1)}
    for row in report["fibres"]:
        row["wheel_position"]=powers.get(row["key"])
    result=dict(X=X,p=p,generator=g,M=report["signed_total"],residue_fibres=report,
                ring_identity="sum of primitive n-th roots = mu(n); sum for 1 <= n <= X = M(X)")
    if harmonic:
        if X>2048:
            fail("Exact harmonic-weight output supports X through 2048")
        denominator=lcm(*range(1,X+1))
        harmonics=[0]
        for k in range(1,X+1):
            harmonics.append(harmonics[-1]+denominator//k)
        weighted=signed_groups((n%p for n in range(1,X+1)),
                               (mu[n]*harmonics[X//n] for n in range(1,X+1)))
        for key in ("signed_total","absolute_net_bound","within_fibre_cancelled_pairs"):
            weighted[key]=str(Fraction(weighted[key],denominator))
        weighted["within_fibre_matched_mass"]=weighted.pop("within_fibre_cancelled_pairs")
        for row in weighted["fibres"]:
            for key in ("positive","negative","net"):
                row[key]=str(Fraction(row[key],denominator))
        result["harmonic_remainder"]=weighted
    return result
