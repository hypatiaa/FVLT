"""Finite rank-two unitary groups over imaginary quadratic integer rings."""

from collections import Counter
from fractions import Fraction
from math import gcd, isqrt, lcm

from transfer import gaussian_scalar_reader, invalid


def _integer(x, name, low, high):
    if type(x) is not int or not low <= x <= high:
        invalid(f"{name} must be an integer between {low} and {high}")
    return x


def _order(discriminant):
    d = _integer(discriminant, "discriminant", -1_000_000, -3)
    if d % 4 == 1:
        rad, trace, norm = d, 1, (1-d)//4
    elif d % 4 == 0 and (d//4) % 4 in (2, 3):
        rad, trace, norm = d//4, 0, -d//4
    else:
        invalid("discriminant must be a negative fundamental discriminant")
    if any(rad % (j*j) == 0 for j in range(2, isqrt(abs(rad))+1)):
        invalid("discriminant must be fundamental (squarefree radicand)")
    return trace, norm


class Ring:
    """Store a+b*w as a+q*b, using w²=trace*w-norm, q=p^k."""

    def __init__(self, p, k, discriminant, component):
        self.p, self.k, self.q = p, k, p**k
        t, n = self.trace, self.norm = _order(discriminant)
        q = self.q
        self.coords = [(i % q, i // q) for i in range(q*q)]
        self.elements = range(q*q)
        self.add = [[self.code(a+c, b+d) for c,d in self.coords] for a,b in self.coords]
        self.mul = [[self.code(a*c-n*b*d, a*d+b*c+t*b*d) for c,d in self.coords] for a,b in self.coords]
        self.neg = [self.code(-a,-b) for a,b in self.coords]
        self.bar = [self.code(a+t*b,-b) for a,b in self.coords]
        self.inv = {x: row.index(1) for x, row in enumerate(self.mul) if 1 in row}
        roots = [r for r in range(p) if (r*r-t*r+n) % p == 0]
        self.roots = roots
        self.kind = ("inert", "ramified", "split")[len(roots)]
        if self.kind != "split" and component is not None:
            invalid("split_component is available only at split primes")
        self.component = _integer(0 if component is None else component, "split_component", 0, 1)
        self.precision = k * (2 if self.kind == "ramified" else 1)
        self.branch = self.lift(roots[self.component], k) if self.kind == "split" else None
        self.uniformizer = (p, 0)
        if self.kind == "ramified":
            r = roots[0]
            # For Gaussian dyadic input use 1+i, a generator of the maximal ideal.
            if discriminant == -4:
                r = -1
            self.uniformizer = (-r, 1)

    def lift(self, r, digits):
        power = self.p
        for _ in range(1, digits):
            step = -((r*r-self.trace*r+self.norm)//power) * pow(2*r-self.trace, -1, self.p)
            r += (step % self.p)*power
            power *= self.p
        return r

    def code(self, a, b):
        return a % self.q + self.q*(b % self.q)

    def element(self, value):
        pair = value if isinstance(value, list) else [value, 0]
        if len(pair) != 2:
            invalid("A quadratic entry must be an integer or [a,b]")
        for x in pair:
            _integer(x, "quadratic entry", -(10**32-1), 10**32-1)
        return self.code(*pair)

    def vector(self, value, name):
        if not isinstance(value, list) or len(value) != 2:
            invalid(f"{name} needs two entries")
        return tuple(self.element(x) for x in value)

    def matrix(self, value, name):
        if not isinstance(value, list) or len(value) != 2:
            invalid(f"{name} must be a 2 by 2 matrix")
        return (*self.vector(value[0], name), *self.vector(value[1], name))

    def reduction(self, depth):
        """Canonical representatives modulo the selected local uniformizer power."""
        p = self.p
        if self.kind == "split":
            return [(a+b*self.branch) % p**depth for a,b in self.coords]
        if self.kind == "inert" or depth % 2 == 0:
            m = p**(depth if self.kind == "inert" else depth//2)
            return [self.code(a % m, b % m) for a,b in self.coords]
        m = p**(depth//2)
        r = self.roots[0]
        return [self.code(a % m + m*((a//m+r*(b//m)) % p), b % m)
                for a,b in self.coords]

    def dot(self, a, b, c, d):
        return self.add[self.mul[a][c]][self.mul[b][d]]

    def matmul(self, x, y):
        a,b,c,d = x
        e,f,g,h = y
        dot = self.dot
        return (dot(a,b,e,g), dot(a,b,f,h), dot(c,d,e,g), dot(c,d,f,h))

    def det(self, x):
        a,b,c,d = x
        return self.add[self.mul[a][d]][self.neg[self.mul[b][c]]]

    def inverse(self, x):
        a,b,c,d = x
        scal = self.mul[self.inv[self.det(x)]]
        return (scal[d], scal[self.neg[b]], scal[self.neg[c]], scal[a])

    def adjoint(self, x):
        a,b,c,d = x
        return (self.bar[a],self.bar[c],self.bar[b],self.bar[d])

    def encoded_matrix(self, x):
        return [[list(self.coords[a]) for a in row] for row in (x[:2],x[2:])]


def _vp(x, p):
    if not x:
        raise ValueError("valuation of zero needs an explicit infinity marker")
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e


def _valuations(r, a, b):
    den = lcm(a.denominator, b.denominator)
    x, y = int(a*den), int(b*den)
    labels = [f"w={s} mod {r.p}" for s in r.roots] if r.kind == "split" else [r.kind]
    if not (x or y):
        return dict.fromkeys(labels, None)
    den_val = _vp(den, r.p)
    norm = x*x + r.trace*x*y + r.norm*y*y
    if r.kind == "ramified":
        vals = [_vp(norm, r.p)-2*den_val]
    elif r.kind == "inert":
        vals = [min(_vp(z, r.p) for z in (x,y) if z)-den_val]
    else:
        total = _vp(norm, r.p)
        vals = []
        for s in r.roots:
            z = x + y*r.lift(s, total+1)
            vals.append((min(_vp(z,r.p),total) if z else total) - den_val)
    return dict(zip(labels, vals))


def _cartan(r, exponents, root, coefficient):
    if not isinstance(exponents, list) or len(exponents) != 2:
        invalid("Finite rank-two mode requires two Cartan exponents")
    e = [_integer(v, "exponents", -32, 32) for v in exponents]
    if e[0] < e[1]:
        invalid("Cartan exponents must be dominant (weakly decreasing)")
    if (not isinstance(root, list) or len(root) != 2 or
            any(type(i) is not int for i in root) or sorted(root) != [0,1]):
        invalid("root must be [0,1] or [1,0]")
    parts = coefficient if isinstance(coefficient, list) else [coefficient, 0]
    if len(parts) != 2:
        invalid("coefficient must be a rational scalar or pair")
    scalar = gaussian_scalar_reader()
    a,b = map(scalar, parts)
    shift = e[root[0]]-e[root[1]]
    u,v = map(Fraction, r.uniformizer)
    if shift < 0:
        norm = u*u+r.trace*u*v+r.norm*v*v
        u,v = (u+r.trace*v)/norm,-v/norm
    c,d = a,b
    for _ in range(abs(shift)):
        c,d = c*u-r.norm*d*v,c*v+d*u+r.trace*d*v
    before, after = _valuations(r,a,b), _valuations(r,c,d)
    precision = r.precision + shift
    return dict(exponents=e, root=root, conjugation="a u a^-1", valuation_shift=shift,
                scope="Ambient GL_2 elementary root coordinate in the displayed basis",
                uniformizer=list(r.uniformizer), coefficient=[str(a),str(b)],
                transformed_coefficient=[str(c),str(d)],
                valuation_before=before, valuation_after=after, zero_has_infinite_valuation=not (a or b),
                integral_after={label:value is None or value >= 0 for label,value in after.items()},
                input_absolute_precision=r.precision, output_absolute_precision=precision,
                precision_loss=max(0,-shift), has_positive_output_precision=precision>0)



def _unitary_census(r, h, flag, operator, target, flag_depth, test_depth, test_kind):
    if r.adjoint(h) != h or r.det(h) not in r.inv:
        invalid("gram must be Hermitian with unit determinant in the finite ring")
    u,v = flag
    if len({(r.mul[z][u],r.mul[z][v]) for z in r.elements}) != len(r.elements):
        invalid("flag must generate a primitive rank-one direct summand")

    def dual(x,y):
        a,b = r.bar[x], r.bar[y]
        return r.dot(a,b,h[0],h[2]), r.dot(a,b,h[1],h[3])

    residue, level, cutoff = (r.reduction(j) for j in (1, flag_depth, test_depth))
    fu,fv = dual(u,v)
    flag_norm = r.dot(fu,fv,u,v)
    if residue[flag_norm] != 0:
        invalid("the chosen flag must be isotropic in the residue form")
    first, second = [], []
    partner = None
    for x in r.elements:
        for y in r.elements:
            a,b = dual(x,y)
            norm = r.dot(a,b,x,y)
            if norm == h[0]:
                first.append((x,y,a,b))
            if norm == h[3]:
                second.append((x,y))
            if flag_norm == 0 and partner is None and norm == 0 and r.dot(fu,fv,x,y) == 1:
                partner = (x,y)

    def flag_coords(g):
        return r.dot(g[0],g[1],u,v), r.dot(g[2],g[3],u,v)

    def in_flag(g, reduction):
        x,y = flag_coords(g)
        return reduction[r.det((u,x,v,y))] == 0

    def unipotent(g):
        return (residue[r.add[g[0]][g[3]]] == residue[r.code(2,0)] and
                residue[r.det(g)] == 1)

    line_keys = {}
    def flag_line(x,y):
        key = (level[x],level[y])
        if key not in line_keys:
            # Two primitive generators represent the same line exactly when
            # they differ by a unit of the local quotient.
            orbit = {(level[r.mul[z][x]],level[r.mul[z][y]]) for z in r.inv}
            canonical = min(orbit)
            line_keys.update(dict.fromkeys(orbit, canonical))
        return line_keys[key]

    group = Counter()
    hits = Counter()
    coset_sizes = Counter()
    coset_hits = Counter()
    conjugates = set()
    target_residue = tuple(cutoff[a] for a in target)
    operator_unitary = r.matmul(r.adjoint(operator),r.matmul(h,operator)) == h
    base_line = flag_line(u,v)
    for x,y,a,b in first:
        for z,w in second:
            if r.dot(a,b,z,w) != h[1]:
                continue
            # Hermitian symmetry supplies the fourth constraint. Since H has
            # unit determinant, these two columns form an invertible matrix.
            g = (x,z,y,w)
            conj = r.matmul(r.matmul(g,operator),r.inverse(g))
            conjugates.add(conj)
            if test_kind == "matrix_target":
                hit = all(cutoff[value] == wanted for value,wanted in zip(conj,target_residue))
            else:
                hit = operator_unitary and in_flag(conj,cutoff)
                if test_kind == "pro_unipotent":
                    hit = hit and unipotent(conj)
            line = flag_line(*flag_coords(g))
            coset_sizes[line] += 1
            coset_hits[line] += hit
            group["full"] += 1
            hits["full"] += hit
            if line == base_line:
                group["iwahori"] += 1
                hits["iwahori"] += hit
                if unipotent(g):
                    group["pro_unipotent"] += 1
                    hits["pro_unipotent"] += hit

    orbital = {s: dict(hits=hits[s], order=order, probability=str(Fraction(hits[s],order)))
               for s,order in group.items()}
    basis = None if partner is None else r.encoded_matrix((u,partner[0],v,partner[1]))
    return dict(group_order=group["full"], iwahori_order=group["iwahori"],
                pro_unipotent_order=group["pro_unipotent"], flag_index=len(coset_sizes),
                iwahori_share=str(Fraction(group["iwahori"],group["full"])),
                pro_unipotent_share=str(Fraction(group["pro_unipotent"],group["full"])),
                selected_flag_norm=list(r.coords[flag_norm]), witt_basis=basis,
                full_conjugacy_orbit_size=len(conjugates),
                centralizer_order=group["full"]//len(conjugates),
                orbital=orbital, test_kind=test_kind, flag_depth=flag_depth, test_depth=test_depth,
                operator_in_group=operator_unitary,
                flag_cosets=[dict(line=[list(r.coords[a]) for a in key], size=size, hits=coset_hits[key])
                             for key,size in sorted(coset_sizes.items())])


def padic_cartan_coset_probe(p, k=None, discriminant=None, gram=None, flag=None, flag_depth=None,
                             operator=None, target=None, test_depth=None, test_kind=None,
                             split_component=None, exponents=None, root=None, coefficient=None,
                             mode="unitary", depth=None):
    """Use a finite unitary quotient or the split GL Cartan counting formulas."""
    if mode == "split_gl":
        if any(x is not None for x in (k,discriminant,gram,flag,flag_depth,operator,target,test_depth,
                                        test_kind,split_component,root,coefficient)):
            invalid("split_gl accepts only p, exponents, and depth")
        from split_iwahori import split_cartan_report
        return split_cartan_report(p, [1,0] if exponents is None else exponents,
                                  1 if depth is None else depth)
    if mode != "unitary" or depth is not None:
        invalid("Use mode unitary or split_gl; depth belongs to split_gl only")
    p = _integer(p, "p", 2, 11)
    k = _integer(1 if k is None else k, "k", 1, 3)
    if p not in (2,3,5,7,11) or p**k > 11:
        invalid("Finite enumeration requires prime p and p^k at most 11")
    discriminant = -4 if discriminant is None else discriminant
    r = Ring(p,k,discriminant,split_component)
    level = _integer(1 if flag_depth is None else flag_depth,"flag_depth",1,r.precision)
    test = "matrix_target" if test_kind is None else test_kind
    if test not in ("matrix_target","iwahori","pro_unipotent"):
        invalid("unknown test_kind")
    if test != "matrix_target" and target is not None:
        invalid("target is available only for a matrix_target test")
    default_cutoff = r.precision if test == "matrix_target" else level
    cutoff = _integer(default_cutoff if test_depth is None else test_depth,"test_depth",1,r.precision)
    h = r.matrix([[0,1],[1,0]] if gram is None else gram,"gram")
    f = r.vector([1,0] if flag is None else flag,"flag")
    t = r.matrix([[1,0],[0,0]] if operator is None else operator,"operator")
    wanted = t if target is None else r.matrix(target,"target")
    cartan = _cartan(r,[1,0] if exponents is None else exponents,
                     [0,1] if root is None else root,1 if coefficient is None else coefficient)
    result = _unitary_census(r,h,f,t,wanted,level,cutoff,test)
    return dict(kind="padic_cartan_coset_probe", mode="unitary",
                standing="Exact counting on a finite quadratic integer quotient and exact Cartan coefficient arithmetic",
                normalization="Each averaging group has total counting probability 1; hits count conjugators g with test(g T g^-1)=1.",
                flag_model="Primitive-line stabilizer at flag_depth; pro-unipotent also requires unipotent residue action. Ramified counts use this finite integral model.",
                congruence_scope="Flag and target tests use the selected local component. The conjugacy orbit and centralizer use the full quadratic quotient.",
                p=p, k=k, discriminant=discriminant, splitting=r.kind, modulus=r.q,
                basis=dict(trace=r.trace,norm=r.norm), uniformizer_precision=r.precision,
                split_component=r.component if r.kind == "split" else None,
                component_root_mod_pk=r.branch,
                gram=r.encoded_matrix(h), flag=[list(r.coords[a]) for a in f],
                operator=r.encoded_matrix(t), target=r.encoded_matrix(wanted) if test == "matrix_target" else None,
                cartan=cartan, **result)
