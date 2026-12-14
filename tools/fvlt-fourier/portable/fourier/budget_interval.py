"""Bounded rational interval arithmetic for the scale-budget catalogue.

Transcendental endpoints use outward conversion to Decimal followed by one outward
ulp around the correctly rounded result. All returned endpoints are Fractions.
"""
from decimal import (Context, Decimal, DecimalException, ROUND_CEILING, ROUND_FLOOR,
                     ROUND_HALF_EVEN, Underflow)
from fractions import Fraction
from math import isqrt
import re


MAX_BITS = 2_000_000
MAX_SCIENTIFIC_EXPONENT = 250_000
MIN_PRECISION = 12
MAX_PRECISION = 120
MAX_NODES = 1024
MAX_DEPTH = 64
_INTEGER = r"[+-]?[0-9]{1,3613}"
_RATIO = re.compile(rf"({_INTEGER})/({_INTEGER})")
_DECIMAL = re.compile(r"[+-]?(?:[0-9]{1,3613}(?:\.[0-9]{0,3613})?|\.[0-9]{1,3613})(?:[eE]([+-]?[0-9]{1,6}))?")


class IntervalError(ValueError):
    """Base exception for public interval diagnostics."""


class IntervalInputError(IntervalError):
    """Malformed expression, endpoint, or unbound name."""


class IntervalLimitError(IntervalError):
    """An input, result, or computation exceeds a supported resource limit."""


class IntervalDomainError(IntervalError):
    """A function is undefined on the entire supplied interval."""


class IntervalIndeterminate(IntervalError):
    """A supplied interval crosses a singularity or domain boundary."""


def _bounded(x):
    if x.numerator.bit_length() > MAX_BITS or x.denominator.bit_length() > MAX_BITS:
        raise IntervalLimitError(f"Rational endpoint exceeds {MAX_BITS} bits")
    return x


def _scalar(raw):
    if type(raw) is int or isinstance(raw, Fraction):
        return _bounded(Fraction(raw))
    if not isinstance(raw, str):
        raise IntervalInputError("Use an integer or exact rational/decimal string as an endpoint")
    if len(raw) > 7230:
        raise IntervalLimitError("Endpoint text is too long")
    match = _RATIO.fullmatch(raw)
    if match:
        numerator, denominator = map(int, match.groups())
        if not denominator:
            raise IntervalInputError("A rational literal needs a nonzero denominator")
        return _bounded(Fraction(numerator, denominator))
    match = _DECIMAL.fullmatch(raw)
    if not match:
        raise IntervalInputError("Invalid rational or decimal literal")
    if match[1] is not None and abs(int(match[1])) > MAX_SCIENTIFIC_EXPONENT:
        raise IntervalLimitError(f"Scientific exponent magnitude exceeds {MAX_SCIENTIFIC_EXPONENT}")
    return _bounded(Fraction(Decimal(raw)))


def parse_interval(raw):
    if isinstance(raw, (tuple, list)):
        if len(raw) != 2:
            raise IntervalInputError("An interval requires two endpoints")
        lo, hi = map(_scalar, raw)
        if lo > hi:
            raise IntervalInputError("Interval endpoints are reversed")
        return lo, hi
    x = _scalar(raw)
    return x, x


def _mul(a, b):
    products = [x*y for x in a for y in b]
    return _bounded(min(products)), _bounded(max(products))


def _reciprocal(a):
    lo, hi = a
    if lo == hi == 0:
        raise IntervalDomainError("Division by zero")
    if lo <= 0 <= hi:
        raise IntervalIndeterminate("Divisor interval contains zero")
    return 1/hi, 1/lo


def _integer_power(x, n):
    if x in (0, 1, -1):
        if not x and n < 0:
            raise IntervalDomainError("Negative power of zero")
        if n == 0 or x == 1:
            return Fraction(1)
        return Fraction(0) if x == 0 else Fraction(-1 if n % 2 else 1)
    bits = max(x.numerator.bit_length(), x.denominator.bit_length()) - 1
    if bits*abs(n) >= MAX_BITS:
        raise IntervalLimitError(f"Exact power exceeds {MAX_BITS} bits")
    return _bounded(x**n)


def _pow_integer(a, n):
    lo, hi = a
    if n < 0:
        return _pow_integer(_reciprocal(a), -n)
    x, y = _integer_power(lo, n), _integer_power(hi, n)
    if n and not n % 2 and lo <= 0 <= hi:
        return Fraction(0), max(x, y)
    return min(x, y), max(x, y)


def _exact_root(x, k):
    """Integer kth root only if perfect. Newton iterates descend from above."""
    if x < 2 or k == 1:
        return x
    if k >= x.bit_length():
        return None
    if k == 2:
        r = isqrt(x)
    else:
        r = 1 << ((x.bit_length()+k-1)//k)
        while True:
            s = ((k-1)*r + x//(r**(k-1)))//k
            if s >= r:
                break
            r = s
    return r if r**k == x else None


def _trans_endpoint(op, x, lower, precision):
    if (op == "log" and x == 1) or (op == "exp" and x == 0):
        return Fraction(0 if op == "log" else 1)
    if op == "exp" and abs(x) > MAX_BITS:
        raise IntervalLimitError(f"exp argument exceeds the {MAX_BITS}-bit output budget")
    if op == "log" and abs(x-1) < Fraction(1, 10**precision):
        # (x-1)/x <= log(x) <= x-1, even for x just below 1. This
        # preserves its sign when decimal conversion would round x to 1.
        return (x-1)/x if lower else x-1
    if op == "sqrt":
        a, b = isqrt(x.numerator), isqrt(x.denominator)
        if a*a == x.numerator and b*b == x.denominator:
            return Fraction(a, b)
    # Decimal ln/exp are correctly rounded in round-half-even. The input
    # conversion has a directed error; these three functions are increasing.
    ctx = Context(prec=precision+6, rounding=ROUND_FLOOR if lower else ROUND_CEILING,
                  Emin=-310_000, Emax=310_000)
    ctx.traps[Underflow] = True
    try:
        z = ctx.divide(Decimal(x.numerator), Decimal(x.denominator))
        ctx.rounding = ROUND_HALF_EVEN
        if op == "log":
            if z == 1:
                return Fraction(0)
            z = ctx.ln(z)
        elif op == "exp":
            z = ctx.exp(z)
        else:
            z = ctx.sqrt(z)
        z = ctx.next_minus(z) if lower else ctx.next_plus(z)
        if not z.is_finite():
            raise IntervalLimitError(f"{op} exceeds the decimal exponent budget")
        return _bounded(Fraction(z))
    except DecimalException as exc:
        raise IntervalLimitError(f"{op} exceeds the decimal evaluation budget") from exc


def _trans(op, a, precision):
    lo, hi = a
    if op in ("log","sqrt"):
        if hi < 0 or (op == "log" and not hi):
            raise IntervalDomainError(f"{op} outside its real domain")
        if lo < 0 or (op == "log" and not lo):
            raise IntervalIndeterminate(f"{op} interval crosses its domain boundary")
    return _trans_endpoint(op, lo, True, precision), _trans_endpoint(op, hi, False, precision)


def _pow_corner(x, y, precision):
    if y.denominator == 1:
        z = _integer_power(x, y.numerator)
        return z, z
    rn = _exact_root(x.numerator, y.denominator)
    rd = _exact_root(x.denominator, y.denominator)
    if rn is not None and rd is not None:
        z = _integer_power(Fraction(rn,rd), y.numerator)
        return z, z
    z = _mul(_trans("log",(x,x),precision), (y,y))
    return _trans("exp",z,precision)


def _power(a, b, precision):
    if b[0] == b[1] and b[0].denominator == 1:
        return _pow_integer(a, b[0].numerator)
    if a[1] < 0:
        if b[0] != b[1] and -(-b[0]//1) <= b[1]:
            raise IntervalIndeterminate("Nonpositive base with varying exponents")
        raise IntervalDomainError("General real power requires a nonnegative base")
    if a[0] < 0 or (a[0] == 0 and b[0] <= 0):
        if a[1] == 0 and b[1] < 0:
            raise IntervalDomainError("Nonpositive base outside real-power domain")
        raise IntervalIndeterminate("Real-power interval crosses its domain boundary")
    # On positive bases y*log(x) takes its extrema at the four corners.
    corners = [_pow_corner(x,y,precision) for x in set(a) for y in set(b)]
    return min(x[0] for x in corners), max(x[1] for x in corners)


def evaluate(expr, env, precision=40):
    """Evaluate a prefix tree in an environment of closed exact intervals."""
    if type(precision) is not int or not MIN_PRECISION <= precision <= MAX_PRECISION:
        raise IntervalLimitError(f"precision must be {MIN_PRECISION} through {MAX_PRECISION}")
    count = 0

    def visit(tree, depth):
        nonlocal count
        count += 1
        if count > MAX_NODES or depth > MAX_DEPTH:
            raise IntervalLimitError("Expression exceeds the size or depth budget")
        if type(tree) is str and tree in env:
            return parse_interval(env[tree])
        if not isinstance(tree, (tuple,list)):
            if isinstance(tree,str) and tree.isidentifier():
                raise IntervalInputError(f"Unbound parameter {tree}")
            return parse_interval(tree)
        if not tree or not isinstance(tree[0],str):
            raise IntervalInputError("Expected a prefix operator expression")
        op = tree[0]
        arity = len(tree)-1
        if op in ("add","mul","min","max"):
            if not 2 <= arity <= MAX_NODES:
                raise IntervalInputError(f"{op} needs at least two operands within the expression budget")
        elif op in ("sub","div","pow"):
            if arity != 2:
                raise IntervalInputError(f"{op} needs two operands")
        elif op in ("abs","sqrt","log","exp","floor"):
            if arity != 1:
                raise IntervalInputError(f"{op} needs one operand")
        else:
            raise IntervalInputError(f"Unknown interval operator {op}")
        args = [visit(child,depth+1) for child in tree[1:]]
        lo, hi = a = args[0]
        if op == "add":
            for x,y in args[1:]:
                lo, hi = _bounded(lo+x), _bounded(hi+y)
            return lo, hi
        if op == "sub":
            x,y = args[1]
            return _bounded(lo-y), _bounded(hi-x)
        if op == "mul":
            for b in args[1:]:
                a = _mul(a,b)
            return a
        if op == "div":
            return _mul(a,_reciprocal(args[1]))
        if op == "pow":
            return _power(a,args[1],precision)
        if op == "abs":
            return (Fraction(0) if lo <= 0 <= hi else min(abs(lo),abs(hi)), max(abs(lo),abs(hi)))
        if op == "floor":
            return Fraction(lo//1), Fraction(hi//1)
        if op in ("min","max"):
            combine = min if op == "min" else max
            return combine(z[0] for z in args), combine(z[1] for z in args)
        return _trans(op,a,precision)

    return visit(expr,0)
