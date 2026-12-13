"""Rational certificates for the analytic bounds in ScaleneValue.md. Python 3.10+."""
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache


def check(condition):
    if not condition:
        raise ArithmeticError("certificate check failed")


@dataclass(frozen=True)
class Bounds:
    lo: Q
    hi: Q

    def __post_init__(self):
        check(self.lo <= self.hi)

    def __add__(self, other):
        if not isinstance(other, Bounds):
            other = Bounds(other, other)
        return Bounds(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Bounds(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, scalar):
        a, b = self.lo * scalar, self.hi * scalar
        return Bounds(min(a, b), max(a, b))

    __rmul__ = __mul__

    def magnitude(self):
        return max(abs(self.lo), abs(self.hi))


def ln_unit(x):
    """ln(x) for 1 <= x <= 2 via atanh, with a geometric tail."""
    check(1 <= x <= 2)
    z = (x - 1) / (x + 1)
    n = 36
    partial = sum(2 * z ** (2*j+1) / (2*j+1) for j in range(n))
    tail = 2 * z ** (2*n+1) / ((2*n+1) * (1 - z*z))
    return Bounds(partial, partial + tail)


LN2 = ln_unit(Q(2))


@lru_cache(None)
def log2(x):
    x = Q(x)
    check(x > 0)
    k = 0
    while x < 1:
        x *= 2
        k -= 1
    while x >= 2:
        x /= 2
        k += 1
    raw = ln_unit(x)
    scale = 10**32
    a = (raw.lo * scale) // LN2.hi
    b = -((-raw.hi * scale) // LN2.lo)
    return k + Bounds(Q(a, scale), Q(b, scale))


def g(x, y=Q(1)):
    return x * log2((x+y)/x) + y * log2((x+y)/y)


def nested_price():
    a, b = Q(1, 2), Q(1)
    def poly(x):
        return 2*x**3 + 5*x*x + 3*x - 4
    for _ in range(92):
        mid = (a+b)/2
        if poly(mid) < 0:
            a = mid
        else:
            b = mid
    check(poly(a) <= 0 <= poly(b))
    c, d = 2-1/a, 2-1/b
    # g is increasing separately in each argument.
    low = 3*g(a) + g(c) + 3*g(1-b, 1-d)
    high = 3*g(b) + g(d) + 3*g(1-a, 1-c)
    return 8 - Q(1, 4)*Bounds(low.lo, high.hi)


def visible_price():
    D, p, q, r = Q(19, 4), Q(11, 4), Q(7, 4), Q(1, 4)
    u, v = Q("0.82315353304158"), Q("0.76797021794176")
    check(0 < u < 1 and 0 < v < 1)
    z, x, y = 1-u*v, 1-u, 1-v
    f = z+x+y
    success = p*(1+v)*g(u) + q*(1+u)*g(v)
    failure = D*g(z, x+y) + r*g(x, y)
    primal = Q(23, 2) - Q(1, 4)*(success+failure)
    t00 = D*log2(f/z)
    t01 = D*log2(f/(x+y)) + r*log2((x+y)/x)
    t10 = D*log2(f/(x+y)) + r*log2((x+y)/y)
    t11 = success - u*v*t00 - u*t01 - v*t10
    cross = t00+t11-t01-t10
    check(cross.magnitude() < 1)
    grad_b = p*log2(u) - (t10-t00 + cross*(1/(1+v)))
    grad_c = q*log2(v) - (t01-t00 + cross*(1/(1+u)))
    error = (grad_b.magnitude()**2 + grad_c.magnitude()**2)/2
    check(error < Q(1, 10**24))
    dual = Q(23, 2) - Q(1, 4)*(t00+t01+t10+t11) - error
    return Bounds(dual.lo, primal.hi)


def display(name, val, digits=12):
    unit = 10**digits
    low, high = int(val.lo * unit), int(val.hi * unit)+1
    check(0 < Q(low, unit) <= val.lo <= val.hi <= Q(high, unit))
    check(high-low == 1)
    def fmt(n):
        return f"{n//unit}.{n%unit:0{digits}d}"
    print(f"{name} in [{fmt(low)}, {fmt(high)}]")


if __name__ == "__main__":
    nested = nested_price()
    actual = visible_price()
    display("E_nest", nested)
    display("K_tv", actual)
    display("gap", actual-nested)
