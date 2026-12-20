"""Independent exact checks for the two theorems in growth.pdf.

Only integer and rational operations are used. The identities are verified
coefficient by coefficient, with S=a+b and B=ab treated as indeterminates.
This script checks algebra and constants. It is not a formal proof.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, isqrt, prod

if not __debug__:
    raise SystemExit("Run without -O. These checks require assertions.")


class Poly(dict):
    """Polynomial in S,B with integer coefficients."""
    def __init__(self, value=0):
        if isinstance(value, int):
            value = {(0, 0): value}
        super().__init__((k, v) for k, v in value.items() if v)

    def __add__(self, other):
        other = Poly(other)
        return Poly({k: self.get(k, 0) + other.get(k, 0)
                     for k in set(self) | set(other)})

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.items()})

    def __sub__(self, other):
        return self + (-Poly(other))

    def __rsub__(self, other):
        return Poly(other) + (-self)

    def __mul__(self, other):
        out = {}
        for (i, j), c in self.items():
            for (p, q), d in Poly(other).items():
                key = i + p, j + q
                out[key] = out.get(key, 0) + c*d
        return Poly(out)

    __rmul__ = __mul__


def algebra():
    S = Poly({(1, 0): 1})
    B = Poly({(0, 1): 1})
    C = B-S+1
    m, n, t = -(2*B+S-2), 2*B-3*S+2, B+C
    # r=S/B+u, s=(S-2)/C+v. Clear BC from each coefficient.
    c0 = 4*B*C+m*S*C+n*(S-2)*B+t*S*(S-2)
    cu = m*B*C+t*B*(S-2)
    cv = n*B*C+t*S*C
    assert not c0
    assert cu+cv == (S-1)*(S*S-S-2*B)
    assert cv == (2*B+S)*C*C
    assert t == 2*B-S+1
    print("PASS  polynomial coefficients (constant, u, v-u, uv)")


def rational_tests():
    checked = 0
    for terms in combinations(range(2, 20), 5):
        tot, shift = (sum(Q(1, a-j) for a in terms) for j in (0, 1))
        for i in range(3):
            X = tot.denominator * prod(terms[:i])
            Y = shift.denominator * prod(a-1 for a in terms[:i])
            r, s = (sum(Q(1, a-j) for a in terms[i:]) for j in (0, 1))
            a, b = terms[i:i+2]
            u, v = (sum(Q(1, a-j) for a in terms[i+2:]) for j in (0, 1))
            f = 4-(2*a*b+a+b-2)*r+(2*a*b-3*a-3*b+2)*s+(2*a*b-a-b+1)*r*s
            k = r-s+r*s
            assert X*r == int(X*r) and Y*s == int(Y*s)
            assert X*Y*k == int(X*Y*k) >= 1
            assert X*Y*f == int(X*Y*f) >= 1
            assert 0 < v-u <= 2*u*u
            assert f <= 8*Q(b, a*a)*u+12*a*b*u*u
            assert int(X*Y*(s-r)) == X*Y*(s-r) >= 1
            assert s-r <= Q(1, a-1)
            checked += 1
    print("PASS ", checked, "finite rational tail tests")


def propagation():
    # The coordinates in Section 3 are (w,x,y,z,h).
    def add(a, b):
        return tuple(x+y for x, y in zip(a, b))

    def scale(s, v):
        return tuple(s*x for x in v)

    f = (0, 4, -3, 2, -1)         # 4x - 3y + 2z - h
    g = (1, 0, 3, -2, 0)          # w + 3y - 2z
    h = (4, -3, 2, -1, 0)         # 4v0 - 3x + 2y - z
    j = (0, 0, 3, 0, -1)          # 3y - h
    assert add(f, g) == (1, 4, 0, 0, -1)
    alt = add(f, scale(2, h))
    assert alt == (8, -2, 1, 0, -1)
    combined = add(f, scale(2, alt))
    assert combined == (16, 0, -1, 2, -3)
    assert add(scale(3, combined), j) == (48, 0, 0, 6, -10)
    cubic = lambda x: 2*x**3-3*x**2-1
    lo, hi = Q(16776506988, 10**10), Q(16776506989, 10**10)
    assert cubic(lo) < 0 < cubic(hi)
    assert 4*hi+1 < lo**4 and 24+3*hi**3 < 5*lo**4
    lo, hi = Q(1677, 1000), Q(1678, 1000)
    assert 4*hi+1 < lo**4 and 24+3*hi**3 < 5*lo**4
    print("PASS  propagation certificates and strict cubic comparisons")


def ceil(q):
    return -(-q.numerator // q.denominator)


def g(k):
    return Q(1, k*(k-1))


def harmonic_interval(L, B, precision):
    """Enclose sum(1/j, L <= j <= B) by alternating geometric expansion."""
    d = B-L+1
    assert 0 < d < L and precision % 2 == 0
    sums = []
    numer = 0
    power = 1
    for degree in range(precision+1):
        power *= d
        num = power - sum(comb(degree+1, j)*v for j, v in enumerate(sums))
        s, r = divmod(num, degree+1)
        assert r == 0
        sums.append(s)
        numer *= L
        numer += (-1)**degree*s
    den = L**(precision+1)
    return Q(numer-sums[-1], den), Q(numer, den)


def fast(xlo, xhi, y, last):
    # The least integer a such that a*(a-1) > 1/y.
    a = (isqrt(1+4*(y.denominator//y.numerator))+1)//2+1
    assert a > last and g(a) < y <= g(a-1)
    z = y-g(a)
    assert 0 < z <= y/4 and z**2 <= 4*y**3
    assert 1 < y*a**2 and a**2*z < 1
    lo = xlo-Q(1,a)
    assert 10000*z <= lo**2 and lo >= xlo/2
    return lo, xhi-Q(1,a), z, a


def dense(xlo, xhi, y, last):
    k = ceil(xlo/(4*y))
    assert k == ceil(xhi/(4*y)), "increase previous harmonic precision"
    assert k > last and xhi/4 <= k*y <= xlo/3
    B = ceil(1/(Q(1,k)-y))-1
    assert k+1 <= B < 2*k
    z = y-Q(1,k)+Q(1,B)
    assert 0 < z <= g(B+1) and 2*z <= y
    dlo, dhi = harmonic_interval(k+1, B, precision=128)
    assert k*(y-z) <= dlo <= dhi <= B*(y-z)
    lo, hi = xlo-dhi, xhi-dlo
    assert xhi/3 <= lo <= hi <= 7*xlo/8
    assert 10000*z <= lo**2 and B*B*z < 1
    return (lo, hi, z, B), B-k


def operations():
    # The schedule is not needed to test the operations. The later fast
    # runs in this test are deliberately short to keep the arithmetic small.
    state = Q(1,100), Q(1,100), Q(1,10**12), 1
    first = fast(*state)
    assert first[3] == 1000001 and first[2] == Q(1,1000001*10**12)
    print("PASS  first fast step", first[3], "difference left", first[2])
    for m in (1, 2, 1):
        for _ in range(m):
            state = fast(*state)
        state, length = dense(*state)
        print("PASS  fast terms", m, "dense length",
              length if length < 10**20 else str(len(str(length)))+" digits")
    assert fast(*state)[3] > state[3]
    for j in range(1, 257):
        x, y = Q(1,100), Q(1,10**12+7919*j*j)
        state, _ = dense(x, x, y, 1)
        assert fast(*state)[3] > state[3]
    # The upper endpoint must use a strict inequality even when the
    # unrounded value is integral. Taking B+1 would leave a zero residual.
    k = 10**10
    count = k//400
    y = Q(1,k) - Q(1,k+count)
    x = 4*k*y
    assert x <= Q(1,100) and 10000*y <= x*x
    state, n = dense(x, x, y, 1)
    assert n == count-1 and state[2] == g(k+count)
    assert fast(*state)[3] == k+count+1
    print("PASS  256 additional dense blocks and the exact-integer endpoint")


if __name__ == "__main__":
    algebra()
    rational_tests()
    propagation()
    operations()
