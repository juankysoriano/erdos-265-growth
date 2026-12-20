"""Exact finite checks for the bilinear-window theorem.

Only the Python standard library is needed. Elimination uses integer rows
and rational-rank-preserving operations. Root comparisons use integer
polynomial reduction and outward rational bounds. These examples do not
prove the dimension-free statement.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache, reduce
from itertools import product
from math import gcd


# Coefficients in ascending order, with brackets for the chosen root.
RATIOS = {
    "6/5": ((-6, 5), Q(6, 5), Q(6, 5)),
    "3/2": ((-3, 2), Q(3, 2), Q(3, 2)),
    "phi": ((-1, -1, 1), Q(161803398874, 10**11), Q(161803398875, 10**11)),
    "33/20": ((-33, 20), Q(33, 20), Q(33, 20)),
    "lambda": ((-1, 0, -3, 2), Q(16776506988, 10**10), Q(16776506989, 10**10)),
    "17/10": ((-17, 10), Q(17, 10), Q(17, 10)),
}


def evaluate(polynomial, value):
    return sum(c * value**i for i, c in enumerate(polynomial))


def sign_at(coeffs, name):
    poly, low, high = RATIOS[name]
    c = list(coeffs)
    # Multiply by a positive integer instead of dividing by the lead.
    while len(c) >= len(poly):
        a = c[-1]
        if a:
            c = [z * poly[-1] for z in c]
            for i, b in enumerate(poly):
                c[len(c)-len(poly)+i] -= a*b
        assert c.pop() == 0
    if not any(c):
        return 0
    lo = sum(a * (low if a > 0 else high)**i for i, a in enumerate(c))
    hi = sum(a * (high if a > 0 else low)**i for i, a in enumerate(c))
    assert lo > 0 or hi < 0, (c, lo, hi)
    return 1 if lo > 0 else -1


def expected(name, d):
    # Return coefficients of the predicted extremal weight and dimension.
    if d < 2 or name in ("6/5", "3/2", "phi"):
        return [1, 1], 1 + int(d >= 2 and name == "phi")
    w = [-1, -1, 2]
    if name == "17/10":
        for _ in range(d-2):
            w = [-2] + w
    return w, (d-1 if name == "lambda" else 1)


def add(*polys):
    result = defaultdict(int)
    for poly in polys:
        for a,b in poly.items():
            result[a] += b
    return {a:b for a,b in result.items() if b}


def mul(d, *polys):
    result = {(0,)*d:1}
    for poly in polys:
        out = defaultdict(int)
        for a,b in result.items():
            for e,f in poly.items():
                out[tuple(i+j for i,j in zip(a,e))] += b*f
        result = {a:b for a,b in out.items() if b}
    return result


def cleared(d):
    # Expand D times each of 1, r, s, rs in 1, r_d, s_d-r_d, K_d.
    a = [{tuple(int(i==j) for j in range(d)):1} for i in range(d)]
    b = [add(u,{(0,)*d:-1}) for u in a]

    def data(lst):
        return mul(d,*lst), add(*(mul(d,*lst[:i],*lst[i+1:]) for i in range(d)))

    p,e = data(a)
    q,f = data(b)
    D = mul(d,p,q)
    R = mul(d,e,q)
    S = mul(d,p,f)
    return [[D, {}, {}, {}],
            [R, D, {}, {}],
            [S, D, D, {}],
            [mul(d,e,f), add(R,S), add(R,D), D]]


def insert(row, pivots):
    while row:
        pivot = max(row)
        if pivot not in pivots:
            pivots[pivot] = row
            return
        prev = pivots[pivot]
        a, b = prev[pivot], row[pivot]
        g = gcd(a,b)
        a, b = a//g, b//g
        if a != 1:
            row = {k:v*a for k,v in row.items()}
        for k,v in prev.items():
            w = row.get(k,0) - b*v
            if w:
                row[k] = w
            else:
                row.pop(k,None)
        if row and (g := reduce(gcd, row.values())) > 1:
            row = {k:v//g for k,v in row.items()}


def check(d, degree, name):
    w, target = expected(name, d)

    @lru_cache(maxsize=None)
    def compare(basis, powers):
        # Weight after dividing by D, minus the proposed threshold.
        c = [2-e for e in powers] + [[0,1,2,1][basis], int(basis==3), 0]
        for j, r in enumerate(w):
            c[j] -= r
        return sign_at(c, name)

    weak, strict = {}, {}
    count = 0
    for coefficients in cleared(d):
        for ex in product(range(degree+1), repeat=d):
            count += 1
            r = {}
            boundary = {}
            for basis, terms in enumerate(coefficients):
                for e,c in terms.items():
                    a = tuple(x+y for x,y in zip(ex,e))
                    sign = compare(basis,a)
                    if sign < 0:
                        r[(basis,a)] = c
                    elif sign == 0:
                        boundary[(basis,a)] = c
            insert({**r, **boundary}, strict)
            insert(r, weak)
    null, higher = count-len(weak), count-len(strict)
    print(f"{name:>6} d={d} degree≤{degree} columns={count:>4} nullities={null},{higher}", flush=True)
    assert (null, higher) == (target, 0)
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    for name, (poly, lo, hi) in RATIOS.items():
        assert evaluate(poly, lo) <= 0 <= evaluate(poly, hi)
        assert 1 < lo <= hi and hi**2 < 3
        for d, degree in ((0,2), (1,8), (2,6), (3,4), (4,3), (5,2)):
            check(d, degree, name)
    print("PASS  36 exact rational rank checks at six ratios")
