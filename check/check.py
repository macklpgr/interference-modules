"""Exact finite certificates for the three-user example. Python 3.9+, no packages.

The entropy inequalities and the general theorems require the proofs in the
paper. The second check verifies only the linear combination of the bounds.
"""
from fractions import Fraction as F


def require(condition):
    if not condition:
        raise ArithmeticError("certificate failed")


def rank(rows):
    """Row elimination over Q."""
    a = [list(map(F, row)) for row in rows]
    r = 0
    for j in range(len(a[0])):
        p = next((i for i in range(r, len(a)) if a[i][j]), None)
        if p is None:
            continue
        a[r], a[p] = a[p], a[r]
        pivot = a[r][j]
        for i in range(r + 1, len(a)):
            scale = a[i][j] / pivot
            a[i] = [x - scale*y for x, y in zip(a[i], a[r])]
        r += 1
    return r


# Every vector coordinate is a pair in the basis (1, sqrt(2)).
zero, one, root = (0, 0), (1, 0), (0, 1)
basis = [(one, zero), (zero, one)]


def apply_J(x):
    return (x[1], zero)


def apply_D1(x):
    (a, b), y = x
    return ((2*b, a), y)


def trapped_dimension(k):
    # Project (a(J)+D1 b(J))v onto coordinate 2 for a basis of ker J^k.
    # Equate both rational coefficients separately for each v.
    rows = []
    for v in basis:
        powers = [v]
        for _ in range(k):
            powers.append(apply_J(powers[-1]))
        if powers[-1] != (zero, zero):
            continue
        columns = powers[:-1] + [apply_D1(u) for u in powers[:-1]]
        rows.extend(zip(*(u[1] for u in columns)))
    return 2*k - rank(rows)


def module_check():
    # On e1 all three direct maps give sqrt(2)e1. A nonzero rational
    # constant pair cannot give zero there in the rank-one idempotent test.
    require(apply_D1(basis[0]) == (root, zero) and rank([one, root]) == 2)
    dims = [trapped_dimension(k) for k in (1, 2)]
    require(dims == [2, 3])
    # For c >= 0 and c1+2c2=1 this is a lower bound on the left side.
    lower = min(F(d, k) for k, d in enumerate(dims, 1))
    require(lower == F(3, 2) and lower > 1)
    print(f"Module dimensions {dims}. Required dimension >= {lower}, available 1.")


# Linear forms are vectors in the following order, with constant term last.
names = "s1 s2 s3 u v w t h1 h2 h3 ac b a c bc ab diff one".split()


class Form(tuple):
    def __add__(self, other):
        return Form(a+x for a, x in zip(self, other))

    def __rmul__(self, scale):
        return Form(scale*x for x in self)

    def __sub__(self, other):
        return self + (-1)*other


def entropy_check():
    # ac denotes H(a+c), b denotes H(b). All entropies are normalized.
    s1, s2, s3, u, v, w, t, h1, h2, h3, ac, b, a, c, bc, ab, diff, unit = (
        Form(int(i == j) for j in range(len(names))) for i in range(len(names))
    )
    # Every term is a nonnegative slack: right side minus left side.
    first = v + (u-h3) + (w-h1) - ac - b
    second = ac + u - h3 - t
    third = b + (u-h2) + (v-h3) - t
    row1 = unit + t - s1 - u
    combined = first + second + third + 2*row1
    require(combined == 3*u + 2*v + w - h1 - h2 - 3*h3 - 2*(s1+u-unit))
    r1, r2, r3 = 2*unit-s1-u, 2*unit-s2-v, 2*unit-s3-w
    slack = combined + r1 + 2*r2 + r3 + (h1-s1) + (h2-s2) + 3*(h3-s3)
    require(slack == 10*unit - 4*s1 - 3*s2 - 4*s3)
    gain_a = a+v-h1+u-h3-t
    gain_c = c+u+v-2*h3-t
    gain_ab = ab+u-h2-t
    alt = (u+v+w-h2-h3-bc-a) + (bc+v-h3-t) + gain_a + 2*row1
    alt += 3*r2+r3+(h1-s1)+(h2-s2)+3*(h3-s3)
    require(alt == 10*unit-3*s1-4*s2-4*s3)
    tao = 3*diff-ab-a-b
    last = 3*(u+v+w-h1-h2-diff-c)+tao+gain_a+third+gain_ab+3*gain_c
    last += 6*row1+3*r1+8*r2+3*r3+4*(h1-s1)+5*(h2-s2)+8*(h3-s3)
    require(last == 34*unit-13*s1-13*s2-11*s3)
    require(2*slack + 2*alt + last == 74*unit - 27*(s1+s2+s3))
    print("Slack identities verified. Sum bound 74/27.")


if __name__ == "__main__":
    module_check()
    entropy_check()
