"""Exact certificates for the S3-invariant section and the radial Gram interpolation.

Run with Python 3 and SymPy. The grid uses exact rational arithmetic.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations

import sympy as sp


def table(b, d):
    a, c = 1 - 3*b, 1 - b - 2*d
    return sp.Matrix([[a, b, b, b], [b, c, d, d],
                      [b, d, c, d], [b, d, d, c]])


def triangle(x, p, q):
    """Sixteen times the squared area for sides sqrt(x), sqrt(p), sqrt(q)."""
    return 4*x*p - (x+p-q)**2


def section_conditions(b, d):
    return (b+3*d)**2 <= 4*d, d >= b and 3*(b+3*d) <= 4


def check_factorization():
    b, d, x = sp.symbols("b d X", real=True)
    a, c = 1-3*b, 1-b-2*d
    left = [a*b, b*c, b*d]
    right = [b*b, d*d, c*d]
    e, u = d-b, 1-2*b-2*d
    y = x+e**2
    margin = 4*d-(b+3*d)**2
    line = 4-3*(b+3*d)

    # The two intervals of possible 13 dot products have the same center.
    shift13 = (a*b+b*d-b*c-b*d)/2
    assert sp.expand(-(x+left[0]-left[1])/4 + shift13
                     + (y+right[0]-right[1])/4) == 0
    residual = ((4*left[2]-x)*triangle(x, *left[:2])*y
                - (4*right[2]-y)*triangle(y, *right[:2])*x)
    expected = 4*(4*b*d-x)*e*(x-b*e)*(b*e**2-u*x)
    assert sp.expand(residual-expected) == 0

    def conditions_at(value):
        other = value+e**2
        return (triangle(value, *left[:2]), 4*left[2]-value,
                triangle(other, *right[:2]), 4*right[2]-other)

    cases = [
        (4*b*d, (4*b**2*margin, 0, 0, margin)),
        (b*e, (b**2*e*line, b*(b+3*d), b**2*e*(b+3*d), d*line)),
        (b*e**2/u, (b**2*e**2*margin/u**2, b*margin/u,
                     b**2*e**2*margin/u**2, c*margin/u)),
    ]
    for value, expected_signs in cases:
        for actual, expected_sign in zip(conditions_at(value), expected_signs):
            assert sp.cancel(actual-expected_sign) == 0
    print("Symbolic elimination: the cubic factorization and all 12 inequalities agree.")


def gram_membership(b, d):
    """Test the unsimplified triangle bounds at all candidate diagonals."""
    a, c = 1-3*b, 1-b-2*d
    if b == 0:
        return d*d <= 4*c*d
    if d == 0:
        return False
    if b == d:
        # The real quaternion multiplication matrix with coefficients
        # (sqrt(a),sqrt(b),sqrt(b),sqrt(b)) realizes every table on this line.
        return True
    e, u = d-b, 1-2*b-2*d
    candidates = [4*b*d, b*e]
    if u:
        candidates.append(b*e**2/u)
    for x in candidates:
        y = x+e**2
        if (x > 0 and y > 0 and triangle(x, a*b, b*c) >= 0
                and triangle(y, b*b, d*d) >= 0 and x <= 4*b*d and y <= 4*c*d):
            return True
    return False


def check_grid(denominator=120):
    counts = Counter()
    for i in range(denominator//3+1):
        for j in range((denominator-i)//2+1):
            b, d = Fraction(i, denominator), Fraction(j, denominator)
            first, second = section_conditions(b, d)
            assert gram_membership(b, d) == (first or second)
            counts[first, second] += 1
    print("Rational grid:", sum(counts.values()), "tables;",
          "first only", counts[True, False], "second only", counts[False, True],
          "both", counts[True, True], "neither", counts[False, False])


def check_exact_unitary():
    b, d = sp.Rational(1, 5), sp.Rational(1, 3)
    g, mixing = sp.sqrt(10)/5, sp.sqrt(3*b)
    phase = (1+sp.I*sp.sqrt(3))/2
    beta = (1+3*sp.I)/sp.sqrt(10)
    omega = (-1+sp.I*sp.sqrt(3))/2
    fourier = sp.Matrix([[1, 1, 1], [1, omega, omega.conjugate()],
                         [1, omega.conjugate(), omega]])/sp.sqrt(3)
    basis = sp.diag(1, fourier)
    diagonal_blocks = sp.diag(sp.Matrix([[-g, mixing], [mixing, g]]),
                              phase*beta, phase*beta.conjugate())
    unitary = basis*diagonal_blocks*basis.H

    def zero(matrix):
        return all(sp.simplify(sp.expand_complex(entry)) == 0 for entry in matrix)

    assert zero(unitary.H*unitary-sp.eye(4))
    assert zero(unitary.multiply_elementwise(unitary.conjugate())-table(b, d))
    assert section_conditions(b, d) == (False, True)
    assert not gram_membership(Fraction(3, 10), Fraction(7, 30))
    print("Exact algebraic lift: all entries of U* U - I and |U|^2 - B vanish.")


def check_interpolation():
    # An exactly unitary, complex rational endpoint with no pairing imposed.
    v = sp.Matrix([1, 2, 3, 5])
    w = sp.Matrix([2, -1, 3, 1])
    left = sp.eye(4)-2*v*v.T/v.dot(v)
    right = sp.eye(4)-2*w*w.T/w.dot(w)
    unitary = left*sp.diag(1, sp.I, (3+4*sp.I)/5, -1)*right
    endpoint = unitary.multiply_elementwise(unitary.conjugate()).applyfunc(sp.simplify)
    pairs = list(combinations(range(4), 2))
    masses = {}
    for i, j in pairs:
        minor = unitary[i, 0]*unitary[j, 1]-unitary[j, 0]*unitary[i, 1]
        masses[i, j] = sp.simplify(minor*minor.conjugate())
    assert sum(masses.values()) == 1 and all(x >= 0 for x in masses.values())
    complements = {pair: tuple(i for i in range(4) if i not in pair) for pair in pairs}

    def laplacian(reverse):
        result = sp.zeros(4)
        for i, j in pairs:
            key = complements[i, j] if reverse else (i, j)
            weight = masses[key]/4
            result[i, i] += weight
            result[j, j] += weight
            result[i, j] = result[j, i] = -weight
        return result

    def endpoint_gram(col):
        z = unitary[:, col].conjugate().multiply_elementwise(unitary[:, col+1])
        return (z*z.H).applyfunc(lambda x: sp.simplify(sp.re(x)))

    t = sp.symbols("t", real=True)
    flat = sp.ones(4)/4
    base = (sp.eye(4)-flat)/12
    mixed = (1-t)*flat + t*endpoint
    grams = [(1-t)**2*base + t*(1-t)*laplacian(col == 2) + t**2*endpoint_gram(col)
             for col in (0, 2)]
    for col, gram in zip((0, 2), grams):
        assert (gram*sp.ones(4, 1)).applyfunc(sp.expand) == sp.zeros(4, 1)
        for i in range(4):
            assert sp.expand(gram[i, i]-mixed[i, col]*mixed[i, col+1]) == 0
    for i, j in pairs:
        shift = sum(sign*mixed[i, col]*mixed[j, col]
                    for col, sign in enumerate((1, 1, -1, -1)))/2
        assert sp.expand(grams[1][i, j]-grams[0][i, j]-shift) == 0
    print("Radial interpolation: all Gram constraints hold identically in t on a complex endpoint.")


if __name__ == "__main__":
    check_factorization()
    check_grid()
    check_exact_unitary()
    check_interpolation()
