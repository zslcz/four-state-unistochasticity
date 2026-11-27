"""Recover the two reduced Laplacians at the documented ordinary fold from B."""
from itertools import combinations
from pathlib import Path
import sys

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))
from verify_radial_sections import FOLD_U, gram_determinant


def coefficients(lengths, pair, shift):
    """Coefficients of det Gram, with the second off-diagonal equal to y+shift."""
    first, second, third, fourth = lengths
    diagonal = first + second + 2 * pair
    remaining = (fourth - first - second - third) / 2 - pair
    linear = 2 * (pair + first) * remaining
    constant = first * second * third - first * remaining**2 - third * pair**2
    return linear - 2 * diagonal * shift, constant + linear * shift - diagonal * shift**2


def verify():
    unitary = FOLD_U[:, [0, 2, 1, 3]]
    table = unitary.multiply_elementwise(unitary.conjugate()).applyfunc(sp.expand)
    a, b, c, d = (table.col(j) for j in range(4))
    left, right = a.multiply_elementwise(b), c.multiply_elementwise(d)
    delta = (a * a.T + b * b.T - c * c.T - d * d.T) / 2
    x, y = sp.symbols("x y")
    pair = (x - left[0] - left[1]) / 2
    first = gram_determinant(left, pair, y)
    second = gram_determinant(right, pair + delta[0, 1], y + delta[0, 2])
    sextic = sp.Poly(sp.resultant(first, second, y), x)
    common = sextic.gcd(sextic.diff())
    assert sextic.degree() == 6 and common.degree() == 1
    xi = -common.nth(0) / common.nth(1)
    assert xi == sp.Rational(903268, 13286025)

    z = pair.subs(x, xi)
    other_pair = z + delta[0, 1]
    u = right[0] + right[1] + 2 * other_pair
    b_g, c_g = coefficients(left, z, 0)
    b_k, c_k = coefficients(right, other_pair, delta[0, 2])
    assert sp.expand(first.subs(x, xi) - (-xi * y**2 + b_g * y + c_g)) == 0
    assert sp.expand(second.subs(x, xi) - (-u * y**2 + b_k * y + c_k)) == 0
    slope = xi * b_k - u * b_g
    assert slope != 0
    eta = (u * c_g - xi * c_k) / slope
    g, k = b_g - 2 * xi * eta, b_k - 2 * u * eta
    assert eta == -sp.Rational(43064, 13286025)
    assert k / g == sp.Rational(16, 7) and u / xi == sp.Rational(418212, 225817)
    def triangle(diagonal, first_length, second_length):
        return 4 * diagonal * first_length - (diagonal + first_length - second_length)**2

    S = triangle(xi, *left[:2]) * triangle(xi, *left[2:])
    R = triangle(u, *right[:2]) * triangle(u, *right[2:])
    p_left = (xi + left[0] - left[1]) * (xi + left[2] - left[3])
    p_right = (u + right[0] - right[1]) * (u + right[2] - right[3])
    E = -u * p_left + xi * p_right + 4 * xi * u * delta[0, 2]
    assert E == -2 * slope
    assert (S, R) == (4 * g**2, 4 * k**2)
    assert (xi**2 * R + u**2 * S - 4 * slope**2) / (2 * xi * u * S) == k / g

    w = (left[3] - sum(left[:3])) / 2 - z - eta
    gram = sp.Matrix([[left[0], z, eta], [z, left[1], w], [eta, w, left[2]]])
    extend = sp.eye(3).col_join(-sp.ones(1, 3))
    full_gram = extend * gram * extend.T
    weights = a * b.T + b * a.T - 2 * full_gram
    s = a + b
    lap = (sp.diag(*s[:3]) - weights[:3, :3]) / 4
    complement = sp.zeros(3)
    for i, j in combinations(range(3), 2):
        r, t = sorted(set(range(4)) - {i, j})
        complement[i, j] = complement[j, i] = -weights[r, t] / 4
    for i in range(3):
        complement[i, i] = (1 - s[i]) / 4
    for columns, recovered in (([0, 1], lap), ([2, 3], complement)):
        actual = sp.zeros(4)
        for i, j in combinations(range(4), 2):
            minor = unitary.extract([i, j], columns).det()
            weight = sp.expand(minor * sp.conjugate(minor)) / 4
            actual[i, i] += weight
            actual[j, j] += weight
            actual[i, j] = actual[j, i] = -weight
        assert recovered == actual[:3, :3]
    other_gram = gram + delta[:3, :3]
    # The coupling formula delta is for distinct rows. The diagonal is h directly.
    for i in range(3):
        other_gram[i, i] = right[i]
    A, C = (gram.adjugate() * lap).trace(), (other_gram.adjugate() * complement).trace()
    assert C / A == sp.Rational(976388, 572133)
    for block, laplacian in ((gram, lap), (other_gram, complement)):
        adj = block.adjugate()
        normal = adj.col(2)
        assert adj[2, 2] > 0 and block * normal == sp.zeros(3, 1)
        assert (normal.T * laplacian * normal)[0] == adj[2, 2] * (adj * laplacian).trace()
    print("Exact recovery from B: xi =", xi, "eta =", eta, "u =", u, "lambda =", k / g)
    print("Both reduced Laplacians match the unitary minors; both kernel formulas verified.")


if __name__ == "__main__":
    verify()
