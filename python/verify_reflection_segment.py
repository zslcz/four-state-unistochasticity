"""Exact witness for a generic four-dimensional reflection segment (SymPy).

The test uses necessary real orthogonality equations for column pairs (1, 2)
and (1, 3). The segment is parameterized from the flat table at t=0 to the
reflected table at t=1. All polynomial calculations are exact.
"""

import sympy as sp


def column_pair_equation(table, first, second, t):
    products = [
        sp.Poly(table[row, first] * table[row, second], t, domain=sp.QQ)
        for row in range(4)
    ]
    a, b, c, d = products
    return ((a + b - c - d) ** 2 - 4 * a * b - 4 * c * d) ** 2 - 64 * a * b * c * d


def reduce_mod_seven(poly):
    coefficients = []
    for coefficient in poly.all_coeffs():
        num, den = coefficient.as_numer_denom()
        coefficients.append(int(num) * pow(int(den), -1, 7) % 7)
    return sp.Poly.from_list(coefficients, poly.gens[0], modulus=7)


def main():
    t = sp.symbols("t")
    walsh = sp.Matrix([[1, 1], [1, -1]])
    flat_root = sp.kronecker_product(walsh, walsh) / 2
    v = sp.Matrix([1, 2, 3, 5])
    reflection = sp.eye(4) - 2 * v * v.T / v.dot(v)
    endpoint = (reflection * flat_root).applyfunc(lambda x: x**2)
    table = (1 - t) * sp.ones(4) / 4 + t * endpoint
    common_factor = sp.Poly(t**3 * (t - 1), t, domain=sp.QQ)
    equations = [column_pair_equation(table, 0, col, t) for col in (1, 2)]
    quotients = [equation.exquo(common_factor) for equation in equations]
    modular = [reduce_mod_seven(poly) for poly in quotients]
    exact_gcd = sp.gcd(*equations).monic()
    resultant = int(modular[0].resultant(modular[1])) % 7
    print("Full gcd over the rationals:", sp.factor(exact_gcd.as_expr()))
    print("Residual quartics modulo 7:", [poly.as_expr() for poly in modular])
    print("Resultant modulo 7:", resultant)
    assert exact_gcd == common_factor
    assert all(poly.degree() == 4 for poly in modular)
    assert resultant == 3


if __name__ == "__main__":
    main()
