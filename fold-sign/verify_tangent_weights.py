"""Polynomial checks with free variables for the two Gram kernels at tangency."""
from itertools import combinations

import sympy as sp


edges = list(combinations(range(4), 2))
complements = {e: tuple(sorted(set(range(4)) - set(e))) for e in edges}


def y_derivative(z):
    return 2 * (z[0] - z[1]) * (z[2] - z[3])


def x_derivative(z):
    return (z[0] - z[2]) * (z[1] - z[3])


def energy(weights, z):
    return sum(weights[i, j] * (z[i] - z[j])**2 for i, j in edges) / 4


def centered(z):
    return [v - sum(z)/4 for v in z]


def bloch_volume_squared(weights):
    masses = [sum(v for edge,v in weights.items() if i in edge) for i in range(3)]
    # The principal Gram block is M + w w^T. Use the rank-one determinant identity.
    M = sp.Matrix(3,3,lambda i,j: 0 if i == j else -2*weights[min(i,j),max(i,j)])
    w = sp.Matrix(masses)
    return M.det() + (w.T*M.adjugate()*w)[0]


def verify_area_normalization():
    horizontal = sp.symbols("x1:4")
    vertical = sp.symbols("y1:4")
    height = sp.symbols("h1:4")
    first, second = sp.Matrix(horizontal), sp.Matrix(vertical)
    kernel = first.cross(second)
    assert sp.expand(kernel.dot(first)) == sp.expand(kernel.dot(second)) == 0
    bloch = sp.Matrix.hstack(2*first, 2*second, sp.Matrix(height))
    assert sp.expand(bloch.det()-4*kernel.dot(sp.Matrix(height))) == 0
    # A 2x2 compression of a matrix linear in p plus a rank-one quadratic term.
    t, a, b, c, u, v = sp.symbols("t a b c u v")
    base = sp.Matrix([[a,b],[b,c]])
    vector = sp.Matrix([u,v])
    determinant = (t*base + t**2*vector*vector.T).det()
    assert sp.Poly(determinant,t).degree() == 3


def verify():
    r = sp.symbols("r1:5")
    s = sp.symbols("s1:5")
    g, k = y_derivative(r), y_derivative(s)
    tangent = k*x_derivative(r) - g*x_derivative(s)
    matrix = sp.Matrix([[1, u, v, u*v] for u,v in zip(r,s)])
    det = matrix.det(method="domain-ge")
    assert sp.expand(tangent/2-det) == 0 or sp.expand(tangent/2+det) == 0

    p = dict(zip(edges, sp.symbols("p12 p13 p14 p23 p24 p34")))
    p[2,3] = 1 - sum(weight for e,weight in p.items() if e != (2,3))
    p_comp = {e:p[complements[e]] for e in edges}
    w = [sum(weight for e,weight in p.items() if i in e) for i in range(4)]
    r0, s0 = centered(r), centered(s)
    sixth = sp.Rational(1,6)
    row_formula = sum(k*(w[i]-sixth)*r0[i]**2 - g*(1-w[i]-sixth)*s0[i]**2
                      for i in range(4))/2
    reference12 = (w[0]+w[1])/2 - sp.Rational(1,3)
    correction = -(p[0,1]-reference12)*tangent/2
    assert sp.expand(k*energy(p,r)-g*energy(p_comp,s)-row_formula-correction) == 0

    z = sp.symbols("z1:5", nonzero=True)
    inverse = [1/c for c in z]
    product = sp.prod(z)
    difference = 4*(energy(p,z)-product*energy(p_comp,inverse))
    diagonal = sum(w[i]*z[i]**2 - product*(1-w[i])/z[i]**2 for i in range(4))
    assert sp.cancel(difference-diagonal) == 0
    assert sp.cancel(y_derivative(inverse)-y_derivative(z)/product) == 0
    assert sp.cancel(x_derivative(inverse)-x_derivative(z)/product) == 0
    assert sp.expand(bloch_volume_squared(p)-bloch_volume_squared(p_comp)) == 0
    verify_area_normalization()
    print("Cross ratio, four-row energy, reciprocal formula, equal volumes, area normalization and degree bound verified.")


if __name__ == "__main__":
    verify()
