"""Exact coefficient tests on the ordinary reciprocal-kernel chart."""
import sympy as sp

from direction_count import chord_forms
from six_tangencies import (
    affine_factor, classify, gram_invariants as phase_gram_data, matrices,
    projection_data, resultant_at,
)


PAIR_ROWS = sp.Matrix([[1, 1, 0, 0], [1, 0, 1, 0], [1, 0, 0, 1]])
WALSH = 2 * PAIR_ROWS - sp.ones(3, 4)
x, y = sp.symbols("x y")


def gram_invariants(coefficients):
    """Invariants of a binary quartic in the ordinary, unscaled monomial basis."""
    a, b, c, d, e = coefficients
    invariant_i = c**2 - 3*b*d + 12*a*e
    invariant_j = 72*a*c*e + 9*b*c*d - 27*a*d**2 - 27*b**2*e - 2*c**3
    threshold = 3*b**2 - 8*a*c
    return invariant_i, invariant_j, threshold


def strictly_definite(coefficients):
    """Decide strict positivity on the real projective line when the first value is positive."""
    a = coefficients[0]
    if a <= 0:
        return False
    i, j, t = gram_invariants(coefficients)
    return bool(i > 0 and (t < 0 or t**2 < 16*a**2*i) and (j > 0 or j**2 < 4*i**3))


def hermite_minors(sextic):
    """Return the first five Hermite minors of a sextic with one ordinary double root."""
    if sextic.degree() != 6 or sextic.gcd(sextic.diff()).degree() != 1:
        raise ValueError("Expected one double root and four other distinct roots.")
    coefficients = sextic.monic().all_coeffs()
    moments = [sp.Integer(6)]
    for degree in range(1, 9):
        earlier = sum(coefficients[j]*moments[degree-j]
                      for j in range(1, min(degree-1, 6)+1))
        last = degree*coefficients[degree] if degree <= 6 else 0
        moments.append(-earlier-last)
    matrix = sp.Matrix(5, 5, lambda i, j: moments[i+j])
    return [matrix[:j, :j].det() for j in range(1, 6)]


def only_double_root_is_real(minors):
    return bool(minors[4] > 0 and min(minors[1:4]) <= 0)


def phase_sextic(weights, kernel):
    z = sp.Matrix(kernel)
    w, first = matrices(weights)
    v, second = matrices(weights[::-1])
    height_x, _ = projection_data(first, z)
    height_y, _ = projection_data(second, z.applyfunc(lambda value: 1/value))
    eliminant, _ = resultant_at(x, *phase_gram_data(w, v, height_x, height_y))
    return sp.Poly(eliminant, x, domain=sp.QQ)


def verify_identities():
    a, b, c, d, e, s = sp.symbols("a b c d e s")
    matrix = sp.Matrix([[a, b/2, s], [b/2, c-2*s, d/2], [s, d/2, e]])
    determinant = matrix.det()
    i, j, _ = gram_invariants((a, b, c, d, e))
    u = 6*s-c
    assert sp.expand(108*determinant - (u**3-3*i*u+j)) == 0
    wall = c/2 - b**2/(8*a)
    assert sp.cancel(4*a*determinant.subs(s,wall) + (a*d-b*wall)**2) == 0
    quartic = a*x**4+b*x**3+c*x**2+d*x+e
    assert sp.expand(27*sp.discriminant(quartic,x) - (4*i**3-j**2)) == 0

    z = sp.Matrix(sp.symbols("z1:5"))
    prod = sp.prod(z)
    r = WALSH*z
    dual = WALSH*z.applyfunc(lambda value: sp.cancel(prod/value))
    offsets = [dual[k]**2-prod*r[k]**2 for k in range(3)]
    assert all(sp.expand(offset-offsets[0]) == 0 for offset in offsets[1:])
    # The strict test also covers repeated nonreal roots and excludes real double roots.
    assert strictly_definite((1,0,2,0,1)) and not strictly_definite((1,0,-2,0,1))
    assert strictly_definite((1,0,0,0,1)) and not strictly_definite((1,0,0,0,-1))
    for residual, expected in (
        ((x**2+1)*(x**2+4), True),
        ((x**2-1)*(x**2+4), False),
        ((x**2-1)*(x**2-4), False),
    ):
        assert only_double_root_is_real(hermite_minors(sp.Poly(x**2*residual, x))) == expected


def hard_sector_forms(weights, kernel):
    """Compute the angular forms of one rational point in the strict hard sector.

    The x-axis of the binary forms denotes (0,1,-1). Strict positivity of the
    quartic is the re-entry test on the ordinary stratum with squarefree residual.
    """
    weights = tuple(sp.Rational(value) for value in weights)
    z = sp.Matrix([sp.Rational(value) for value in kernel])
    if len(weights) != 6 or sum(weights) != 1 or min(weights) <= 0:
        raise ValueError("Expected six positive edge weights with sum one.")
    if len(z) != 4 or len(set(z)) != 4 or sp.prod(z) <= 0:
        raise ValueError("Expected four distinct nonzero kernel entries with positive product.")
    side1, side2, side3 = [weights[i]*weights[5-i] for i in range(3)]
    if 4*side1*side2 <= (side1+side2-side3)**2:
        raise ValueError("The nonreal reciprocal chart needs a strict Plücker triangle.")
    masses, first = matrices(weights)
    _, second = matrices(weights[::-1])
    first = PAIR_ROWS*first*PAIR_ROWS.T
    second = PAIR_ROWS*second*PAIR_ROWS.T
    D = sp.prod(z)
    r, s = WALSH*z, WALSH*z.applyfunc(lambda value: D/value)
    a, b = first*r, second*s
    g, h = r.dot(a), s.dot(b)
    gap = D*g-h
    lam = D*g/h
    diagonal = list(first.diagonal())
    assert diagonal == list(second.diagonal()) and first.det() == second.det() > 0
    assert g > 0 and h > 0
    X, Y = first-a*a.T/g, second-b*b.T/h
    radial = affine_factor(weights,z)
    if gap <= 0 or radial <= 0 or any(value >= 0 for value in (lam*X-Y).diagonal()):
        raise ValueError("This test requires lambda > 1, F > 0, and three negative axial gaps.")
    # x-axis in the direction chart denotes the negative reference (0,1,-1).
    direction = (y,x,-x-y)
    reduced, selector = chord_forms(X,Y,lam,y,x)
    terms = [direction[(i+1)%3]*direction[(i+2)%3] for i in range(3)]
    aa = [g*ei-ai**2 for ei,ai in zip(diagonal,a)]
    bb = [h*ei-bi**2 for ei,bi in zip(diagonal,b)]
    qa, qb = sum(t*k for t,k in zip(aa,terms)), sum(t*k for t,k in zip(bb,terms))
    ell = sum(ri**2*ni for ri,ni in zip(r,direction))
    cleared = (h*qa-g*qb)*(D*qa-qb)+gap**2*first.det()*ell*sp.prod(direction)
    assert sp.expand(cleared-g*h**2*(lam-1)**2*reduced) == 0
    cubic_terms = [(D*g+h)*ai**2-2*g*bi**2-g*gap*ei for ai,bi,ei in zip(a,b,diagonal)]
    assert sp.expand(g*gap*selector+sum(q*k for q,k in zip(cubic_terms,terms))) == 0
    coefficients = sp.Poly(cleared.subs(y,1),x).all_coeffs()
    assert len(coefficients)==5 and coefficients[0]>0
    return (list(masses), diagonal, radial, lam, ell, selector, reduced, coefficients)


def verify_kernel(weights, kernel, mass_profile, diagonal, selector_interval, quartic_interval, rises):
    w, e, radial, lam, ell, selector, reduced, coefficients = hard_sector_forms(weights,kernel)
    assert w == mass_profile and e == diagonal
    chosen = {x:-11, y:10}
    assert ell.subs(chosen)>0
    sv, rv = selector.subs(chosen), reduced.subs(chosen)
    assert selector_interval[0]<sv<selector_interval[1] and quartic_interval[0]<rv<quartic_interval[1]
    assert (sv<0 or rv<0) == rises
    assert not strictly_definite(coefficients)
    i, j, threshold = gram_invariants(coefficients)
    assert 4*i**3-j**2 > 0 and threshold > 0 and 16*coefficients[0]**2*i-threshold**2 < 0
    assert classify(weights,sp.Matrix(kernel)) == (2,False,-1,1,-1,1)
    sextic = phase_sextic(weights,kernel).monic()
    minors = hermite_minors(sextic)
    linear = sextic.gcd(sextic.diff()).monic()
    residual = sextic.exquo(linear**2)
    xi = -linear.TC()
    assert minors[4] == 2*residual.eval(xi)**2*residual.discriminant()
    numerator, denominator = sp.fraction(sp.cancel((4*i**3-j**2)/(6*minors[4])))
    assert sp.integer_nthroot(numerator,2)[1] and sp.integer_nthroot(denominator,2)[1]
    assert all(value > 0 for value in minors) and not only_double_root_is_real(minors)
    assert sp.Poly.from_list(coefficients,x).count_roots(-sp.oo,sp.oo) == 4
    print("kernel",kernel,"F",radial,"lambda",lam,
          "inward factor",ell.subs(chosen),"chord gap sign",1 if rises else -1,
          "physical residual roots",2,"Hermite minor signs",[sp.sign(v) for v in minors])


if __name__ == "__main__":
    verify_identities()
    Q = sp.Rational
    weights = tuple(Q(i,3120000) for i in (347281,347281,959038,615838,425281,425281))
    mass_profile = [Q(53,100),Q(89,200),Q(89,200),Q(29,50)]
    diagonal = [Q(788413,1560000),Q(788413,1560000),Q(1,390)]
    verify_kernel(weights, [1,2,3,5], mass_profile, diagonal, (-2,-1), (-1,0), True)
    verify_kernel(weights, [-Q(1999,1000),-1,1,2], mass_profile, diagonal, (290,291), (21047,21048), False)
