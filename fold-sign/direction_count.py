"""Count distinct selected real projective roots of a rational direction quartic."""
from pathlib import Path
import sys

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))
from verify_radial_sections import trace_signature, x


def direction_counts(quartic, selector, u, v):
    """Return the number of distinct real directions and the number with selector ≥ 0.

    The inputs are homogeneous forms of degrees four and two, respectively.
    A zero selector is allowed. An identically zero quartic has no finite root list.
    """
    form = sp.Poly(quartic, u, v, domain=sp.QQ)
    sign_form = sp.Poly(selector, u, v, domain=sp.QQ)
    if form.total_degree() != 4 or not form.is_homogeneous:
        raise ValueError("Expected a nonzero homogeneous quartic.")
    if not sign_form.is_zero and (sign_form.total_degree() != 2 or not sign_form.is_homogeneous):
        raise ValueError("Expected a homogeneous quadratic selector or zero.")
    # Any five fixed, distinct directions include a nonroot of a nonzero quartic.
    slope = next(j for j in range(5) if form.as_expr().subs({u: 1, v: j}) != 0)
    chart = {u: x, v: slope*x+1}
    polynomial = sp.Poly(form.as_expr().subs(chart, simultaneous=True), x, domain=sp.QQ)
    reduced = polynomial.sqf_part()
    weight = sign_form.as_expr().subs(chart, simultaneous=True).expand()
    total = trace_signature(reduced, 1)
    if weight == 0:
        return total, total
    signed = trace_signature(reduced, weight)
    nonzero = trace_signature(reduced, weight**2)
    return total, total - (nonzero-signed)//2


def chord_forms(X, Y, lam, u, v):
    diagonal = (u, v, -u-v)
    def quadratic(block):
        return sum(block[j,j]*diagonal[(j+1)%3]*diagonal[(j+2)%3] for j in range(3))
    linear = sp.trace(X.adjugate()*sp.diag(*diagonal))
    qx, qy = quadratic(X), quadratic(Y)
    h = (qx-qy)/(lam-1)
    return h*(h+qx)+linear*sp.prod(diagonal), 2*h+qx


if __name__ == "__main__":
    from regular_loss import M, N, E, r, rprime, z, block

    u, v = sp.symbols("u v")
    for displacement, expected in ((-sp.Rational(1,4096),4),(0,3),(sp.Rational(1,4096),2)):
        first, second = M+displacement*E, N+displacement*E
        X, _ = block(first, r)
        Y, _ = block(second, rprime)
        lam = r.dot(first*r)/(sp.prod(z)*rprime.dot(second*rprime))
        forms = chord_forms(X, Y, lam, u, v)
        assert lam > 1 and direction_counts(*forms, u, v) == (expected, expected)
        print("displacement", displacement, "distinct effective directions", expected)
    # An exact chart check with a projective root at infinity and a selector zero.
    test_quartic = u*v*(u-v)*(u+v)
    assert direction_counts(test_quartic, u*v, u, v) == (4,3)
