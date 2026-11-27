"""Exact checks on the two previously studied rays. No direction search."""
from itertools import permutations

import sympy as sp

from verify_radial_sections import (
    FOLD_U, J, Q, STAR, W, gram_determinant, identities, rational_interval_polynomial,
    reduced_count, t, x,
)


def signs_near_flat(name, direction):
    walsh = W.T * direction * W
    products = [sp.prod(walsh[i, p[i]] for i in range(3))
                for p in permutations(range(3))]
    assert all(products)
    for side in (1, -1):
        predicted = sum(1 for value in products if side * value > 0)
        observed, all_real, signed = reduced_count(J + side * direction / 4096)
        assert observed == predicted and all_real == 6
        print(name, "side", side, "positive transversals", predicted,
              "physical roots", observed, "Hermite signatures", all_real, signed)


def sextic(direction):
    raw, tests, _ = identities(J + t * direction)
    poly = lambda expr: sp.Poly(expr, x, t, domain=sp.QQ)
    resultant = poly(raw).exquo(poly(256 * x**2 * tests[1]**2))
    _, integer = resultant.clear_denoms(convert=True)
    content, primitive = sp.Poly(integer.as_expr(), x, domain=sp.ZZ[t]).primitive()
    c = sp.Poly(content, t)
    assert c.monoms() == [(4,)] and c.LC() > 0  # here the normalization is a positive multiple of t^4
    assert primitive.degree() == 6
    return primitive, tests


def flat_gram_cancellation():
    L, u, v, s1, s2, s3 = sp.symbols("L u v s1 s2 s3")
    w = -L - u - v
    gram = sp.Matrix([[L, u, v], [u, L, w], [v, w, L]])
    s = [s1, s2, s3]
    difference = sp.Matrix(3, 3, lambda i, j: -s[i]/2 if i == j else (s[i]+s[j])/4)
    assert sp.expand((gram.adjugate()*difference).trace()) == 0
    print("Flat Gram determinants: the first-order difference vanishes identically.")


def check_rational_fold(direction):
    for perm, expected in [((0, 1, 2, 3), Q(1600, 531441)),
                           ((0, 2, 1, 3), Q(903268, 13286025))]:
        f, tests = sextic(direction[:, list(perm)])
        expr = f.as_expr()
        point = {x: expected, t: 1}
        at_one = sp.Poly(expr.subs(t, 1), x, domain=sp.QQ)
        linear = sp.Poly(x - expected, x)
        assert at_one.gcd(at_one.diff()).monic() == linear
        quartic = at_one.exquo(linear**2)
        qt = [sp.sign(g.subs(point)) for g in tests]
        ft = sp.sign(sp.diff(expr, t).subs(point))
        fxx = sp.sign(sp.diff(expr, x, 2).subs(point))
        if perm == (0, 1, 2, 3):
            assert qt[2] == 0 and ft == 0 and fxx == 1
            print("C_f at t=1, original columns: double root", expected,
                  "T=0, f_t=0, f_xx>0")
            continue
        assert qt == [1]*6 and (ft, fxx) == (1, -1)
        weight = tests[2].subs(t, 1)
        joint = sp.polys.polytools.intervals([quartic.as_expr(), weight], strict=True)
        inside = 0
        for (lo, hi), ids in joint:
            assert len(ids) == 1
            if 0 in ids and weight.subs(x, (lo + hi)/2) > 0:
                inside += 1
        assert inside == 2
        assert quartic.discriminant() < 0
        assert sp.resultant(weight, at_one.as_expr(), x) != 0
        assert weight.subs(x, Q(1, 16)) > 0 and at_one.eval(Q(1, 16)) < 0
        print("C_f at t=1, columns 1,3,2,4: double root", expected,
              "T>0, f_t>0, f_xx<0, disc(quartic)<0, residual physical roots", inside,
              "jump 2 -> 4")


def check_normal_factors():
    unitary = FOLD_U[:, [0, 2, 1, 3]]
    B = unitary.applyfunc(lambda z: sp.expand_complex(z*sp.conjugate(z)))

    def gram_and_laplacian(j, k):
        phase = [unitary[i, j]*sp.conjugate(unitary[i, k]) for i in range(4)]
        gram = sp.Matrix(3, 3, lambda i, l: sp.re(phase[i]*sp.conjugate(phase[l])))
        lap = sp.zeros(4)
        for i in range(4):
            for l in range(i+1, 4):
                minor = unitary[i, j]*unitary[l, k] - unitary[l, j]*unitary[i, k]
                weight = sp.expand_complex(minor*sp.conjugate(minor))/4
                lap[i, i] += weight
                lap[l, l] += weight
                lap[i, l] = lap[l, i] = -weight
        return gram, lap[:3, :3]

    X, L = gram_and_laplacian(0, 1)
    Y, Lc = gram_and_laplacian(2, 3)
    xi = X[0, 0]+X[1, 1]+2*X[0, 1]
    u = Y[0, 0]+Y[1, 1]+2*Y[0, 1]
    y = sp.Symbol("y")
    g, k = [sp.diff(gram_determinant(
        [B[i, j]*B[i, l] for i in range(4)], mat[0, 1], y), y).subs(y, mat[0, 2])
        for mat, j, l in ((X, 0, 1), (Y, 2, 3))]
    A, C = (X.adjugate()*L).trace(), (Y.adjugate()*Lc).trace()
    assert xi == Q(903268, 13286025) and min(xi, u, A, C) > 0
    assert (k/g, u/xi, C/A) == (Q(16, 7), Q(418212, 225817), Q(976388, 572133))
    raw, tests, _ = identities(J+t*(B-J))
    point = {t: 1, x: xi}
    # At the common zero f=0, differentiation of 256*x^2*u^2*f costs only this factor.
    actual = sp.diff(raw, t).subs(point)/(256*xi**2*tests[1].subs(point)**2)
    assert actual == (xi*k-u*g)*(k*A-g*C) and actual > 0
    print("C_f normal derivative, exact ratios k/g, u/x, C/A:",
          k/g, u/xi, C/A, "; two-factor identity agrees with the canonical resultant derivative.")


def algebraic_sign(poly, minimal, bracket):
    """Sign at the isolated real zero of minimal, using rational intervals."""
    p = sp.Poly(poly, t, domain=sp.QQ).rem(minimal)
    if p.is_zero:
        return 0
    a, b = bracket
    for digits in (24, 48, 96, 192, 384):
        a, b = minimal.refine_root(a, b, eps=Q(1, 10**digits))
        lo, hi = rational_interval_polynomial(p.as_expr(), t, a, b)
        if lo > 0 or hi < 0:
            return 1 if lo > 0 else -1
    raise ArithmeticError("sign not isolated")


def check_conjugate_folds(direction):
    f, tests = sextic(direction)
    chain = f.subresultants(f.diff())
    lin = next(p for p in chain if p.degree() == 1)
    disc = sp.Poly(f.discriminant(), t, domain=sp.QQ)
    all_factors = disc.factor_list()[1]
    factors = [(p, mult) for p, mult in all_factors if p.degree() == 22]
    assert len(factors) == 1 and factors[0][1] == 1
    minimal = factors[0][0].monic()
    a, b = [sp.Poly(c, t, domain=sp.QQ).rem(minimal) for c in lin.all_coeffs()]
    assert a.gcd(minimal).degree() == 0
    xi = (-b * a.invert(minimal)).rem(minimal)
    endpoint = Q(441, 409)
    touch = sp.Poly(sp.resultant(f.as_expr(), tests[2], x), t, domain=sp.QQ)
    linear_lead = sp.Poly(lin.LC(), t, domain=sp.QQ)
    sextic_lead = sp.Poly(f.LC(), t, domain=sp.QQ)
    # These three tests are over the entire complex t-line, including non-real roots.
    residual = disc.exquo(sp.Poly(t**14, t, domain=sp.QQ))
    assert disc.degree() == 60 and residual.degree() == 46 and residual.eval(0) != 0
    assert sextic_lead.degree() == 0 and sextic_lead.LC() != 0
    assert all(sp.degree(f.nth(i), t) <= 12-2*i for i in range(7))
    assert residual.gcd(linear_lead).degree() == 0
    assert residual.gcd(touch).degree() == 0
    assert residual.gcd(residual.diff()).gcd(residual.diff((t, 2))).degree() == 0
    assert sorted((p.degree(), m) for p, m in all_factors if p.eval(0) != 0) == [
        (4, 2), (4, 2), (4, 2), (22, 1)]
    print("B_* complex certificate: sextic leading coefficient constant and nonzero;"
          " discriminant degree 60, origin order 14, residual degree 46."
          " GCD degrees with Sres1 leading coefficient, endpoint resultant,"
          " and with both first two derivatives: 0, 0, 0.")
    crossing_bound = 0
    even_contacts = 0
    for factor, mult in all_factors:
        n = int(factor.count_roots(0, endpoint))
        n -= int(factor.eval(0) == 0) + int(factor.eval(endpoint) == 0)
        if not n:
            continue
        assert not any(g.rem(factor).is_zero for g in (touch, linear_lead, sextic_lead))
        if mult % 2 == 0:
            assert factor.degree() == 4 and mult == 2 and n == 1
            even_contacts += n
        else:
            assert factor.degree() == 22 and mult == 1 and n == 2
            crossing_bound += n
    assert (even_contacts, crossing_bound) == (3, 2)
    print("B_* entire positive segment: 3 isolated even double-root contacts away from"
          " endpoints, 2 remaining pair changes at most, initial 4 roots.")

    def specialize(expr):
        out = sp.Poly(0, t, domain=sp.QQ)
        for c in sp.Poly(expr, x).all_coeffs():
            out = (out * xi + sp.Poly(c, t, domain=sp.QQ)).rem(minimal)
        return out

    expr = f.as_expr()
    assert specialize(expr).is_zero and specialize(sp.diff(expr, x)).is_zero
    ft, fxx = [specialize(g) for g in (sp.diff(expr, t), sp.diff(expr, x, 2))]
    T = specialize(tests[2])
    for label, lo, hi, left_counts, right_counts in (
        ("interior", "1.05060", "1.05080", (4, 6), (2, 4)),
        ("exit", "1.0615", "1.0616", (2, 4), (0, 2)),
    ):
        lo, hi = Q(lo), Q(hi)
        assert disc.sqf_part().count_roots(lo, hi) == 1
        assert minimal.count_roots(lo, hi) == 1
        assert algebraic_sign(T, minimal, (lo, hi)) == 1
        st = algebraic_sign(ft, minimal, (lo, hi))
        sx = algebraic_sign(fxx, minimal, (lo, hi))
        assert st * sx == 1
        assert touch.count_roots(lo, hi) == 0
        left = reduced_count(J + lo * direction)[:2]
        right = reduced_count(J + hi * direction)[:2]
        assert left == left_counts and right == right_counts
        residual_real = right[1]
        quartic_disc_sign = (-1)**((4 - residual_real)//2)
        sd = algebraic_sign(disc.diff(), minimal, (lo, hi))
        assert sd == -st * sx * quartic_disc_sign
        print("B_*", label, "degree 22, signs (f_t, f_xx, disc(quartic))",
              (st, sx, quartic_disc_sign), "residual physical roots", right[0],
              "jump", left[0], "->", right[0])


if __name__ == "__main__":
    flat_gram_cancellation()
    fold = FOLD_U.applyfunc(lambda z: sp.expand_complex(z * sp.conjugate(z)))
    directions = [("B_*", STAR - J), ("C_f", fold - J)]
    for label, direction in directions:
        signs_near_flat(label, direction)
    check_rational_fold(directions[1][1])
    check_normal_factors()
    check_conjugate_folds(directions[0][1])
