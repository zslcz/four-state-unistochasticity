"""Exact identities and independent general-Gram checks for the one-swap theorem."""

from itertools import combinations

import sympy as sp

from check_unistochastic_rays import exact_curves


def entries(s, w, p, q, m, k):
    a, b = (s-p-q+m)/2, (s+p-q-m)/2
    c, d = (s-p+q-m)/2, (s+p+q+m)/2
    e, f = (w+q)/2, (w-q)/2
    g, h = (w+p)/2, (w-p)/2
    i, j = (s+k)/2, (s-k)/2
    return sp.Matrix([[a,b,e,e], [c,d,f,f], [g,h,i,j], [g,h,j,i]])


def check_identities():
    s,w,p,q,m,k,y = sp.symbols("S W p q m k y", real=True)
    table = entries(s,w,p,q,m,k)
    a,b,c,d = [list(table[:, j]) for j in range(4)]
    l = [a[i]*b[i] for i in range(4)]
    r = [c[i]*d[i] for i in range(4)]
    def shift(i,j):
        return (a[i]*a[j]+b[i]*b[j]-c[i]*c[j]-d[i]*d[j])/2
    x = y-p*p
    def triangle(t,u,v):
        return 4*t*u-(t+u-v)**2
    kl = triangle(x,*l[:2])
    kr = triangle(y,*r[:2])
    prod = (y-p*p)*(y-q*q)
    sq = (m*y-s*p*q)**2
    identities = [
        r[0]+r[1]-l[0]-l[1]+2*shift(0,1)-p*p,
        -(x+l[0]-l[1])/4+shift(0,2)+(y+r[0]-r[1])/4,
        4*l[2]-x-(w*w-y), 4*r[2]-y-(s*s-k*k-y),
        kr-(w*w-y)*(y-q*q),
        y*kl-(s*s-y)*prod+sq,
        (4*l[2]-x)*kl*y-(4*r[2]-y)*kr*x-(w*w-y)*(k*k*prod-sq),
    ]
    assert all(sp.expand(expr) == 0 for expr in identities)
    amp = sp.sqrt((1-p*p/w**2)*(1-q*q/w**2))
    cap = s*p*q/w**2 + sp.sqrt(s*s-w*w)*amp
    # Differentiate with dS/dh=dW/dh=1. Remove the radicals analytically.
    slope = sp.diff(cap,s)+sp.diff(cap,w)
    expected = ((s-w)/sp.sqrt(s*s-w*w)*amp
                + sp.sqrt(s*s-w*w)*amp*(p*p/(w*w-p*p)+q*q/(w*w-q*q))/w
                - (2*s-w)*p*q/w**3)
    assert sp.simplify(slope-expected) == 0
    print("Seven Gram identities and the upper-endpoint derivative verified symbolically.")


def exact_gram_check(table):
    """Eliminate the second Gram entry and test all principal minors exactly.

    For the selected strictly positive examples a projected root and the common
    quadratic center determine two real planar Grams. Symmetry can make the
    resultant a square, so all distinct real roots must be examined.
    """
    x,y,left,right = exact_curves(table)
    f,g = left.det(),right.det()
    projected = sp.Poly(sp.resultant(f,g,y), x).sqf_part()
    for root in sp.solve(projected.as_expr(),x):
        if root.is_real is not True:
            continue
        first = sp.Poly(f.subs(x,root), y, extension=True)
        second = sp.Poly(g.subs(x,root), y, extension=True)
        common = first.gcd(second)
        if common.degree() < 1:
            continue
        if common.degree() == 2:
            A,B,C = common.all_coeffs()
            delta = sp.factor(B*B-4*A*C)
            if sp.sign(delta) == -1:
                continue
            candidates = [(-B+sign*sp.sqrt(delta))/(2*A) for sign in (1,-1)]
        else:
            A,B = common.all_coeffs()
            candidates = [-B/A]
        minors = [gram[i,i]*gram[j,j]-gram[i,j]**2 for gram in (left,right)
                  for i,j in combinations(range(3),2)]
        for candidate in candidates:
            subs = {x:root,y:candidate}
            if all(sp.sign(sp.simplify(minor.subs(subs))) in (0,1) for minor in minors):
                return True
    return False


if __name__ == "__main__":
    check_identities()
    R = sp.Rational
    endpoint = entries(R(2,5),R(3,5),R(3,20),R(1,5),R(6,25),R(1,10))
    flat = sp.ones(4)/4
    print("Non-A endpoint scaled by 200:", 200*endpoint, flush=True)
    for t in (R(1),R(3,4),R(1,2),R(1,4)):
        assert exact_gram_check(flat+t*(endpoint-flat))
        print("Unrestricted Gram determinants and minors certified at t =",t,flush=True)
    s,w,p,q,m,k = R(5,8),R(3,8),R(21,200),R(3,10),R(107,250),R(1,10)
    extra = entries(s,w,p,q,m,k)
    amp = sp.sqrt((1-p*p/w**2)*(1-q*q/w**2))
    assert m == s*p*q/w**2+sp.sqrt(s*s-w*w)*amp
    assert m > s*p/q+k
    for t in (R(1),R(1,2)):
        assert exact_gram_check(flat+t*(extra-flat))
    print("Extra upper endpoint strictly beyond both ordinary curves: certified at t = 1, 1/2.")
    v = sp.Matrix([3,-1,-1,-1])
    assert not exact_gram_check(flat-v*v.T/60)
    print("Known non-unistochastic control excluded by the unrestricted Grams.")
