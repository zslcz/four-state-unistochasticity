"""An exact zero of the proposed sign product on the strictly positive quartic locus."""
from itertools import combinations
from pathlib import Path
import sys

import sympy as sp

RELEASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(RELEASE / "python"))
from verify_radial_sections import FOLD_U, J, identities, reduced_count, t, x


def verify():
    root = sp.sqrt(609)
    field = sp.QQ.algebraic_field(root)
    def elem(value):
        return field.from_sympy(sp.sympify(value))

    def sign(value):
        # Exact comparison of a+b*sqrt(609) with zero.
        v = sp.expand(field.to_sympy(value))
        b = v.coeff(root)
        a = v - b*root
        assert a.is_Rational and b.is_Rational
        if b == 0 or sp.sign(a) == sp.sign(b):
            return sp.sign(a)
        if a == 0:
            return sp.sign(b)
        return sp.sign(a)*sp.sign(a*a - 609*b*b)

    R = sp.Rational
    tau = R(1377,1045)-R(108,7315)*root
    assert sp.expand(80465*tau**2-212058*tau+129033) == 0
    X = elem(R(4330954,19552995)-R(1406534,6856245)*tau)
    endpoint = FOLD_U.applyfunc(lambda v: sp.expand(v*v.conjugate()))
    B = [[elem(J[i,j]+tau*(endpoint[i,j]-J[i,j])) for j in range(4)] for i in range(4)]
    assert all(sign(v) > 0 for row in B for v in row)
    a,b,c,d = zip(*B)
    l = [a[i]*b[i] for i in range(4)]
    h = [c[i]*d[i] for i in range(4)]
    def delta(i,j):
        return (a[i]*a[j]+b[i]*b[j]-c[i]*c[j]-d[i]*d[j])/2
    z = (X-l[0]-l[1])/2
    Z = z+delta(0,1)
    u = h[0]+h[1]+2*Z

    def coefficients(v, pair, axis, shift):
        v1,v2,v3,v4 = v
        rem = (v4-v1-v2-v3)/2-pair
        lin = 2*(pair+v1)*rem
        const = v1*v2*v3-v1*rem**2-v3*pair**2
        return lin-2*axis*shift, const+lin*shift-axis*shift**2

    bG,cG = coefficients(l,z,X,field.zero)
    bK,cK = coefficients(h,Z,u,delta(0,2))
    m = X*bK-u*bG
    assert sign(m) != 0
    y = (u*cG-X*cK)/m
    g,k = bG-2*X*y,bK-2*u*y
    assert -X*y*y+bG*y+cG == -u*y*y+bK*y+cK == field.zero
    assert sign(g) != 0 and sign(k) != 0
    assert g*k == bG*bK+2*X*cK+2*u*cG
    assert g*g == bG*bG+4*X*cG
    def triangle(axis,v1,v2):
        return 4*axis*v1-(axis+v1-v2)**2
    assert all(sign(v)>0 for v in [X,u,triangle(X,*l[:2]),triangle(X,*l[2:]),
                                   triangle(u,*h[:2]),triangle(u,*h[2:])])

    # The published identity is raw = 256*x^2*u^2 times the canonical resultant.
    raw, tests, _ = identities(J+t*(endpoint-J))
    F = sp.Poly(raw,x,t,domain=sp.QQ)
    denominator = sp.Poly(256*x*x*tests[1]**2,x,t,domain=sp.QQ)
    canonical = F.exquo(denominator)
    t0 = elem(tau)
    coeffs = {}
    for (i,j),c0 in canonical.terms():
        coeffs[i,] = coeffs.get((i,),field.zero) + elem(c0)*t0**j
    f = sp.Poly.from_dict(coeffs,x,domain=field)
    linear = sp.Poly(x-field.to_sympy(X),x,domain=field)
    assert f.degree() == 6 and f.gcd(f.diff()).monic() == linear
    q = f.exquo(linear**2)
    assert q.degree() == 4 and q.gcd(q.diff()).degree() == 0
    assert all(sign(v)>0 for v in q.rep.to_list())

    def kernel(lengths, pair, phase):
        v1,v2,v3,v4 = lengths
        w = (v4-v1-v2-v3)/2-pair-phase
        D = v1*v2-pair**2
        assert sign(D)>0
        return [pair*w-v2*phase, pair*phase-v1*w, D, field.zero],D,w

    nx,dx,w = kernel(l,z,y)
    ny,dy,_ = kernel(h,Z,y+delta(0,2))
    inner = {(0,1):z,(0,2):y,(1,2):w}
    for i in range(3):
        inner[i,3] = -l[i]-sum((inner[min(i,j),max(i,j)] for j in range(3) if i!=j),field.zero)
    edges = list(combinations(range(4),2))
    weights = {(i,j):(a[i]*b[j]+a[j]*b[i]-2*inner[i,j])/4 for i,j in edges}
    assert all(sign(weight)>=0 for weight in weights.values())
    # The Bloch vectors (2 Re v_i, 2 Im v_i, a_i-b_i) span a plane
    # exactly when the dependence among the planar v_i also kills their heights.
    coplanar = sum((nx[i]*(a[i]-b[i]) for i in range(4)),field.zero) == field.zero
    assert coplanar and all(sign(weight)>0 for weight in weights.values())
    print('Coplanar left Bloch vectors, six strictly positive minor weights:',
          coplanar, all(sign(weight)>0 for weight in weights.values()))
    def energy(n, complementary):
        total = field.zero
        for i,j in edges:
            edge = tuple(sorted(set(range(4))-{i,j})) if complementary else (i,j)
            total += weights[edge]*(n[i]-n[j])**2
        return total
    A,C = energy(nx,False)/dx, energy(ny,True)/dy
    assert sign(A)>0 and sign(C)>0
    assert g == 2*nx[2]*(nx[0]-nx[1])/dx and k == 2*ny[2]*(ny[0]-ny[1])/dy
    assert k*A == g*C and X*k != u*g
    # Independently differentiate the original radial resultant at fixed x=xi.
    derivative = sum((elem(c)*X**i*t0**j for (i,j),c in canonical.diff(t).terms()),field.zero)
    assert derivative == field.zero
    _, primitive = sp.Poly(canonical.as_expr(),x,domain=sp.QQ[t]).primitive()
    disc = sp.Poly(primitive.discriminant(),t,domain=sp.QQ)
    minimal = sp.Poly(80465*t*t-212058*t+129033,t,domain=sp.QQ).monic()
    assert disc.exquo(minimal**2).rem(minimal) != sp.Poly(0,t,domain=sp.QQ)
    lo,hi = R('0.95335'),R('0.95336')
    isolated = [interval for factor,_ in disc.factor_list()[1]
                for interval in factor.intervals(inf=lo,sup=hi)]
    assert len(isolated) == 1 and minimal.count_roots(lo,hi) == 1
    assert [reduced_count(J+r*(endpoint-J))[0] for r in (lo,hi)] == [2,2]
    # In a different column order the same table has a strict interior witness.
    reordered = endpoint[:,[0,2,1,3]]
    other_raw,other_tests,_ = identities(J+t*(reordered-J))
    test_x = R(2035051,50000000)
    def value_at_witness(poly):
        coeffs = sp.Poly(poly.subs(x,test_x),t,domain=sp.QQ).rem(minimal)
        return sum((elem(c0)*t0**j for (j,),c0 in coeffs.terms()),field.zero)
    assert sign(value_at_witness(other_raw)) == -1
    assert all(sign(value_at_witness(v)) == 1 for v in other_tests)
    print('t =',tau,'xi =',field.to_sympy(X))
    print('lambda = C/A =',field.to_sympy(k/g),'approx',sp.N(field.to_sympy(k/g),10))
    print('u/xi =',field.to_sympy(u/X),'approx',sp.N(field.to_sympy(u/X),10))
    print('sign(m), sign(g), sign(k):',sign(m),sign(g),sign(k))
    print('q has five positive coefficients; exact radial derivative zero; side counts 2,2.')
    print('After swapping columns 2 and 3: strict negative resultant with all physical tests positive.')


if __name__ == '__main__':
    verify()
