"""Exact closed-interval Hermite test at an ordinary critical table.

fold_test accepts positive rational 4-by-4 bistochastic tables.  The theorem
also holds over the reals.  The canonical resultant sign matters for the
radial derivative; monic normalization is used only for counting roots.
"""
from pathlib import Path
import sys

import sympy as sp

from six_tangencies import gram_invariants, matrices, points, projection_data, resultant_at

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))
from verify_radial_sections import FOLD_U, J, trace_signature, x


def closed_count(poly, window):
    """Return the two Hermite signatures, endpoint count and closed root count."""
    if poly.gens != window.gens:
        raise ValueError("Use the same indeterminate for the polynomial and the window.")
    if poly.is_zero or window.degree() != 2 or window.LC() >= 0 or window.discriminant() <= 0:
        raise ValueError("Expected a nonzero polynomial and a strict bounded quadratic window.")
    poly = poly.sqf_part()
    if poly.degree() == 0:
        return 0, 0, 0, 0
    # The published Newton-sum routine uses x as its power-basis indeterminate.
    poly = sp.Poly.from_list(poly.all_coeffs(),x,domain=poly.domain)
    window = sp.Poly.from_list(window.all_coeffs(),x,domain=window.domain)
    real = trace_signature(poly, 1)
    weighted = trace_signature(poly, window.as_expr())
    endpoints = poly.gcd(window).degree()
    twice = real+weighted+endpoints
    assert twice >= 0 and twice % 2 == 0
    assert (real+weighted>0) == (twice>0)
    return real, weighted, endpoints, twice//2


def column_data(table):
    a,b,c,d = (table.col(j) for j in range(4))
    return (a.multiply_elementwise(b), c.multiply_elementwise(d),
            (a*a.T+b*b.T-c*c.T-d*d.T)/2)


def fold_test(table):
    table = sp.Matrix(table)
    if table.shape != (4,4) or any(not n.is_Rational or n<=0 for n in table):
        raise ValueError("Expected a strictly positive rational 4-by-4 table.")
    ones = sp.ones(4,1)
    if table*ones != ones or table.T*ones != ones:
        raise ValueError("Expected row and column sums of one.")
    left,right,delta = column_data(table)
    f = sp.Poly(resultant_at(x,left,right,delta)[0], x, domain=sp.QQ)
    if f.degree()!=6 or f.gcd(f.diff()).degree()!=1:
        raise ValueError("The ordinary sextic stratum requires exactly one double root.")
    linear = f.gcd(f.diff()).monic()
    xi = -linear.TC()
    T = sp.Poly(4*left[0]*left[1]-(x-left[0]-left[1])**2,x)
    if T.eval(xi)<=0:
        raise ValueError("The ordinary double root must lie in the open physical interval.")
    residual = f.exquo(linear**2)
    sig1,sigT,endpoints,count = closed_count(residual,T)
    r = sp.Symbol("r")
    at_xi = resultant_at(xi,*column_data(J+r*(table-J)))[0]
    slope = sp.diff(at_xi,r).subs(r,1)
    return dict(xi=xi, radial=slope, sig1=sig1, sigT=sigT, endpoints=endpoints,
                residual_roots=count, reentry=bool(slope<0 and sig1+sigT==0))


def verify_marked_curvatures():
    """A negative radial fold with positive residual at all three marked projections."""
    from hard_sector_sos import BASE
    from six_tangencies import classify
    p = tuple(map(sp.Rational,BASE))
    kernel = sp.Matrix([-sp.Rational(23,10),-1,1,2])
    assert classify(p,kernel)==(2,False,-1,1,-1,1)
    w,M = matrices(p)
    other,N = matrices(p[::-1])
    H,_ = projection_data(M,kernel)
    K,_ = projection_data(N,kernel.applyfunc(lambda z:1/z))
    left,right,delta = gram_invariants(w,other,H,K)
    for perm in ((0,1,2,3),(0,2,1,3),(0,3,1,2)):
        indicator = sp.Matrix([int(i in perm[:2]) for i in range(4)])
        xi = (indicator.T*(M-H)*indicator)[0]/4
        l = [left[i] for i in perm]
        f = sp.Poly(resultant_at(x,l,[right[i] for i in perm],delta.extract(perm,perm))[0],x)
        assert f.degree()==6 and f.gcd(f.diff()).degree()==1
        q = f.exquo(sp.Poly((x-xi)**2,x))
        T = sp.Poly(4*l[0]*l[1]-(x-l[0]-l[1])**2,x)
        assert q.eval(xi)>0 and closed_count(q,T)==(4,0,0,2)
    print("Three marked residual values positive at one negative-radial contact; all three closed counts are 2.")


def verify():
    window = sp.Poly(1-x*x,x)
    for expr, expected in (
        ((x-2)*(x-3)*(x-4)*(x-5), (4,-4,0,0)),
        ((x-1)*(x-2)*(x*x+1), (2,-1,1,1)),
        ((x-1)*(x+1)*(x*x+1), (2,0,2,2)),
        ((x-1)**2*(x+1)*(2*x-1), (3,1,2,3)),
        ((x*x+1)*(x*x+2), (0,0,0,0)),
    ):
        q = sp.Poly(expr,x)
        assert closed_count(q,window)==expected
        assert q.sqf_part().count_roots(-1,1) == expected[-1]
    for label, p, kernel in points():
        if label == "paired":
            continue
        w,M = matrices(p)
        other,N = matrices(p[::-1])
        heights,xi = projection_data(M,kernel)
        dual,_ = projection_data(N,kernel.applyfunc(lambda z:1/z))
        left,right,delta = gram_invariants(w,other,heights,dual)
        f = sp.Poly(resultant_at(x,left,right,delta)[0],x,domain=sp.QQ)
        q = f.exquo(sp.Poly((x-xi)**2,x))
        T = sp.Poly(4*left[0]*left[1]-(x-left[0]-left[1])**2,x)
        sig1,sigT,e,count = closed_count(q,T)
        intervals = sp.polys.polytools.intervals([q.as_expr(),T.as_expr()],strict=True)
        isolated = sum(1 for (lo,hi),ids in intervals if 0 in ids and
                       (1 in ids or T.eval((lo+hi)/2)>0))
        assert isolated==count and closed_count(f,T)[-1]==count+1
        print(label,"residual signatures/endpoints/count",sig1,sigT,e,count)
    U = FOLD_U[:,[0,2,1,3]]
    table = U.multiply_elementwise(U.conjugate()).applyfunc(sp.expand)
    result = fold_test(table)
    assert result["xi"] == sp.Rational(903268,13286025)
    assert not result["reentry"] and result["residual_roots"]>0
    print("Ordinary rational table, physical residual roots =", result["residual_roots"],
          "radial sign =", sp.sign(result["radial"]))
    verify_marked_curvatures()


if __name__ == "__main__":
    verify()
