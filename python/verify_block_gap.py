"""Exact checks for the block-interval invariant and its two obstructions."""
from itertools import combinations, permutations
from math import isqrt

import sympy as sp

from search_full_dimension import exact_member
from verify_radial_sections import J, STAR, W, identities, reduced_count, t, x


def sqrt_bounds(q, scale=10**12):
    q = sp.Rational(q)
    k = isqrt(int(q.p)*scale**2 // int(q.q))
    lo = sp.Rational(k, scale)
    return lo, lo if lo**2 == q else sp.Rational(k+1, scale)


def partition(k):
    return (0,k), tuple(j for j in range(1,4) if j != k)


def gap_bounds(B):
    """Rational lower/upper enclosure of min_part(min upper - max lower)."""
    lower = []
    upper = []
    for i in (1,2,3):
        for j in (1,2,3):
            lows, highs = [], []
            for rows in partition(i):
                for cols in partition(j):
                    a,b,c,d = B.extract(rows, cols)
                    center = (a+c-b-d)**2 + 4*(a*b+c*d)
                    l,r = sqrt_bounds(a*b*c*d)
                    lows.append((center-8*r,center-8*l))
                    highs.append((center+8*l,center+8*r))
            lower.append(min(lo for lo,_ in highs)-max(hi for _,hi in lows))
            upper.append(min(hi for _,hi in highs)-max(lo for lo,_ in lows))
    return min(lower), min(upper)


def bracelet_lower_bound(B):
    slacks = []
    for A in (B,B.T):
        for i,j in combinations(range(4),2):
            lengths = [sqrt_bounds(A[i,k]*A[j,k]) for k in range(4)]
            slacks.append(sum(l for l,_ in lengths)-2*max(h for _,h in lengths))
    return min(slacks)


def walsh_sign(B):
    M = W.T*B*W
    return max(sp.prod(M[i,p[i]] for i in range(3)) for p in permutations(range(3)))


def verify_margins():
    E = sp.Matrix([[5,25,13,13],[29,1,5,21],[21,17,1,17],[1,13,37,5]])/56
    outer = J + sp.Rational(107,100)*(STAR-J)
    assert walsh_sign(E)==sp.Rational(9,686) and walsh_sign(outer)>0
    assert bracelet_lower_bound(E)>sp.Rational(1,100)
    assert bracelet_lower_bound(outer)>sp.Rational(4,100)
    for B,lo,hi in ((E,-25,-24),(outer,30,31)):
        l,h=gap_bounds(B)
        assert sp.Rational(lo,1000)<l<=h<sp.Rational(hi,1000)
    assert not exact_member(E)
    assert reduced_count(outer)[0]==0
    assert gap_bounds(J)==(1,1)
    for s in [sp.S.Zero,sp.Rational(1,2),sp.S.One]:
        assert gap_bounds(J+s*(sp.eye(4)-J))==((1-s)**2,)*2
    print("G(E) in (-25/1000,-24/1000), P=9/686, bracelet slacks >1/100.")
    print("G(B*(1.07)) in (30/1000,31/1000), P>0, bracelet slacks >4/100, physical root count 0.")

    # Rational z values, one for each of three column partitions and their transposes.
    seeds = [(425802,1750975),(5109102,2315227),(4490188,5948878),
             (417891,5097235),(1746401,2306698),(7837067,2585559)]
    M=W.T*outer*W
    for index,(p,q) in enumerate(seeds):
        A = M if index<3 else M.T
        d,v,w = [A.col((index+k)%3) for k in range(3)]
        z = sp.diag(p,q,10**7-p-q)/10**7
        Z = sp.Matrix([[0,d[2],d[1]],[d[2],0,d[0]],[d[1],d[0],0]])
        for sign in (-1,1):
            f = v+sign*w
            H = z+d*d.T+sign*Z-f*f.T-sp.eye(3)/2000
            assert all(H[:k,:k].det()>0 for k in (1,2,3))
    print("At radius 1.07 all six Gram relaxations have a common strict witness per partition, with eigenvalue margin >1/2000.")


def verify_conjugates():
    B=J+t*(STAR-J)
    raw,tests,_=identities(B)
    f=sp.Poly(raw,x,domain=sp.QQ[t]).exquo(sp.Poly(256*x**2*tests[1]**2,x,domain=sp.QQ[t]))
    disc=f.primitive()[1].discriminant()
    [(p,mult)] = [(sp.Poly(p,t),m) for p,m in sp.factor_list(disc,t)[1] if sp.degree(p,t)==22]
    assert mult==1 and p.is_irreducible
    brackets = [(sp.Rational('1.0507153689'),sp.Rational('1.0507153690')),
                (sp.Rational('1.0615389455'),sp.Rational('1.0615389456'))]
    assert p.count_roots(0,sp.Rational(441,409))==2
    assert all(p.count_roots(l,r)==1 and p.eval(l)*p.eval(r)<0 for l,r in brackets)
    counts = [reduced_count(J+sp.Rational(a)*(STAR-J))[0]
              for a in ('1.05060','1.05080','1.06150','1.06160')]
    assert counts == [4,2,2,0]
    print("One irreducible rational factor of degree 22, multiplicity 1, contains both the internal fold and the terminal fold.")


def verify_same_square():
    v,w = sp.Matrix([1,1,1]),sp.Matrix([1,1,-2])
    D = W*v*w.T*W.T
    eps = sp.Rational(1,2048)
    positive, negative = J-eps*D,J+eps*D
    assert min(positive)>0 and min(negative)>0
    assert positive**2==negative**2==J
    assert positive.T*positive==negative.T*negative and positive*positive.T==negative*negative.T
    assert positive.charpoly().all_coeffs()==negative.charpoly().all_coeffs()
    assert walsh_sign(positive)>0>walsh_sign(negative)
    assert exact_member(positive) and not exact_member(negative)
    print("Two strictly positive rational tables with B^2=J and identical left/right Grams have opposite unistochasticity.")


def verify_symmetric_exit():
    eps = sp.Symbol("epsilon", positive=True)
    m,e = t*eps,-t
    b,d = (1-m-2*e)/4,(1-m+2*e)/4
    assert sp.expand(4*d-(b+3*d)**2-t*(eps-t*(1+eps)**2))==0
    a = 2*sp.sqrt(2)
    O = sp.Matrix([[-1,a,a,a],[a,-3,2,2],[a,2,-3,2],[a,2,2,-3]])/5
    assert O.T*O==sp.eye(4)
    B = O.multiply_elementwise(O)
    expected = sp.ones(3)*(-sp.Rational(4,25))+sp.eye(3)/5
    assert W.T*B*W==expected and gap_bounds(B)==(sp.Rational(256,625),)*2
    print("The symmetric exit has exact G=256/625; the family factors as t*(epsilon-t*(1+epsilon)^2).")


if __name__ == "__main__":
    verify_margins()
    verify_conjugates()
    verify_same_square()
    verify_symmetric_exit()
