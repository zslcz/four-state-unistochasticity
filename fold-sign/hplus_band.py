"""Exact coefficient certificates for every regular weight in the H-, H0, H+ family."""
from itertools import product
from math import comb

import sympy as sp

from pair_factors import linear_factors
from six_tangencies import affine_factor, matrices

Q = sp.Rational
U,V,THETA = sp.symbols("u v theta")
LOWER = Q(1,400)
UPPER = Q(479,182000)
Z = sp.Matrix([1,2,3,5])
W_PLUS = sp.Matrix([4861,4057,3966,5316])/9100


def bernstein(polynomial):
    """Normalized coefficients on the unit cube, in tensor lexicographic order."""
    degrees = polynomial.degree_list()
    terms = polynomial.terms()
    coefficients = []
    for index in product(*(range(n+1) for n in degrees)):
        coefficient = sum(value*sp.prod(Q(comb(j,i),comb(n,i))
                                        for i,j,n in zip(powers,index,degrees))
                          for powers,value in terms if all(i<=j for i,j in zip(powers,index)))
        coefficients.append(coefficient)
    return coefficients


def positive(expression,*variables):
    assert min(bernstein(sp.Poly(expression,*variables)))>0


def masses(theta):
    return W_PLUS+sp.Matrix([1,-1,-1,1])*(theta-1)/50


def bloch_block(diagonal,d,sign):
    return sp.Matrix(3,3,lambda i,j: diagonal[i] if i==j else d[i]*d[j]+sign*d[3-i-j])


def comparison_polynomial():
    w = masses(THETA)
    E = Q(9,20)+Q(3,10)*U
    R = LOWER+(UPPER-LOWER)*V
    diagonal = [E,w.dot(w)-E-R,R]
    d = [w[0]+w[j]-1 for j in (1,2,3)]
    walsh = sp.Matrix([[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])
    r = walsh*Z
    s = 30*walsh*Z.applyfunc(lambda value: 1/value)
    a = bloch_block(diagonal,d,1)*r
    b = bloch_block(diagonal,d,-1)*s
    g,h = r.dot(a),s.dot(b)
    gap = sp.expand(30*g-h)
    assert r==sp.Matrix([-5,-3,1]) and s==sp.Matrix([29,19,11])
    assert gap==Q(12065999,227500)+Q(50611,625)*THETA-Q(91,625)*THETA**2
    positive(gap,THETA)

    direction = (10,-11,1)
    assert sum(direction)==0 and sp.prod(direction)==-110
    assert sum(value**2*di for value,di in zip(r,direction))==152
    assert r[1]**2-r[2]**2==8
    weighted = [(30*g+h)*ai**2-2*g*bi**2-g*gap*di
                for ai,bi,di in zip(a,b,diagonal)]
    return sp.Poly(-sum(weighted[i]*direction[(i+1)%3]*direction[(i+2)%3]
                        for i in range(3)),U,V,THETA)


def verify_family():
    w = masses(THETA)
    # Complementary weights at fixed row masses have differences d and sum one.
    d = [w[0]+w[j]-1 for j in (1,2,3)]
    m,n = sp.symbols("m n")
    first = [(total+diff)/2 for total,diff in zip((m,n,1-m-n),d)]
    weights = first+list(reversed([weight-diff for weight,diff in zip(first,d)]))
    assert sp.expand(affine_factor(weights,Z)-Q(1001,12000)*(2*THETA-1))==0
    pair_rows = sp.Matrix([[1,1,0,0],[1,0,1,0],[1,0,0,1]])
    diagonal = [(1+diff)**2-4*weight for diff,weight in zip(d,first)]
    for order,sign in ((weights,1),(weights[::-1],-1)):
        _,gram = matrices(order)
        discrepancy = pair_rows*gram*pair_rows.T-bloch_block(diagonal,d,sign)
        assert discrepancy.applyfunc(sp.expand)==sp.zeros(3)
    for j in (1,2):
        first,second = linear_factors(w,Z,j,U)
        positive(-first,U,THETA)
        positive(second,U,THETA)
    first,second = linear_factors(w,Z,3,U)
    positive(first,U,THETA)
    assert sp.expand(second-Q(91,6)*(U-UPPER))==0

    # Physical range of E1 when the short diagonal R lies in the remaining band.
    R = LOWER+(UPPER-LOWER)*V
    assert sp.expand(w[0]-w[3])==-Q(1,20) and sp.expand(w[1]-w[2])==Q(1,100)
    twice_R_center = 2*R*(w[0]**2+w[1]**2)-(R+w[0]**2-w[3]**2)*(R+w[1]**2-w[2]**2)
    positive(twice_R_center-2*R*Q(23,40),V,THETA)
    positive(2*R*Q(5,8)-twice_R_center,V,THETA)
    assert (UPPER-LOWER)/(4*UPPER)==Q(6,479)<Q(1,64)
    assert Q(23,40)-Q(1,8)==Q(9,20) and Q(5,8)+Q(1,8)==Q(3,4)

    polynomial = comparison_polynomial()
    coefficients = bernstein(polynomial)
    assert polynomial.degree_list()==(3,3,5) and len(coefficients)==96
    assert max(coefficients)<-255
    print("Three axis signs and the physical band enclosure verified for all theta in [0,1].")
    print("Comparison direction (10,-11,1), degrees",polynomial.degree_list(),
          "and exact upper bound",max(coefficients),"< -255.")


if __name__=="__main__":
    verify_family()
