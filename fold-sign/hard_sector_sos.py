"""Exact strict-minor and interval Bernstein certificates in the reciprocal hard sector."""
from fractions import Fraction
from pathlib import Path
import sys

import sympy as sp

from general_direction import (
    PAIR_ROWS, WALSH, gram_invariants, hard_sector_forms, hermite_minors, matrices, phase_sextic,
)
from hplus_band import bernstein as exact_bernstein
from six_tangencies import affine_factor, classify

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))
from certify_open_set import Interval, add, bernstein, mul, point, scale, sq, sub


BASE = tuple(Fraction(n, 3120000) for n in (347281,347281,959038,615838,425281,425281))
LO = Fraction(99,50)
HI = Fraction(49,20)
RADIUS = Fraction(1,20000000)
EDGES = ((0,1),(0,2),(0,3),(1,2),(1,3),(2,3))
PAIRS = ((1,2),(2,0),(0,1))


def polynomial_sum(terms):
    total = [point(0)]
    for term in terms:
        total = add(total,term)
    return total


def spread(center, radius):
    return Interval(center-radius,center+radius)


def edge_box(radius):
    p = [spread(value,radius) for value in BASE[:5]]
    p.append(point(1) + -sum(p,point(0)))
    w = [sum((p[i] for i,edge in enumerate(EDGES) if row in edge),point(0)) for row in range(4)]
    return p,w


def selector_box(lo, hi, radius):
    """Enclose the ten-degree selector discriminant on v in [lo,hi] and seven intervals."""
    p,w = edge_box(radius)
    d = [w[0]+w[j]+point(-1) for j in (1,2,3)]
    e = [(w[0]+w[j])*(w[0]+w[j])+point(-4)*p[j-1] for j in (1,2,3)]
    z = [[point(-lo),point(lo-hi)], [point(-1)],
         [spread(Fraction(1),radius)], [spread(Fraction(2),radius)]]

    def product(polys):
        result = [point(1)]
        for entry in polys:
            result = mul(result,entry)
        return result

    def walsh(cols):
        return [polynomial_sum(scale(col, int(WALSH[i,j])) for j,col in enumerate(cols))
                for i in range(3)]

    def projected(r, sign):
        return [polynomial_sum(mul([e[i] if i==j else d[i]*d[j]+point(sign)*d[3-i-j]],r[j])
                               for j in range(3)) for i in range(3)]

    r = walsh(z)
    s = walsh([product(z[:i]+z[i+1:]) for i in range(4)])
    a, b = projected(r,1), projected(s,-1)
    g = polynomial_sum(mul(ri,ai) for ri,ai in zip(r,a))
    h = polynomial_sum(mul(si,bi) for si,bi in zip(s,b))
    gap = sub(mul(product(z),g),h)
    selector = []
    for j, (i,k) in enumerate(EDGES[:3]):
        m,n = EDGES[5-j]
        zij, zmn = mul(z[i],z[k]),mul(z[m],z[n])
        first = sub(mul(zij,[p[j]]),mul(zmn,[p[5-j]]))
        cov1, cov2 = w[i]*w[k]+-p[j], w[m]*w[n]+-p[5-j]
        second = sub(product((zmn,sq(sub(z[i],z[k])),[cov1])),
                     product((zij,sq(sub(z[m],z[n])),[cov2])))
        hard_gap = scale(mul(first,second),-16)
        x_minor = sub(mul(g,[e[j]]),sq(a[j]))
        selector.append(add(scale(mul(g,hard_gap),2),mul(gap,x_minor)))
    disc = sub(sq(sub(add(selector[0],selector[1]),selector[2])),
               scale(mul(selector[0],selector[1]),4))
    return bernstein(disc)


def pencil(weights, kernel):
    z = sp.Matrix(kernel)
    _, first = matrices(weights)
    _, second = matrices(weights[::-1])
    first,second = (PAIR_ROWS*block*PAIR_ROWS.T for block in (first,second))
    prod = sp.prod(z)
    r,s = WALSH*z,WALSH*z.applyfunc(lambda entry:prod/entry)
    a,b = first*r,second*s
    g,h = r.dot(a),s.dot(b)
    lam = prod*g/h
    X,Y = first-a*a.T/g,second-b*b.T/h
    large = (Y-X).diagonal().T/(lam-1)
    small = large-X.diagonal().T
    slopes = X.adjugate().diagonal().T
    sizes = [large[i]*small[i] for i in range(3)]
    centers = [slopes[k]+large[i]*small[j]+large[j]*small[i] for k,(i,j) in enumerate(PAIRS)]
    assert min(large)>0 and min(small)>0
    return sizes,centers


def two_vector_bound(sizes, centers, upper, lower, u, v):
    i,j = PAIRS[upper]
    m,n = PAIRS[lower]
    return centers[upper]-centers[lower]+sizes[i]/u+u*sizes[j]+sizes[m]/v+v*sizes[n]


def axial_interval(weights, z3, z4):
    """Exact common interval in v>max(1,|z3|,|z4|) for the three negative gaps."""
    p = tuple(map(sp.Rational,weights))
    z3,z4 = sp.Rational(z3),sp.Rational(z4)
    if len(p)!=6 or min(p)<=0 or sum(p)!=1:
        raise ValueError("Expected six positive normalized edge weights.")
    a,b,c = (p[i]*p[5-i] for i in range(3))
    if 4*a*b <= (a+b-c)**2:
        raise ValueError("Expected a strict Plücker triangle.")
    if z3*z4<=0 or len({sp.Integer(1),z3,z4})!=3:
        raise ValueError("Expected distinct 1, z3, z4 with z3*z4 positive.")
    w,_ = matrices(p)
    fixed = (None,sp.Integer(1),z3,z4)
    lower,upper = max(map(abs,fixed[1:])),sp.oo
    for i,(_,j) in enumerate(EDGES[:3]):
        k,h = EDGES[5-i]
        mag,other_prod = abs(fixed[j]),abs(fixed[k]*fixed[h])
        cov1,cov2 = w[0]*w[j]-p[i],w[k]*w[h]-p[5-i]
        assert min(cov1,cov2)>0
        first = other_prod*p[5-i]/(mag*p[i])
        threshold = 2*fixed[j]+mag*(fixed[k]-fixed[h])**2*cov2/(other_prod*cov1)
        second = mag if threshold<=2*mag else (threshold+sp.sqrt(threshold**2-4*mag**2))/2
        lower = max(lower,min(first,second))
        upper = min(upper,max(first,second))
    return lower,upper


def verify_pencils():
    Q = sp.Rational
    weights = tuple(map(Q,BASE))
    for z,upper,lower,u,v in (
        ([1,2,3,5],1,2,Q(1,2048),Q(3,4)),
        ([-Q(1999,1000),-1,1,2],2,0,Q(1,10),Q(7,20)),
    ):
        hard_sector_forms(weights,z)
        sizes,centers = pencil(weights,z)
        assert two_vector_bound(sizes,centers,upper,lower,u,v)<0
    z = [-Q(23,10),-1,1,2]
    _,_,_,_,_,_,_,coefficients = hard_sector_forms(weights,z)
    sizes,centers = pencil(weights,z)
    assert all(4*sizes[i]*sizes[j]>(centers[k]-1)**2 for k,(i,j) in enumerate(PAIRS))
    i,_,threshold = gram_invariants(coefficients)
    assert threshold>0 and 16*coefficients[0]**2*i<threshold**2
    count,positive,_,_,radial,gcd_degree = classify(weights,sp.Matrix(z))
    assert count>0 and not positive and radial==-1 and gcd_degree==1
    assert min(hermite_minors(phase_sextic(weights,z)))>0
    print("Two rational dual certificates and a common strict two-minor test at t=1 verified.")


def verify_center():
    """Check the physical restriction and the selector directly, independently of interval arithmetic."""
    Q = sp.Rational
    v = sp.symbols("v")
    z = sp.Matrix([-v,-1,1,2])
    weights = tuple(map(Q,BASE))
    _,m = matrices(weights)
    _,n = matrices(weights[::-1])
    m,n = PAIR_ROWS*m*PAIR_ROWS.T,PAIR_ROWS*n*PAIR_ROWS.T
    D = sp.prod(z)
    r,s = WALSH*z,WALSH*z.applyfunc(lambda value:sp.cancel(D/value))
    a,b = m*r,n*s
    g,h = r.dot(a),s.dot(b)
    gap = D*g-h
    assert sp.factor(affine_factor(weights,z)-(v-2)*(53*v**2-137*v+47)/(400*v))==0
    hard_gap = D*a[0]**2-b[0]**2-gap*m[0,0]
    first = 347281*v-850562
    second = 777142*v**2-1934275*v+777142
    assert sp.expand(608400000000*hard_gap+first*second)==0
    assert first.subs(v,Q(HI))>0 and second.subs(v,Q(HI))>0 and sp.diff(second,v).subs(v,Q(HI))>0
    assert first.subs(v,Q(LO))<0 and max(second.subs(v,q) for q in (1,Q(LO)))<0
    p = [(D*g+h)*a[j]**2-2*g*b[j]**2-g*gap*m[j,j] for j in range(3)]
    polynomial = sp.Poly((p[0]+p[1]-p[2])**2-4*p[0]*p[1],v)
    assert polynomial.degree()==10 and polynomial.count_roots(Q(LO),Q(HI))==0
    assert polynomial.eval(2)>0
    assert axial_interval(weights,-1,-2)==(2,Q(850562,347281))
    # Compare all coefficients from the two constructions before widening the seven inputs.
    u = sp.symbols("u")
    scaled = sp.Poly(polynomial.as_expr().subs(v,Q(LO)+(Q(HI)-Q(LO))*u),u)
    boxes = selector_box(LO,HI,Fraction(0))
    expected = exact_bernstein(scaled)
    assert len(boxes)==len(expected)==11
    assert all(box.lo==box.hi==value for box,value in zip(boxes,expected))
    print("The entire centered hard fibre v>1 lies in (99/50,49/20) and has positive selector discriminant.")


def verify_tube():
    p,w = edge_box(RADIUS)
    assert min(x.lo for x in p)>0
    a,b,c = (p[i]*p[5-i] for i in range(3))
    d = a+b+-c
    assert (point(4)*a*b+-(d*d)).lo>0
    k,h = spread(Fraction(1),RADIUS),spread(Fraction(2),RADIUS)
    cov1,cov2 = w[0]*w[1]+-p[0],w[2]*w[3]+-p[5]
    assert min(k.lo,(h+-k).lo,cov1.lo,cov2.lo)>0
    for endpoint, expected in ((LO,-1),(HI,1)):
        v = point(endpoint)
        linear = v*p[0]+-(k*h*p[5])
        quadratic = k*h*cov1*point((endpoint-1)**2)+-(v*cov2*(h+-k)*(h+-k))
        assert min((point(expected)*f).lo for f in (linear,quadratic))>0
    for j in range(8):
        lo,hi = LO+j*(HI-LO)/8, LO+(j+1)*(HI-LO)/8
        coefficients = selector_box(lo,hi,RADIUS)
        assert len(coefficients)==11
        assert min(v.lo for v in coefficients)>Fraction(1,10)
    # The intersection with the ordinary hard sector has nonempty interior.
    center = tuple(map(sp.Rational,BASE))
    assert classify(center,sp.Matrix([-sp.Rational(23,10),-1,1,2]))==(2,False,-1,1,-1,1)
    print("Seven transverse radii 1/20000000. All v>1 in the hard tube covered by 88 rational Bernstein bounds > 1/10.")


def verify_square_discriminant():
    """Check the value and the first variation of the quartic discriminant at a square."""
    coeffs = sp.symbols("c0:5")
    u,v,w = sp.symbols("u v w")
    at_square = dict(zip(coeffs,(u*u,2*u*v,v*v+2*u*w,2*v*w,w*w)))
    i,j,t = gram_invariants(coeffs)
    h = v*v-4*u*w
    for expression,target in ((i,h**2),(j,-2*h**3),(t,4*u*u*h)):
        assert sp.expand(expression.subs(at_square)-target)==0
    for coeff in coeffs:
        assert sp.expand((sp.diff(j,coeff)+3*h*sp.diff(i,coeff)).subs(at_square))==0


def fibre_polynomials(weights, fixed_kernel):
    """Specialize the angular coefficients and the five tests on a rational fibre."""
    v,x = sp.symbols("v x")
    z = sp.Matrix([v,*fixed_kernel])
    D = sp.prod(z)
    r,s = WALSH*z,WALSH*z.applyfunc(lambda value:sp.cancel(D/value))
    masses,M = matrices(weights)
    _,N = matrices(weights[::-1])
    M,N = PAIR_ROWS*M*PAIR_ROWS.T,PAIR_ROWS*N*PAIR_ROWS.T
    a,b = M*r,N*s
    g,h = r.dot(a),s.dot(b)
    gap = sp.Poly(D*g-h,v,domain=sp.QQ)
    direction = (1,x,-1-x)
    terms = [direction[i]*direction[j] for i,j in PAIRS]
    A = sum((g*M[j,j]-a[j]**2)*terms[j] for j in range(3))
    B = sum((h*N[j,j]-b[j]**2)*terms[j] for j in range(3))
    ell = sum(r[j]**2*direction[j] for j in range(3))
    angular = (h*A-g*B)*(D*A-B)+gap.as_expr()**2*M.det()*ell*sp.prod(direction)
    quartic = sp.Poly(angular,x,domain=sp.QQ[v])
    coeffs = [sp.Poly(quartic.nth(i),v,domain=sp.QQ) for i in range(4,-1,-1)]
    i,j,threshold = gram_invariants(coeffs)
    reduced_z = (16*coeffs[0]**2*i-threshold**2).exquo(gap**2)
    reduced_disc = (4*i**3-j**2).exquo(gap**4)
    radial = sum(D*w*zi**2-(1-w)*sp.cancel(D/zi)**2 for w,zi in zip(masses,z))
    return coeffs,gap,sp.Poly(radial,v,domain=sp.QQ),reduced_disc,threshold,reduced_z


def fibre_degrees(weights, fixed_kernel):
    coeffs,_,_,reduced_disc,threshold,reduced_z = fibre_polynomials(weights,fixed_kernel)
    return max(c.degree() for c in coeffs),threshold.degree(),reduced_z.degree(),reduced_disc.degree()


if __name__=="__main__":
    verify_pencils()
    verify_center()
    verify_tube()
    verify_square_discriminant()
    assert fibre_degrees(tuple(map(sp.Rational,BASE)),(1,-1,-2))==(7,14,22,30)
    print("Fibre degrees 7, 14, 22, 30 verified after exact polynomial division.")
