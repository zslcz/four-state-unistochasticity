"""Exact Bernstein certificate on the entire physical edge interval of a critical family."""
from dataclasses import dataclass
from fractions import Fraction
from math import comb

import sympy as sp

from general_direction import PAIR_ROWS, WALSH, matrices
from hard_sector_sos import BASE, EDGES, Interval, point


Q = sp.Rational
VLO, VHI, TMAX = Q(9, 5), Q(13, 5), Q(1, 50)
v, t = sp.symbols("v t")
RADIUS = Fraction(1,50000000000)


def bernstein_map(n, lower, upper):
    """Convert powers x^j into degree-n Bernstein coefficients on [lower,upper]."""
    def entry(i, j):
        return sum(Q(comb(j, k)*comb(i, k), comb(n, k)) *
                   lower**(j-k)*(upper-lower)**k for k in range(min(i, j)+1))
    return sp.Matrix(n+1, n+1, entry)


def rectangle_coefficients(poly, a, b, c, d):
    m, n = poly.degree_list()
    coeffs = sp.Matrix(m+1, n+1, lambda i,j: poly.nth(i,j))
    return bernstein_map(m,a,b)*coeffs*bernstein_map(n,c,d).T


def selector_polynomial(weights):
    _, M = matrices(weights)
    _, N = matrices(weights[::-1])
    M, N = PAIR_ROWS*M*PAIR_ROWS.T, PAIR_ROWS*N*PAIR_ROWS.T
    D = 2*v
    r = WALSH*sp.Matrix([-v,-1,1,2])
    s = WALSH*sp.Matrix([-2,-2*v,2*v,v])
    a, b = M*r, N*s
    g, h = r.dot(a), s.dot(b)
    gap = D*g-h
    S = [sp.Poly((D*g+h)*a[i]**2-2*g*b[i]**2-g*gap*M[i,i],v,t,domain=sp.QQ)
         for i in range(3)]
    return (S[0]+S[1]-S[2])**2-4*S[0]*S[1]


@dataclass(frozen=True)
class Enclosure:
    """The center varies on the (v,t) rectangle; error bounds transverse changes."""
    center: Interval
    error: Fraction = Fraction(0)

    def __neg__(self):
        return Enclosure(-self.center,self.error)

    def __add__(self, other):
        other = enclose(other)
        return Enclosure(self.center+other.center,self.error+other.error)

    __radd__ = __add__

    def __sub__(self, other):
        return self + -enclose(other)

    def __rsub__(self, other):
        return enclose(other) + -self

    def __mul__(self, other):
        other = enclose(other)
        n = max(abs(self.center.lo), abs(self.center.hi))
        m = max(abs(other.center.lo), abs(other.center.hi))
        return Enclosure(self.center*other.center,n*other.error+m*self.error+self.error*other.error)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        if exponent != 2:
            raise ValueError("Only squares are used by the certificate.")
        return self*self

    def lower(self):
        return self.center.lo-self.error

    def upper(self):
        return self.center.hi+self.error


def enclose(value):
    return value if isinstance(value,Enclosure) else Enclosure(point(value))


def transverse(radius):
    a,_,c,_,b,_ = BASE
    return [Enclosure(point(value),radius) for value in (a,b,c,0,1,2)]


def edge_data(base, t):
    a,b,c,e,k,h = base
    d = 1-2*a-2*b-c
    p = (a+t+e,a-t-e,c,d,b-t+e,b+t-e)
    w = (2*a+c,a+b+d+2*e,a+b+d-2*e,c+2*b)
    return p,w


def domain_bounds(base):
    a,b,c,e,k,h = base
    d = 1-2*a-2*b-c
    third = c*d
    def triangle(t):
        return 4*third*(a*b+t*t-e*e)-(2*(a+b)*t+2*(b-a)*e)**2-third**2
    T = Fraction(TMAX)
    assert min(k.lower(),(h-k).lower(),triangle(0).lower()) > 0
    assert max(triangle(T).upper(),triangle(-T).upper()) < 0
    for t in (-T,T):
        p,w = edge_data(base,t)
        cov1,cov2 = w[0]*w[1]-p[0],w[2]*w[3]-p[5]
        assert min(item.lower() for item in (*p,cov1,cov2))>0
        for v,sign in ((Fraction(VLO),-1),(Fraction(VHI),1)):
            assert (sign*(v*p[0]-k*h*p[5])).lower()>0
            assert (sign*(k*h*cov1*(v-1)**2-v*(h-k)**2*cov2)).lower()>0


def selector_error(base, vrange, trange):
    v,t = Enclosure(vrange),Enclosure(trange)
    p,w = edge_data(base,t)
    k,h = base[-2:]
    z = (-v,enclose(-1),k,h)
    D = v*k*h
    def walsh(vector):
        return [sum(int(s)*x for s,x in zip(WALSH.row(i),vector)) for i in range(3)]
    r = walsh(z)
    s = walsh((-k*h,-v*k*h,v*h,v*k))
    d = [w[0]+w[j]-1 for j in (1,2,3)]
    diag = [(w[0]+w[j])**2-4*p[j-1] for j in (1,2,3)]
    def projected(vector,sign):
        return [sum((diag[i] if i==j else d[i]*d[j]+sign*d[3-i-j])*vector[j]
                    for j in range(3)) for i in range(3)]
    a,b = projected(r,1),projected(s,-1)
    g = sum(x*y for x,y in zip(r,a))
    gap = D*g-sum(x*y for x,y in zip(s,b))
    S = []
    for j,(i,m) in enumerate(EDGES[:3]):
        u,n = EDGES[5-j]
        left,right = z[i]*z[m],z[u]*z[n]
        linear = left*p[j]-right*p[5-j]
        quad = (right*(z[i]-z[m])**2*(w[i]*w[m]-p[j])
                -left*(z[u]-z[n])**2*(w[u]*w[n]-p[5-j]))
        S.append(-32*g*linear*quad+gap*(g*diag[j]-a[j]**2))
    return (S[0]+S[1]-S[2])**2-4*S[0]*S[1]


def segments(lo,hi,n):
    step = (hi-lo)/n
    return [Interval(lo+i*step,lo+(i+1)*step) for i in range(n)]


def verify_thickening(H):
    base = transverse(RADIUS)
    domain_bounds(base)
    us = segments(Fraction(VLO),Fraction(VHI),8)
    ts = segments(-Fraction(TMAX),Fraction(TMAX),4)
    exact_base = transverse(Fraction(0))
    singleton = selector_error(exact_base,point(Fraction(23,10)),point(Fraction(1,100)))
    exact = H.eval({v:Q(23,10),t:Q(1,100)})
    assert singleton.center.lo == singleton.center.hi == exact and singleton.error==0
    error = max(selector_error(base,u,s).error for u in us for s in ts)
    print("Uniform six-parameter error bound <", Q(sp.ceiling(1000000*Q(error)),1000000),
          "at radius",RADIUS)
    assert error < Fraction(25957,1000000) < Fraction(3,70)


def verify():
    a, _, c, d, b, _ = map(Q, BASE)
    p = (a+t, a-t, c, d, b-t, b+t)
    w, _ = matrices(p)
    assert sum(p) == 1 and min(a-TMAX, b-TMAX, c, d)>0
    P, Qp, R = (p[i]*p[5-i] for i in range(3))
    triangle = 4*P*Qp-(P+Qp-R)**2
    assert sp.expand(triangle-c*d*(4*a*b-c*d)+4*((a+b)**2-c*d)*t**2) == 0
    threshold = c*d*(4*a*b-c*d)/(4*((a+b)**2-c*d))
    assert (a+b)**2 > c*d and threshold == Q(147653010961,389376000000000)
    assert 0 < threshold < TMAX**2

    cov1, cov2 = w[0]*w[1]-p[0], w[2]*w[3]-p[5]
    first = v*p[0]-2*p[5]
    second = 2*cov1*(v-1)**2/v-cov2
    # Each endpoint test is affine in t. Both quantities increase for v>1.
    for end in (-TMAX,TMAX):
        assert min(cov1.subs(t,end),cov2.subs(t,end)) > 0
        for poly in (first,second):
            assert sp.degree(poly,t) <= 1
            assert poly.subs({v:VLO,t:end}) < 0 < poly.subs({v:VHI,t:end})
    H = selector_polynomial(p)
    assert H.degree_list() == (10,4)
    bounds = []
    for j in range(8):
        lo, hi = VLO+j*(VHI-VLO)/8,VLO+(j+1)*(VHI-VLO)/8
        values = rectangle_coefficients(H,lo,hi,-TMAX,TMAX)
        bounds.append(min(values))
    lower = min(bounds)
    print("Physical threshold =", threshold, "bidegree =", H.degree_list())
    print("440 exact rectangle coefficients; minimum =", lower)
    assert lower > Q(1,7)
    verify_thickening(H)


if __name__ == "__main__":
    verify()
