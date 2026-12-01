"""Six prescribed non-real Gram tangencies. All membership and sign tests are rational."""
from itertools import combinations

import sympy as sp

Q = sp.Rational
x, t = sp.symbols('x t')
edges = tuple(combinations(range(4),2))
e = sp.Matrix([1,1,0,0])


def matrices(p):
    weights = sp.zeros(4)
    for (i,j),v in zip(edges,p):
        weights[i,j] = weights[j,i] = v
    masses = weights*sp.ones(4,1)
    return masses, masses*masses.T-2*weights


def energy(p,r):
    return sum(v*(r[i]-r[j])**2 for (i,j),v in zip(edges,p))/4


def affine_factor(p,r):
    s = r.applyfunc(lambda z: 1/z)
    return energy(p,r)-sp.prod(r)*energy(p[::-1],s)


def points():
    base = tuple(Q(n,100) for n in (14,16,18,17,19,16))
    r = sp.Matrix([1,2,3,5])
    def shifted(p,h):
        return (p[0],p[1],p[2]+h,p[3]-h,p[4],p[5])
    F = affine_factor(base,r)
    h0 = -F/(affine_factor(shifted(base,1),r)-F)
    for label, offset in [('H-',-Q(1,100)),('H0',0),('H+',Q(1,100))]:
        yield label, shifted(base,h0+offset),r
    yield 'paired',base,sp.Matrix([1,-1,2,-2])
    # Rounded from the already established B_* exit; impose exact weight sum one.
    anchor = tuple(Q(n,100000) for n in (30529,27827,7171,1394,16272,16807))
    z = sp.Matrix([-9391,137753,-103640,100000])/100000
    yield 'exit-1',anchor,z
    yield 'exit-2',shifted(anchor,Q(1,1000)),z


def resultant_at(axis,left,right,delta):
    def coefficients(v,z,shift):
        rem = (v[3]-sum(v[:3]))/2-z
        diag = v[0]+v[1]+2*z
        lin = 2*(z+v[0])*rem
        const = v[0]*v[1]*v[2]-v[0]*rem**2-v[2]*z**2
        return -diag,lin-2*diag*shift,const+lin*shift-diag*shift**2
    pair = (axis-left[0]-left[1])/2
    a,b,c = coefficients(left,pair,0)
    d,h,j = coefficients(right,pair+delta[0,1],delta[0,2])
    return (a*j-c*d)**2-(a*h-b*d)*(b*j-c*h), b*d-a*h


def count_interval_roots(q,T):
    assert q.gcd(T).degree()==0
    brackets = sp.polys.polytools.intervals([q.as_expr(),T.as_expr()],strict=True)
    return sum(1 for (lo,hi),indices in brackets if 0 in indices and T.eval((lo+hi)/2)>0)


def projection_data(M,r):
    d = M*r
    gap = r.dot(d)
    assert gap>0
    heights = d*d.T/gap
    diagonal = (e.dot(M*e)-e.dot(heights*e))/4
    return heights,diagonal


def gram_invariants(w,v,H,K):
    left = [(w[i]**2-H[i,i])/4 for i in range(4)]
    right = [(v[i]**2-K[i,i])/4 for i in range(4)]
    delta = (w*w.T+H-v*v.T-K)/4
    return left,right,delta


def classify(p,r):
    assert min(p)>0 and sum(p)==1 and len(set(r))==4 and 0 not in r
    A,B,C = (p[i]*p[5-i] for i in range(3))
    assert 4*A*B-(A+B-C)**2>0  # strict Plücker triangle; a non-real two-plane exists
    s = r.applyfunc(lambda z: 1/z)
    w,M = matrices(p)
    v,N = matrices(p[::-1])
    assert v+w == sp.ones(4,1)
    H,xi = projection_data(M,r)
    K,u = projection_data(N,s)
    left,right,delta = gram_invariants(w,v,H,K)
    assert min(left+right)>0
    tri = lambda axis,a,b: 4*axis*a-(axis+a-b)**2
    assert xi>0 and u>0
    assert all(tri(axis,l[i],l[i+1])>0 for axis,l in ((xi,left),(u,right)) for i in (0,2))
    raw,m_at_x = resultant_at(x,left,right,delta)
    f = sp.Poly(raw,x,domain=sp.QQ)
    linear = sp.Poly(x-xi,x)
    assert f.eval(xi)==f.diff().eval(xi)==0
    q = f.exquo(linear**2)
    m = sp.expand(m_at_x).subs(x,xi)
    if f.is_zero:
        return ('identically zero resultant',)
    if f.degree()!=6:
        return ('degree', f.degree(), 'outside sextic hypothesis')
    T = sp.Poly(tri(x,*left[:2]),x)
    count = count_interval_roots(q,T)
    positive = (count==0 and q.eval(xi)>0)
    # An independent derivative of the canonical resultant at fixed xi.
    mid = sp.ones(4,1)/2
    radial = gram_invariants(mid+t*(w-mid),mid+t*(v-mid),H*t*t,K*t*t)
    radial_f,_ = resultant_at(xi,*radial)
    derivative = sp.diff(radial_f,t).subs(t,1)
    d = sp.prod(r)
    F = affine_factor(p,r)
    b = 2*(r[0]-r[1])*(r[2]-r[3])
    # kA-gC has sign of b*F/d on the non-real reciprocal chart.
    second_sign = sp.sign(b*F/d)
    reduced_sign = sp.sign(m)*second_sign
    assert reduced_sign == sp.sign(derivative)
    return count,positive,sp.sign(m),second_sign,sp.sign(derivative),f.gcd(f.diff()).degree()


def verify_positive_endpoints():
    """One ordinary F=0 contact in the region where all three differences are positive."""
    # The regular_loss family at tau=1/64, beta=0, in row order 1,3,2,4.
    p = tuple(Q(i,6144) for i in (887,168,1089,479,2024,1497))
    z = sp.Matrix([8,3,4,1])
    s = z.applyfunc(lambda v: 1/v)
    assert min(p)>0 and sum(p)==1 and affine_factor(p,z)==0
    a,b,c = (p[i]*p[5-i] for i in range(3))
    assert 4*a*b-(a+b-c)**2>0
    w,M = matrices(p)
    v,N = matrices(p[::-1])
    H,xi = projection_data(M,z)
    K,u = projection_data(N,s)
    left,right,delta = gram_invariants(w,v,H,K)
    assert min(left+right)>0
    lam = z.dot(M*z)/(sp.prod(z)*s.dot(N*s))
    assert lam == Q(4173101,2403840)
    difference = lam*(M-H)-(N-K)
    for j in (1,2,3):
        assert difference[0,0]+difference[j,j]+2*difference[0,j]>0

    raw,m = resultant_at(x,left,right,delta)
    f = sp.Poly(raw,x,domain=sp.QQ)
    q = f.exquo(sp.Poly((x-xi)**2,x,domain=sp.QQ))
    assert q.degree()==4 and f.gcd(f.diff()).degree()==1 and m.subs(x,xi)!=0
    inner,outer = Q(1,20),Q(1,16)
    assert xi == Q(752506551,21366277120) and 0<xi<inner<outer
    assert q.eval(xi)>0 and q.eval(inner)<0 and q.eval(outer)>0
    assert q.count_roots(-sp.oo,sp.oo)==2
    for axis,lengths in ((x,left),(x+u-xi,right)):
        for i in (0,2):
            a,b = lengths[i:i+2]
            triangle = sp.Poly(4*a*b-(axis-a-b)**2,x,domain=sp.QQ)
            assert min(triangle.eval(t) for t in (xi,inner,outer))>0
            assert q.gcd(triangle).degree()==0
    print('Verified positive endpoints and two interior sign changes at a regular F=0 contact.')


if __name__ == '__main__':
    expected = {
        'H-': (2,False,-1,-1, 1,1), 'H0': (2,False,-1,0,0,1),
        'H+': (2,False,-1, 1,-1,1), 'paired': (1,False,-1,0,0,3),
        'exit-1': (0,True,-1,-1,1,1), 'exit-2': (0,True,-1,-1,1,1),
    }
    print('point, quartic roots in physical interval, q strictly positive, sign(m), sign(kA-gC), sign(radial), gcd degree')
    for name,weights,kernel in points():
        outcome = classify(weights,kernel)
        assert outcome == expected[name]
        print(name, *outcome,flush=True)
    verify_positive_endpoints()
