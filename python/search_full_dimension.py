"""Full-dimensional rational Cayley ray search and exact one-variable verifier."""
import argparse
from itertools import combinations

import numpy as np
import sympy as sp


WALSH = np.array([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]])
MIX = (1/4096,1/128,1/32,1/8,1/4,1/2,3/4,7/8,31/32,127/128,4095/4096)


def cayley_data(rng, index):
    a = rng.integers(-6,7,(4,4))
    b = rng.integers(-6,7,(4,4))
    # All three ensembles have access to arbitrary perturbations in 16 directions.
    # The last ensemble concentrates near a real orthogonal matrix.
    real_weight = 1 if index%3 != 2 else 1/64
    h = real_weight*(a+a.T) + 1j*(b-b.T)
    scale = (8,48,10)[index%3]
    return h, scale, index%3 == 1


def endpoint(data, exact=False):
    h, scale, walsh = data
    if exact:
        H = sp.Matrix([[sp.Rational(float(v.real))+sp.I*sp.Rational(float(v.imag))
                        for v in row] for row in h])
        U = (scale*sp.eye(4)-sp.I*H).inv()*(scale*sp.eye(4)+sp.I*H)
        if walsh:
            U = U*sp.Matrix(WALSH)/2
        U = U.applyfunc(sp.expand_complex)
        return U, U.multiply_elementwise(U.conjugate()).applyfunc(sp.simplify)
    I = scale*np.eye(4)
    u = np.linalg.solve(I-1j*h,I+1j*h)
    if walsh:
        u = u@WALSH/2
    return abs(u)**2


def crossing_batch(tables, nodes=49):
    """Strict opposite-sign witnesses, with roundoff margin; false is inconclusive."""
    a,b,c,d = tables.transpose(2,1,0)
    left,right = a*b,c*d
    def delta(i,j):
        return (a[i]*a[j]+b[i]*b[j]-c[i]*c[j]-d[i]*d[j])/2
    offset = right[0]+right[1]-left[0]-left[1]+2*delta(0,1)
    def bounds(l):
        r,s,u,v = np.sqrt(l)
        return np.maximum((r-s)**2,(u-v)**2),np.minimum((r+s)**2,(u+v)**2)
    lo,hi = bounds(left)
    ll,hh = bounds(right)
    lo,hi = np.maximum(lo,ll-offset),np.minimum(hi,hh-offset)
    # Strict interior nodes never divide by a zero-length diagonal.
    grid = (1-np.cos(np.arange(1,nodes+1)*np.pi/(nodes+1)))/2
    x = lo[:,None]+(hi-lo)[:,None]*grid
    def branches(l,x):
        r,s,u,v = l[:,:,None]
        n,m = x+r-s,x+u-v
        with np.errstate(divide="ignore",invalid="ignore"):
            spread = np.sqrt(np.maximum(0,4*x*r-n*n)*np.maximum(0,4*x*u-m*m))
            return [(-n*m+sign*spread)/(4*x) for sign in (-1,1)]
    left_b = branches(left,x)
    right_b = branches(right,x+offset[:,None])
    seen = np.zeros(len(tables),dtype=bool)
    for l in left_b:
        for r in right_b:
            diff = l-r+delta(0,2)[:,None]
            seen |= (diff.min(axis=1)<-5e-13)&(diff.max(axis=1)>5e-13)
    return seen & (hi>lo)


def feasible_signs(variable, equations, strict, weak):
    """Decide one rational polynomial system, including common roots and open cells."""
    poly = lambda expr: sp.Poly(expr, variable, domain=sp.QQ)
    equations = [p for expr in equations if not (p := poly(expr)).is_zero]
    system = []
    if equations:
        common = equations[0]
        for p in equations[1:]:
            common = common.gcd(p)
        if common.degree() == 0:
            return False
        system.append((common.sqf_part(), "zero"))
    for group, sense in ((strict, "positive"), (weak, "nonnegative")):
        for expr in group:
            p = poly(expr)
            if p.degree() <= 0:
                if p.TC() < 0 or (p.is_zero and sense == "positive"):
                    return False
            else:
                system.append((p, sense))
    if not system:
        return True
    roots = sp.polys.polytools.intervals([p for p,_ in system], strict=True)

    def accepts(sample, vanishing):
        for i, (p,sense) in enumerate(system):
            if sense == "zero":
                if i not in vanishing:
                    return False
            elif i in vanishing:
                if sense == "positive":
                    return False
            elif p.eval(sample) <= 0:
                return False
        return True

    if any(accepts((lo+hi)/2, which) for (lo,hi),which in roots):
        return True
    if equations:
        return False
    if not roots:
        return accepts(sp.S.Zero, {})
    samples = [roots[0][0][0]-1, roots[-1][0][1]+1]
    samples.extend((a[0][1]+b[0][0])/2 for a,b in zip(roots,roots[1:]))
    return any(accepts(sample,{}) for sample in samples)


def exact_member(B):
    """Decide membership for every rational 4x4 table, including zero diagonals."""
    B=sp.Matrix(B)
    if B.shape != (4,4) or any(not v.is_Rational for v in B):
        raise ValueError("Expected a 4x4 table with rational entries.")
    if min(B)<0 or any(sum(B.row(i))!=1 or sum(B.col(i))!=1 for i in range(4)):
        return False
    x,y = sp.symbols("x y")
    a,b,c,d = [list(B.col(j)) for j in range(4)]
    l,h = [u*v for u,v in zip(a,b)], [u*v for u,v in zip(c,d)]
    def delta(i,j):
        return (a[i]*a[j]+b[i]*b[j]-c[i]*c[j]-d[i]*d[j])/2
    offset=h[0]+h[1]-l[0]-l[1]+2*delta(0,1)
    u=x+offset
    def tri(z,a,b):
        return 4*z*a-(z+a-b)**2
    tests=[tri(x,*l[:2]),tri(x,*l[2:]),tri(u,*h[:2]),tri(u,*h[2:])]
    center=-(x+l[0]-l[1])*(x+l[2]-l[3])*u
    center+=(u+h[0]-h[1])*(u+h[2]-h[3])*x+4*x*u*delta(0,2)
    poly=lambda expr: sp.Poly(expr,x,domain=sp.QQ)
    D,L,R=poly(center),poly(u**2*tests[0]*tests[1]),poly(x**2*tests[2]*tests[3])
    if feasible_signs(x,[(D**2-L-R)**2-4*L*R],[x,u],tests):
        return True
    diagonals=[]
    if l[0]==l[1] and l[2]==l[3]:
        diagonals.append(sp.S.Zero)
    if h[0]==h[1] and h[2]==h[3]:
        diagonals.append(-offset)
    # At a zero diagonal the two planar Gram determinants and PSD conditions
    # become univariate in the remaining real inner product y; no divisions.
    def gram(v,g12,g13):
        g23=(v[3]-sum(v[:3]))/2-g12-g13
        det=v[0]*v[1]*v[2]+2*g12*g13*g23-v[0]*g23**2-v[1]*g13**2-v[2]*g12**2
        minors=[v[0]*v[1]-g12**2,v[0]*v[2]-g13**2,v[1]*v[2]-g23**2]
        return det,minors
    for fixed in set(diagonals):
        if fixed<0 or fixed+offset<0:
            continue
        g12=(fixed-l[0]-l[1])/2
        d1,m1=gram(l,g12,y)
        d2,m2=gram(h,g12+delta(0,1),y+delta(0,2))
        if feasible_signs(y,[d1,d2],[],m1+m2):
            return True
    return False


def tangent_rank(U):
    directions = []
    for i in range(4):
        A=sp.zeros(4)
        A[i,i]=sp.I
        directions.append(A)
    for i,j in combinations(range(4),2):
        for z in (1,sp.I):
            A=sp.zeros(4)
            A[i,j],A[j,i]=z,-sp.conjugate(z)
            directions.append(A)
    cols=[]
    for A in directions:
        derivative=(A*U).multiply_elementwise(U.conjugate())
        cols.append(sp.Matrix([2*sp.re(derivative[i,j]) for i in range(3) for j in range(3)]))
    return sp.Matrix.hstack(*cols).rank()


def run(n,seed):
    rng=np.random.default_rng(seed)
    flat=sp.ones(4)/4
    s=sp.Matrix([3,-1,-1,-1])
    assert exact_member(flat-s*s.T/60) is False
    data=cayley_data(rng,0)
    U,B=endpoint(data,True)
    assert (U*U.H-sp.eye(4)).applyfunc(sp.simplify)==sp.zeros(4)
    rank=tangent_rank(U)
    assert rank==9
    for t in (sp.Rational(1,128),sp.Rational(1,2),sp.Rational(127,128)):
        assert exact_member(flat+t*(B-flat))
    print("Exact tangent rank:",rank,"; three exact positive controls and one negative control passed.",flush=True)
    first_miss=exact_follow=neg=0
    for start in range(0,n,128):
        dat=[cayley_data(rng,i) for i in range(start,min(n,start+128))]
        T=np.array([endpoint(z) for z in dat])
        for t in MIX:
            ray=t*T+(1-t)/4
            miss=np.flatnonzero(~crossing_batch(ray))
            first_miss+=len(miss)
            for order,cols in [([0,2,1,3],[0,1,2,3]),([1,3,0,2],[0,2,1,3]),
                               ([2,0,3,1],[0,3,1,2]),([0,1,2,3],[1,3,0,2])]:
                if len(miss)==0:
                    break
                miss=miss[~crossing_batch(ray[miss][:,order][:,:,cols],257)]
            for j in miss:
                exact_follow+=1
                _,end=endpoint(dat[j],True)
                mat=flat+sp.Rational(t)*(end-flat)
                if not exact_member(mat):
                    print("Exact counterexample:",start+j,t,end,flush=True)
                    neg+=1
    print("Seed",seed,"endpoints",n,"t values",len(MIX),"sampled interiors",n*len(MIX))
    print("Initial unresolved",first_miss,"exact follow-ups",exact_follow,"certified negatives",neg)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--endpoints",type=int,default=8192)
    args=parser.parse_args()
    run(args.endpoints,20261126)
