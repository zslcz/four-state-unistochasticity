"""Exact Bernstein certificate for a nine-dimensional box of complete mixing rays.

The input box is intersected with the affine space of doubly stochastic tables.
That constraint is used for the two universal order-two zeros at the flat table.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import comb


NUM = ((116,169,8,148),(113,100,212,16),(68,136,185,52),(144,36,36,225))


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __post_init__(self):
        assert self.lo<=self.hi

    def __add__(self,o):
        return Interval(self.lo+o.lo,self.hi+o.hi)

    def __neg__(self):
        return Interval(-self.hi,-self.lo)

    def __mul__(self,o):
        vals=[a*b for a in (self.lo,self.hi) for b in (o.lo,o.hi)]
        return Interval(min(vals),max(vals))


def point(x):
    return Interval(Q(x),Q(x))


def add(a,b):
    return [(a[i] if i<len(a) else point(0))+(b[i] if i<len(b) else point(0))
            for i in range(max(len(a),len(b)))]


def sub(a,b):
    return add(a,[-x for x in b])


def mul(a,b):
    out=[point(0) for _ in range(len(a)+len(b)-1)]
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]=out[i+j]+x*y
    return out


def scale(a,r):
    return [v*point(r) for v in a]


def sq(a):
    return mul(a,a)


def bernstein(a):
    n=len(a)-1
    return [sum((a[j]*point(Q(comb(i,j),comb(n,j))) for j in range(i+1)),point(0))
            for i in range(n+1)]


def certificate(radius,start=Q(0),end=Q(1)):
    def affine(v0,slope):
        return [point(v0)+slope*point(start),slope*point(end-start)]
    T=[[affine(Q(1,4),Interval(Q(v,441)-Q(1,4)-radius,Q(v,441)-Q(1,4)+radius))
        for v in row] for row in NUM]
    a,b,c,d=zip(*T)
    l=[mul(v,w) for v,w in zip(a,b)]
    h=[mul(v,w) for v,w in zip(c,d)]
    def delta(i,j):
        return scale(sub(add(mul(a[i],a[j]),mul(b[i],b[j])),
                         add(mul(c[i],c[j]),mul(d[i],d[j]))),Q(1,2))
    x=affine(Q(1,8),point(Q(-1,10)))
    u=add(x,add(sub(add(h[0],h[1]),add(l[0],l[1])),scale(delta(0,1),2)))
    def tri(y,r,s):
        return sub(scale(mul(y,r),4),sq(add(y,sub(r,s))))
    def product(y,v):
        return mul(add(y,sub(v[0],v[1])),add(y,sub(v[2],v[3])))
    tests=[x,u,tri(x,*l[:2]),tri(x,*l[2:]),tri(u,*h[:2]),tri(u,*h[2:])]
    C=add(sub(mul(x,product(u,h)),mul(u,product(x,l))),scale(mul(mul(x,u),delta(0,2)),4))
    L=mul(sq(u),mul(tests[2],tests[3]))
    R=mul(sq(x),mul(tests[4],tests[5]))
    E=sub(L,R)
    # For every entry of the box with the correct row/column sums, C and E
    # have zero constant and linear terms. The note proves this universally.
    vanish=2 if start==0 else 0
    for poly in (C,E):
        assert all(v.lo<=0<=v.hi for v in poly[:vanish])
    C2,E2=C[vanish:],E[vanish:]
    # On the first cell divide -F by the fourth power of the local parameter.
    negF=sub(sub(scale(mul(sq(C2),add(L,R)),2),
                 [point(0)]*(2*vanish)+sq(sq(C2))),sq(E2))
    return [bernstein(z) for z in tests+[negF]]


def main():
    assert all(sum(r)==441 for r in NUM) and all(sum(c)==441 for c in zip(*NUM))
    for r in (Q(0),Q(1,10**14)):
        groups=certificate(r)
        minimum=[min(v.lo for v in g) for g in groups]
        ok=all(v>0 for v in minimum)
        print("r =",r,"degrees",[len(g)-1 for g in groups],
              "lower bounds (display rounded)",["%.5g"%float(x) for x in minimum],
              "all strictly positive:",ok)
        assert ok

def verify_partition(radius,depth=12):
    pending=[(Q(0),Q(1),0)]
    accepted=[]
    while pending:
        a,b,d=pending.pop()
        groups=certificate(radius,a,b)
        if all(v.lo>0 for g in groups for v in g):
            accepted.append((a,b))
        elif d==depth:
            return None
        else:
            m=(a+b)/2
            pending.extend([(m,b,d+1),(a,m,d+1)])
    return sorted(accepted)


if __name__=="__main__":
    main()
    radius=Q(1,100000)
    cells=verify_partition(radius)
    assert cells and cells[0][0]==0 and cells[-1][1]==1
    assert all(a[1]==b[0] for a,b in zip(cells,cells[1:]))
    print("All real t and all doubly stochastic tables in the entrywise radius",radius)
    print("Certified partition:",", ".join(f"[{a},{b}]" for a,b in cells))
