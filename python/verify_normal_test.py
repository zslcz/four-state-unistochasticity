"""Exact rational regularity, an interior fold with the wrong radial sign, and its witness."""
from itertools import combinations

import sympy as s


def reflection(values):
    v = s.Matrix(values)
    return s.eye(4) - 2*v*v.T/v.dot(v)


def rotation_generators():
    for i,j in combinations(range(4),2):
        for z in (1,s.I):
            k = s.zeros(4)
            k[i,j],k[j,i] = z,-s.conjugate(z)
            yield k


def jacobian(u, generators):
    return s.Matrix.hstack(*[
        s.Matrix([2*s.re((k*u)[i,j]*s.conjugate(u[i,j])) for i in range(3) for j in range(3)])
        for k in generators
    ])


def table(u):
    assert (u*u.H-s.eye(4)).applyfunc(s.simplify)==s.zeros(4)
    return u.multiply_elementwise(u.conjugate()).applyfunc(s.simplify)


def primitive(vector):
    denominator = s.ilcm(*(s.denom(z) for z in vector))
    numerators = vector*denominator
    return numerators/s.igcd(*numerators)


def gram_slice(b, x):
    a,b,c,d = (list(b.col(j)) for j in range(4))
    l = [v*w for v,w in zip(a,b)]
    h = [v*w for v,w in zip(c,d)]
    def delta(i,j):
        return (a[i]*a[j]+b[i]*b[j]-c[i]*c[j]-d[i]*d[j])/2
    def tri(z,p,q):
        return 4*z*p-(z+p-q)**2
    u=x+h[0]+h[1]-l[0]-l[1]+2*delta(0,1)
    t=(tri(x,*l[:2]),tri(x,*l[2:]),tri(u,*h[:2]),tri(u,*h[2:]))
    D=-(x+l[0]-l[1])*(x+l[2]-l[3])*u+(u+h[0]-h[1])*(u+h[2]-h[3])*x+4*x*u*delta(0,2)
    L,R=u**2*t[0]*t[1],x**2*t[2]*t[3]
    return (x,u,*t,4*L*R-(D**2-L-R)**2)


def interior_witness(b):
    orders=((0,1,2,3),(0,2,1,3),(0,3,1,2))
    for rows in orders:
        for cols in orders:
            mat=b.extract(rows,cols)
            for denominator in (16,64,256):
                for numerator in range(1,denominator//2):
                    x=s.Rational(numerator,denominator)
                    if all(v>0 for v in gram_slice(mat,x)):
                        return rows,cols,x
    raise AssertionError("No strict witness in this search.")


def main():
    gens=list(rotation_generators())
    centre=reflection([1,1,2,0])*s.diag(1,s.I,-1,1)*reflection([2,1,1,1])
    expected=s.Matrix([[116,169,8,148],[113,100,212,16],[68,136,185,52],[144,36,36,225]])
    assert 441*table(centre)==expected
    assert len(set(tuple(sorted(row)) for row in expected.tolist()))==4
    assert len(set(expected.row(0)))==4
    M0=jacobian(centre,gens)
    cols=M0.rref()[1]
    det=M0[:,list(cols)].det()
    assert len(cols)==9 and det and (s.eye(4)+centre).det()!=0
    print("Centre in the Cayley chart, nine independent generators (zero based):",cols)
    print("Nonzero nine by nine minor:",det)

    V=s.eye(4)
    V[2:,2:]=s.Matrix([[3,4*s.I],[4*s.I,3]])/5
    U=reflection([-2,0,1,-1])*reflection([-2,2,0,-1])*V
    B=table(U)
    M=jacobian(U,gens)
    assert M.rank()==8
    normal=primitive(M.T.nullspace()[0])
    N=s.zeros(4)
    N[:3,:3]=normal.reshape(3,3)
    dot=lambda a,b: sum(a.multiply_elementwise(b))
    p=dot(N,B-s.ones(4)/4)
    def second(k):
        du=k*U
        return (du.multiply_elementwise(du.conjugate())+
                (k*k*U).multiply_elementwise(U.conjugate()).applyfunc(s.re)).applyfunc(s.simplify)*2
    assert sum((second(k) for k in gens),s.zeros(4))==-16*(B-s.ones(4)/4)
    for kernel in M.nullspace():
        coeff=primitive(kernel)
        K=sum((v*k for v,k in zip(coeff,gens)),s.zeros(4))
        q=dot(N,second(K))
        if p*q>0:
            assert M*coeff==s.zeros(9,1)
            break
    else:
        raise AssertionError("No strict sign reversal.")
    print("Interior fold, Jacobian rank 8; top-left normal N:",list(normal))
    print("Generator coordinates for K:",list(coeff))
    print("p =",p,"q =",q,"p*q =",p*q)
    rows,cols,x=interior_witness(B)
    print("Strict feasible slice for the very same probability table (indices start at 1):")
    print("row order",tuple(i+1 for i in rows),"column order",tuple(i+1 for i in cols),"x =",x)
    print("All seven exact strict inequalities hold.")


if __name__=="__main__":
    main()
