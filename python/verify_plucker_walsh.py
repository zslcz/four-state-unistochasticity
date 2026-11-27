"""Exact checks for the Walsh orthants, local lifting, and balanced column pairs."""
from itertools import permutations, product

import sympy as s

from search_full_dimension import exact_member
from verify_normal_test import reflection


H = s.Matrix([[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])/2
W = H[:,1:]
J = s.ones(4)/4
EVEN = [z for z in product((-1,1),repeat=3) if s.prod(z)==1]
TRIPLES = list(permutations(range(3)))


def off(v):
    a,b,c=v
    return s.Matrix([[0,c,b],[c,0,a],[b,a,0]])


def normal_form_identities():
    p,q,r,x,y,z=s.symbols("p q r x y z")
    Q=s.Matrix([p,q,r])
    D=s.diag(x,y,z)
    A=D+Q*Q.T-off(Q)
    C=D+Q*Q.T+off(Q)
    assert s.expand(A.det()-C.det()-4*p*q*r*(x+y+z-1))==0
    left,right=A.adjugate(),C.adjugate()
    for i in range(3):
        assert s.expand(left[i,i]-right[i,i]-4*p*q*r)==0
    for i,j,k in ((0,1,2),(0,2,1),(1,2,0)):
        assert s.expand(left[i,j]+right[i,j]-2*Q[i]*Q[j]*(1-D[k,k]))==0
        assert s.expand(left[i,j]-right[i,j]-2*Q[k]*(D[k,k]+Q[k]**2-Q[i]**2-Q[j]**2))==0
    print("Equal determinant on trace-one plane; all adjugate comparisons exact.")


def check_unitary(U):
    U=U.applyfunc(s.expand_complex)
    assert (U.H*U-s.eye(4)).applyfunc(s.simplify)==s.zeros(4)
    table=U.multiply_elementwise(U.conjugate()).applyfunc(s.simplify)
    M=W.T*table*W
    d=M[:,0]
    f,g=M[:,1]+M[:,2],M[:,1]-M[:,2]
    def gram(j,k):
        v=[s.expand_complex(U[i,j]*s.conjugate(U[i,k])) for i in range(4)]
        rows=s.Matrix([[2*s.re(v[i]),2*s.im(v[i]),table[i,j]-table[i,k]] for i in range(4)])
        Z=W.T*rows
        return Z*Z.T
    A,C=gram(0,1),gram(2,3)
    def minor(i,j):
        z=U.extract([i,j],[0,1]).det()
        return s.simplify(z*s.conjugate(z))
    weights=[]
    for i in (1,2,3):
        j,k=[j for j in (1,2,3) if j!=i]
        weights.append(minor(0,i)+minor(j,k))
    D=s.diag(*(1-2*w for w in weights))
    assert D.trace()==1
    assert A==D+d*d.T+off(d) and C==D+d*d.T-off(d)
    assert A.det()==C.det()==(f.T*A.adjugate()*f)[0]==(g.T*C.adjugate()*g)[0]
    for i in range(3):
        j,k=[j for j in range(3) if i!=j]
        assert (abs(d[j])+abs(d[k]))**2<=A[i,i]<=(1-abs(d[i]))**2
    return table


def check_frames():
    vs=([1,1,2,0],[2,1,1,1],[1,2,-1,3])
    initial=reflection(vs[0])*s.diag(1,s.I,-1,1)*reflection(vs[1])
    for U in (s.eye(4),H,initial,initial*reflection(vs[2])*s.diag(1,1,s.I,1)*initial.H):
        for perm in ((0,1,2,3),(0,2,1,3),(0,3,1,2)):
            check_unitary(U[:,list(perm)])
    print("Twelve exact complex-unitary frames: both real Grams, every length bound, and complementary minors checked.")


def check_lift():
    Z={j:s.diag(*list(2*H[:,j])) for j in (1,2,3)}
    X={j:H*Z[j]*H for j in Z}
    S={j:Z[j]*X[j] for j in Z}
    normal_pairs=[(i,j) for i in Z for j in Z if i!=j]
    for j in Z:
        k,l=[k for k in Z if k!=j]
        assert S[k]*S[l]==-S[j] and S[j]**2==s.eye(4)
    deriv=s.zeros(9,6)
    for h,(i,j) in enumerate(normal_pairs):
        A=Z[i]*X[j]
        assert A.T==-A
        for k in Z:
            for l in Z:
                deriv[3*(k-1)+l-1,h]=(Z[k]*(A*X[l]-X[l]*A)).trace()/4
    assert deriv.extract([3*(i-1)+j-1 for i,j in normal_pairs],range(6))==2*s.eye(6)
    assert deriv.extract((0,4,8),range(6))==s.zeros(3,6)
    u,v,w=s.symbols("u v w",real=True)
    params=(u,v,w)
    gate=s.eye(4)
    for j in Z:
        gate=gate*(s.eye(4)+s.I*params[j-1]*S[j])
    gate=gate*H
    probs=gate.multiply_elementwise(gate.conjugate())
    den=s.prod(1+h*h for h in params)
    desired=s.diag(*(4*params[(i+1)%3]*params[(i+2)%3]*(1+params[i]**2) for i in range(3)))
    assert (W.T*probs*W-desired).applyfunc(s.expand)==s.zeros(3)
    assert (gate.H*gate-den*s.eye(4)).applyfunc(s.expand)==s.zeros(4)
    for j in Z:
        k,l=[k for k in Z if k!=j]
        a,b,c=params[j-1],params[k-1],params[l-1]
        real_conjugate=(gate*Z[j]*gate.H).applyfunc(lambda entry:s.re(entry).expand())
        expected=(1+a*a)*((1-b*b)*(1-c*c)*X[j]+4*b*c*Z[j])
        assert (real_conjugate-expected).applyfunc(s.expand)==s.zeros(4)
    quadratic=s.Matrix([4*v*w,4*u*w,4*u*v])
    assert quadratic.jacobian(params).det()==128*u*v*w
    print("Walsh lift: exact three-angle formula, six independent linear coordinates, quadratic Jacobian 128*u*v*w.")


def check_orthants():
    magnitudes=s.Matrix([[2,5,3],[7,4,11],[6,13,8]])
    remaining=set(product((-1,1),repeat=9))
    size={True:0,False:0}
    while remaining:
        representative=min(remaining)
        sign=s.Matrix(3,3,representative)
        orbit={tuple(s.diag(*l)*sign*s.diag(*r)) for l in EVEN for r in EVEN}
        assert len(orbit)==16 and orbit<=remaining
        remaining-=orbit
        possible=any(s.prod(sign[i,p[i]] for i in range(3))>0 for p in TRIPLES)
        M=sign.multiply_elementwise(magnitudes)
        B=J+W*M*W.T/65536
        assert exact_member(B)==possible
        size[possible]+=len(orbit)
    assert size=={True:496,False:16}
    print("512 open sign patterns; 32 exact independent rational membership tests at t=1/65536, expanded by 16 valid relabellings:",size)
    for den in (61,71,113,251,997):
        B=J-W*magnitudes*W.T/den
        assert min(B)>=0 and exact_member(B) is False
    print("Five asymmetric all-negative rational tables, at five distances from J, independently rejected.")

def check_radial_bound():
    # Compare the analytic nine-dimensional box to the independent real-root test.
    delta,rho=s.Rational(1,100),s.Rational(1,400)
    D=s.Rational(1,3)+delta
    beta=D**2/(s.Rational(1,4)-delta)
    gamma=1-beta
    error=2*(1+D)*(6*rho/gamma)**2
    assert error==s.Rational(7050888,3020052025)<rho
    diagonals=((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1))
    index=0
    for signs in diagonals:
        for scale in (s.Rational(1,4),s.Rational(1,3)):
            M=s.diag(*(signs[i]*(scale if i!=1 else s.Rational(3,10)) for i in range(3)))
            for i in range(3):
                for j in range(3):
                    if i!=j:
                        M[i,j]=rho*(1 if (i+2*j+index)%3 else -1)
            index+=1
            for t in (s.Rational(1,32),s.Rational(1,2),s.S.One):
                assert exact_member(J+t*W*M*W.T)
    print("Quantitative nine-dimensional box: Brouwer error",error,"< 1/400; 24 exact membership checks.")
    B=s.diag(s.Matrix([[1,1,0],[0,1,1],[1,0,1]])/2,1)
    M=W.T*B*W
    assert s.prod(M[i,i] for i in range(3))==s.Rational(1,8)
    eta=s.Rational(1,2)*min(abs(M[i,i]) for i in range(3))
    radius=eta/(144*(max(map(abs,M))+eta)**2)
    assert radius==s.Rational(1,324)
    assert exact_member(J+radius*(B-J)) and not exact_member(B)
    print("Positive-transversal direction with a nonunitary endpoint: explicit radius 1/324 verified.")


def check_balanced():
    e=s.Matrix([2,3,6])/7
    r=s.Matrix([1,4,8])/9
    q=s.Matrix([4,-7,4])/9
    assert e.dot(e)==r.dot(r)==q.dot(q)==1
    f,g=e.multiply_elementwise(r),e.multiply_elementwise(q)
    M=s.zeros(3)
    M[:,1],M[:,2]=(f+g)/2,(f-g)/2
    B=J+W*M*W.T
    assert all(B[i,0]+B[i,1]==s.Rational(1,2) for i in range(4))
    perms=list(permutations(range(4)))
    assert sum(B.extract(i,j)==B for i in perms for j in perms)==1
    for t in map(s.Rational,("0","1/256","1/5","1/2","3/4","127/128","1")):
        assert exact_member(J+t*(B-J))
    # A signed cross product keeps the two weighted squared norms fixed.
    a=r.applyfunc(lambda x:x*x)
    b=q.applyfunc(lambda x:x*x)
    direction=a.cross(b)
    assert direction.dot(a)==direction.dot(b)==0 and min(direction)<0
    h=s.symbols("h",real=True)
    t=s.Rational(3,4)
    first_pole=min(-1/z for z in direction if z<0)
    norm=sum(t**2*e[i]**2/(1+h*direction[i]) for i in range(3))
    numerator=s.together(norm-1).as_numer_denom()[0]
    assert s.Poly(numerator,h).count_roots(0,first_pole)>=1
    print("Six-dimensional balanced family: asymmetric rational endpoint; seven exact ray checks; deformation has an exact real root before its first pole.")


if __name__=="__main__":
    normal_form_identities()
    check_frames()
    check_lift()
    check_orthants()
    check_balanced()
    check_radial_bound()
