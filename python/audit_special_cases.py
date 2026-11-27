"""Recheck the six Walsh tangents, the mixed-involution lift and its disk bounds."""
from itertools import permutations

import sympy as sp

from search_full_dimension import exact_member, feasible_signs


def walsh_tangents():
    a,b,c,d = sp.symbols("a b c d", real=True)
    v=sp.Matrix([a,b,c,d])
    H=sp.Matrix([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]])
    norm=v.dot(v)
    twice_u_times_norm=(norm*sp.eye(4)-2*v*v.T)*H
    m=(a*b-c*d,a*c-b*d,a*d-b*c)
    p=(a*b+c*d,a*c+b*d,a*d+b*c)
    s=(a*a+b*b-c*c-d*d,a*a+c*c-b*b-d*d,a*a+d*d-b*b-c*c)
    factors = tuple(m+p+s)
    expected = {
        (1,2,3): ((0,2),(1,2),(0,1)), (1,3,2): ((4,8),(1,2),(5,7)),
        (2,1,3): ((4,6),(3,7),(0,1)), (2,3,1): ((4,6),(3,8),(5,7)),
        (3,1,2): ((4,8),(3,7),(5,6)), (3,2,1): ((0,2),(3,8),(5,6)),
    }
    for order in permutations((1,2,3)):
        sig=H.extract((0,*order),range(4))
        count=0
        for j in (1,2,3):
            t=sp.factor(sum(sig[i,0]*sig[i,j]*(twice_u_times_norm[i,0]**2
                         +twice_u_times_norm[i,j]**2) for i in range(4)))
            valid=[(i,k) for i in range(9) for k in range(i,9)
                   if sp.Poly(t,a,b,c,d).monic()==sp.Poly(factors[i]*factors[k],a,b,c,d).monic()]
            assert valid==[expected[order][j-1]]
            count+=1
        assert count==3
    print("All 18 Walsh tangent products checked symbolically (six dephased signs).")


def mixed_lift():
    # The four amplitudes are symbolic, with independent cosine and sine values.
    A,B,C,D,x,y,z,w=sp.symbols("A B C D x y z w",real=True)
    alpha=x+sp.I*y
    beta=z+sp.I*w
    eta=beta*alpha.conjugate()
    row1=sp.Matrix([[A,A,B,B]])
    row2=sp.Matrix([[C,-C,eta*D,-eta*D]])
    u=sp.Matrix([[B,B,-A,-A]])
    v=sp.Matrix([[alpha*D,-alpha*D,-beta*C,beta*C]])
    U=row1.col_join(row2).col_join((u+v)/sp.sqrt(2)).col_join((u-v)/sp.sqrt(2))
    relations=[2*(A*A+B*B)-1,2*(C*C+D*D)-1,x*x+y*y-1,z*z+w*w-1]
    basis=sp.groebner(relations,A,B,C,D,x,y,z,w,domain=sp.QQ.algebraic_field(sp.I,sp.sqrt(2)))
    def zero(expr):
        return basis.reduce(sp.expand(expr))[1]==0
    assert all(zero(expr) for expr in U*U.H-sp.eye(4))
    T=U.multiply_elementwise(U.conjugate())
    e,f=(B*B+D*D)/2+B*D*x,(B*B+D*D)/2-B*D*x
    g,h=(A*A+C*C)/2+A*C*z,(A*A+C*C)/2-A*C*z
    expected=sp.Matrix([[A*A,A*A,B*B,B*B],[C*C,C*C,D*D,D*D],
                        [e,f,g,h],[f,e,h,g]])
    assert all(zero(expr) for expr in T-expected)
    t,r,W,P,Q=sp.symbols("t r W P Q",real=True)
    assert sp.expand((t*W+r)**2-(t*P)**2-(t*Q)**2
                     -(t*t*(W*W-P*P-Q*Q)+r*(2*t*W+r)))==0
    print("Mixed-involution unitary: all 16 row Gram and 16 probability entries exact.")
    print("Disk slack along a radial mixture verified by a polynomial identity.")


def test_degenerate_axes():
    x=sp.symbols("x")
    assert feasible_signs(x,[0],[x,1-x],[])
    assert not feasible_signs(x,[0],[x,-x],[])
    assert feasible_signs(x,[x**2-1,x-1],[],[x-1,1-x])
    assert not feasible_signs(x,[x**2+1],[],[])
    assert exact_member(sp.eye(4)) and exact_member(sp.ones(4)/4)
    assert not exact_member(sp.zeros(4))
    total=0
    for i in range(9):
        for j in range((24-i)//2+1):
            b,d=sp.Rational(i,24),sp.Rational(j,24)
            a,c=1-3*b,1-b-2*d
            table=sp.Matrix([[a,b,b,b],[b,c,d,d],[b,d,c,d],[b,d,d,c]])
            star=(b+3*d)**2<=4*d or (d>=b and 3*(b+3*d)<=4)
            assert exact_member(table)==bool(star)
            total+=1
    print("Exact fixed-axis solver: zero/identical-polynomial controls passed;",
          total,"rational S3 tables agree with the independent classification.")


if __name__=="__main__":
    walsh_tangents()
    mixed_lift()
    test_degenerate_axes()
