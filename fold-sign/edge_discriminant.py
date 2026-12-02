"""Exact checks for the degree-18 edge discriminant and the rank-two collision."""

import sympy as sp

from general_direction import PAIR_ROWS, WALSH, gram_invariants
from hard_sector_sos import BASE
from six_tangencies import affine_factor, matrices


def verify_local_identities():
    c, g, h, a, b, ell, volume, d, length = sp.symbols("c g h a b ell V D length")
    left = g*c*length**2+a*length+volume*ell
    right = h*c*length**2+b*length+d*volume*ell
    angular = (h*a-g*b)*(d*a-b)+(d*g-h)**2*volume*ell*c
    assert sp.expand(sp.resultant(left,right,length)-c*volume*ell*angular)==0

    # Congruence first removes the off-block column. The new height is (u,v,e).
    m, n, k, u, v, e, delta = sp.symbols("m n k u v e delta")
    upper = sp.Matrix([[m,n],[n,k]])
    vector = sp.Matrix([u,v,e])
    gram = sp.diag(upper,delta)
    correction = (sp.Matrix([u,v]).T*upper.adjugate()*sp.Matrix([u,v]))[0]
    assert sp.expand((gram-vector*vector.T).det()
                     - ((upper.det()-correction)*delta-upper.det()*e**2))==0

    i,j,xi,eta=sp.symbols("i j xi eta")
    H=(i,j,-i-j)
    direction=(xi,eta,-xi-eta)
    assert sp.expand(sum(H[l]**2*direction[(l+1)%3]*direction[(l+2)%3]
                         for l in range(3))+(i*eta-j*xi)**2)==0

    # The surviving quadratic at a simple discriminant crossing can be tested
    # by the third Hermite minor of the angular quartic without solving it.
    h0,p,q=sp.symbols("h0 p q")
    moments=[sp.Integer(2),-p]
    for degree in range(2,5):
        moments.append(-p*moments[degree-1]-q*moments[degree-2])
    combined=[value+2*h0**j for j,value in enumerate(moments)]
    det=sp.Matrix(3,3,lambda i,j:combined[i+j]).det()
    assert sp.expand(det-2*(h0**2+p*h0+q)**2*(p**2-4*q))==0


def chord_data(p, z, axis, transverse):
    """Blocks in Bloch units for the binary direction n=axis+x*transverse."""
    x=sp.Symbol("x")
    z=sp.Matrix(z)
    d=sp.prod(z)
    r=WALSH*z
    s=WALSH*sp.Matrix([sp.prod([z[j] for j in range(4) if j!=i]) for i in range(4)])
    M,N=(sp.expand(PAIR_ROWS*matrices(q)[1]*PAIR_ROWS.T) for q in (p,p[::-1]))
    a,b=M*r,N*s
    g,h=sp.expand(r.dot(a)),sp.expand(s.dot(b))
    gap=sp.expand(d*g-h)
    V=M.det()
    assert sp.expand(N.det()-V)==0
    direct=[i+x*j for i,j in zip(axis,transverse)]
    ell=sum(n*v*v for n,v in zip(direct,r))

    def coefficients(mat, image, height):
        return sum((height*mat[i,i]-image[i]**2)*direct[(i+1)%3]*direct[(i+2)%3]
                   for i in range(3))

    A,B=coefficients(M,a,g),coefficients(N,b,h)
    return M,N,a,b,g,h,gap,V,ell,direct,A,B


def edge_forms(p, z, variables, axis, transverse):
    x=sp.Symbol("x")
    data=chord_data(p,z,axis,transverse)
    M,N,a,b,g,h,gap,V,ell,direct,A,B=data
    d=sp.prod(z)
    binary=sp.QQ.poly_ring(*variables)
    as_poly=lambda expr: sp.Poly(expr,x,domain=binary)
    angular=(as_poly(h*A-g*B)*as_poly(d*A-B)
             +as_poly(gap**2*V)*as_poly(ell*sp.prod(direct)))
    cs=[sp.Poly(angular.nth(i),*variables,domain=sp.QQ) for i in reversed(range(5))]
    I,J,_=gram_invariants(cs)
    disc=4*I**3-J**2
    return angular,disc,data


def simple_common_coordinate(first,second,wall,parameter):
    """Recover the common coordinate over Q[parameter]/(wall)."""
    for sub in reversed(first.subresultants(second)):
        cs=[sp.Poly(c,parameter,domain=sp.QQ).rem(wall) for c in sub.all_coeffs()]
        if any(not c.is_zero for c in cs):
            assert sub.degree()==1 and not cs[0].is_zero
            return (-cs[1]*cs[0].invert(wall)).rem(wall)
    raise AssertionError("Missing linear subresultant")


def verify_secondary_plane(angular, wall, data, t):
    """Identify the secondary contact in Q[t]/(wall), including the nonzero denominators."""
    x=angular.gen
    assert not sp.Poly(angular.LC(),t,domain=sp.QQ).rem(wall).is_zero
    root=simple_common_coordinate(angular,angular.diff(),wall,t)

    field=sp.QQ.alg_field_from_poly(wall,"t0")
    def parameter(expr):
        value=field.zero
        for c in sp.Poly(expr,t,domain=sp.QQ).all_coeffs():
            value=value*field.unit+field.convert(c)
        return value
    theta=parameter(root.as_expr())
    def evaluate(expr):
        value=field.zero
        for c in sp.Poly(expr,x).all_coeffs():
            value=value*theta+parameter(c)
        return value

    M,N,a,b,g,h,gap,V,ell,n,A,B=data
    numerator,denominator=evaluate(gap*V*ell),evaluate(h*A-g*B)
    assert numerator and denominator and evaluate(sp.prod(n))
    distance=numerator/denominator
    def determinant(mat):
        return sum(mat[0][j]*(mat[1][(j+1)%3]*mat[2][(j+2)%3]
                              -mat[1][(j+2)%3]*mat[2][(j+1)%3]) for j in range(3))
    def two_minor(mat):
        return mat[0][0]*mat[1][1]-mat[0][1]**2
    for mat,height,norm in ((M,a,g),(N,b,h)):
        block=[[evaluate(mat[i,j])+(distance*evaluate(n[i]) if i==j else field.zero)
                for j in range(3)] for i in range(3)]
        phase=[[block[i][j]-evaluate(height[i])*evaluate(height[j])/evaluate(norm)
                for j in range(3)] for i in range(3)]
        assert not determinant(block) and not determinant(phase)
        assert two_minor(block) and two_minor(phase)


def verify_degree():
    t,u=sp.symbols("t u")
    base=[sp.Rational(v,100) for v in (14,16,18,17,19,16)]
    z=(4,1,2,7)
    # Three complementary pairs move, and the angular origin follows this direction.
    motion=(1,2,-3,-3,2,1)
    p=[q+t*k for q,k in zip(base,motion)]
    quartic,disc,data=edge_forms(p,z,(t,),(1,2,-3),(0,1,-1))
    assert [sp.degree(quartic.nth(j),t) for j in range(5)]==[1,2,3,4,5]
    assert disc.degree()==18
    factors=disc.factor_list()[1]
    assert sorted((f.degree(),m) for f,m in factors)==[(3,2),(12,1)]
    verify_secondary_plane(quartic,next(f for f,m in factors if m==2),data,t)
    print("General-position line: coefficient degrees 1,2,3,4,5; discriminant degree 18.")
    print("At the cubic square factor both secondary full and phase Gram pairs have rank two.")

    # The whole two-variable plane at a fixed physical mass and kernel.
    shifts=(t,u,-t-u,-t-u,u,t)
    p=[q+k for q,k in zip(base,shifts)]
    _,disc,data=edge_forms(p,z,(t,u),(1,0,-1),(0,1,-1))
    assert disc.total_degree()==18
    parts=disc.sqf_list()[1]
    assert sorted((f.total_degree(),m) for f,m in parts)==[(3,2),(12,1)]
    verify_three_lines(data,z,t,u,next(f for f,m in parts if m==2))
    print("Entire fixed-mass plane: squarefree parts of total degrees 3 (twice) and 12 (once).")


def verify_three_lines(data,z,t,u,cubic_wall):
    """Recover the cubic square factor as the norm of the line through a secondary shape."""
    M,N=data[:2]
    z=sp.Matrix(z)
    r=WALSH*z
    s=WALSH*z.applyfunc(lambda x:sp.prod(z)/x)
    skew=sp.Matrix([[0,1,-1],[-1,0,1],[1,-1,0]])
    K=sp.diag(*r)*skew*sp.diag(*s)
    i,j=sp.symbols("i j")
    m=M.xreplace({t:i,u:j})
    n=N.xreplace({t:i,u:j})
    am,an=m.adjugate(),n.adjugate()
    V=sp.Poly(m.det(),j,domain=sp.QQ[i])
    mixed=sp.Poly((am*K*an*K.T).trace(),j,domain=sp.QQ[i])
    factors=sp.Poly(V.resultant(mixed),i,domain=sp.QQ).factor_list()[1]
    assert sorted((f.degree(),order) for f,order in factors)==[(1,1),(3,2)]
    branch=next(f for f,order in factors if order==2)
    infinity=next(f for f,order in factors if order==1)
    i_at_infinity=-infinity.TC()/infinity.LC()
    assert sp.Poly(V.as_expr().subs(i,i_at_infinity),j).gcd(
        sp.Poly(mixed.as_expr().subs(i,i_at_infinity),j)).degree()==0
    j_at_i=simple_common_coordinate(V,mixed,branch,i).as_expr()
    def reduce_expr(a):
        return sp.Poly(a.subs(j,j_at_i),i,domain=sp.QQ).rem(branch).as_expr()
    assert reduce_expr(sp.diff(V.as_expr(),j))!=0
    assert reduce_expr(am[0,0])!=0 and reduce_expr(an[0,0])!=0
    first=[reduce_expr(c*h) for c,h in zip(am.col(0),r)]
    second=[reduce_expr(c*h) for c,h in zip(an.col(0),s)]
    assert first[0]!=first[2]
    assert reduce_expr((first[0]-first[2])*(second[1]-second[2])
                       -(first[1]-first[2])*(second[0]-second[2]))==0
    normal=sp.Poly(first[0]-first[2],i,domain=sp.QQ)
    slope=(sp.Poly(first[1]-first[2],i,domain=sp.QQ)*normal.invert(branch)).rem(branch)
    offset=reduce_expr(-i-slope.as_expr()*j_at_i)
    line=t+slope.as_expr()*u+offset
    union=sp.Poly(sp.resultant(branch.as_expr(),line,i),t,u,domain=sp.QQ)
    assert union.monic()==cubic_wall.monic()
    print("After removing the infinity factor, the eliminant is an irreducible cubic squared; "
          "the norm of its line equation recovers the cubic wall.")


def verify_kernel_wall():
    """Recover the squared sextic on a kernel fibre from the six secondary shapes."""
    v,i,j=sp.symbols("v i j")
    base=tuple(sp.Rational(n,100) for n in (14,16,18,17,19,16))
    z=(v,1,2,7)
    angular,disc,data=edge_forms(base,z,(v,),(1,-1,0),(0,-1,1))
    M,N,a,b,g,h,gap,V0,ell,n,A,B=data
    disc=disc.exquo(sp.Poly(gap,v,domain=sp.QQ)**4)
    parts=disc.factor_list()[1]
    assert sorted((f.degree(),m) for f,m in parts)==[(6,2),(18,1)]
    squared=next(f for f,m in parts if m==2)
    assert sp.gcd(squared,sp.Poly(gap*g*h,v,domain=sp.QQ)).degree()==0
    verify_secondary_plane(angular,squared,data,v)
    K=a.subs(v,0)*b.diff(v).T-a.diff(v)*b.subs(v,0).T
    assert all(K[idx,idx]!=0 for idx in range(3))
    shifts=(i,j,-i-j,-i-j,j,i)
    p=[q+e for q,e in zip(base,shifts)]
    m,n=(sp.expand(PAIR_ROWS*matrices(q)[1]*PAIR_ROWS.T) for q in (p,p[::-1]))
    am,an=m.adjugate(),n.adjugate()
    V=sp.Poly(m.det(),j,domain=sp.QQ[i])
    mixed=sp.Poly((am*K*an*K.T).trace(),j,domain=sp.QQ[i])
    parts=sp.Poly(V.resultant(mixed),i,domain=sp.QQ).factor_list()[1]
    assert len(parts)==1 and parts[0][0].degree()==6 and parts[0][1]==2
    branch=parts[0][0]
    j_at_i=simple_common_coordinate(V,mixed,branch,i).as_expr()
    def red(expr):
        return sp.Poly(expr.subs(j,j_at_i),i,domain=sp.QQ).rem(branch)
    assert not red(sp.diff(V.as_expr(),j)).is_zero
    assert not red(am[0,0]).is_zero and not red(an[0,0]).is_zero
    slope=red(am.col(0).dot(a.diff(v)))
    offset=red(am.col(0).dot(a.subs(v,0)))
    kernel=(-offset*slope.invert(branch)).rem(branch)
    check=red(an.col(0).dot(b.subs(v,0)))+kernel*red(an.col(0).dot(b.diff(v)))
    assert check.rem(branch).is_zero
    norm=sp.Poly(sp.resultant(branch.as_expr(),v-kernel.as_expr(),i),v,domain=sp.QQ)
    assert norm.monic()==squared.monic()
    print("Kernel fibre: the six secondary shapes give precisely the squared sextic; "
          "the remaining discriminant has degree 18.")


def verify_positive_kernel_family():
    """A separate application of the selector; both free real parameters are covered."""
    from edge_fibres import rectangle_coefficients

    v,t=sp.symbols("v t")
    Q=sp.Rational
    p=[Q(b)+k*t for b,k in zip(BASE,(1,-1,0,0,-1,1))]
    z=sp.Matrix([1,2,3,v])
    data=chord_data(p,z,(1,-1,0),(0,-1,1))
    M,N,a,b,g,h,gap,V,ell,n,A,B=data
    as_poly=lambda expr: sp.Poly(expr,v,t,domain=sp.QQ)
    F=as_poly(sp.cancel(24*v*affine_factor(p,z)))
    axial=[as_poly(6*v*a[i]**2-b[i]**2-gap*M[i,i]) for i in range(3)]
    assert F==as_poly(3*(232*v**3-1609*v**2+2526*v-1008)/200)
    assert axial[2]==as_poly(-(479519*v-1847514)*(3*v**2-26*v+3)/sp.Integer(3042000000))
    for lo,hi in ((0,Q(1,2)),(3,Q(9,2))):
        assert max(rectangle_coefficients(F,lo,hi,0,1))<0
    pa,pb,pc=(p[i]*p[5-i] for i in range(3))
    triangle=sp.Poly(4*pa*pb-(pa+pb-pc)**2,t,domain=sp.QQ)
    bound=Q(147653010961,389376000000000)
    assert triangle.monic()==sp.Poly(t**2-bound,t)
    assert triangle.LC()<0 and bound<Q(1,50)**2
    assert min(q.subs(t,k*Q(1,50)) for q in p for k in (-1,1))>0
    S=[2*as_poly(g)*axial[i]+as_poly(gap)*as_poly(g*M[i,i]-a[i]**2) for i in range(3)]
    H=(S[0]+S[1]-S[2])**2-4*S[0]*S[1]
    bern=rectangle_coefficients(H,Q(9,2),9,-Q(1,50),Q(1,50))
    expected=Q(5697892414971465512168625462394743,228488000000000000000000000000)
    assert bern.shape==(11,5) and min(bern)==expected and expected>24000
    assert all(pol.eval(v,5).eval(0)>0 for pol in [F,as_poly(gap),*axial])
    from six_tangencies import classify
    assert classify(tuple(map(Q,BASE)),sp.Matrix([1,2,3,5]))==(2,False,-1,1,-1,1)
    print("All v>0 and all physical t in the positive-kernel family: 55 Bernstein coefficients >24000.")


if __name__=="__main__":
    verify_local_identities()
    verify_degree()
    verify_kernel_wall()
    verify_positive_kernel_family()
