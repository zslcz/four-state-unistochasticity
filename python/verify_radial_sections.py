"""Exact sign-invariant radial cells for three specified four-state directions."""
from itertools import permutations, product

import sympy as sp

from search_full_dimension import exact_member


x, t = sp.symbols("x t")
Q = sp.Rational
J = sp.ones(4) / 4
W = sp.Matrix([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]]) / 2
STAR = sp.Matrix([[116,169,8,148],[113,100,212,16],[68,136,185,52],[144,36,36,225]]) / 441
FOLD_U = sp.Matrix([[35,-80,54-40*sp.I,-30+72*sp.I],[120,15,48*sp.I,36],
                    [-10,100,54-4*sp.I,-3+72*sp.I],[-50,-40,27+88*sp.I,66+36*sp.I]]) / 135
CYCLE = sp.diag(sp.Matrix([[1,1,0],[0,1,1],[1,0,1]]) / 2, 1)


def identities(B):
    P = lambda expr: sp.Poly(expr, x, t, domain=sp.QQ)
    a,b,c,d = [[P(B[i,j]) for i in range(4)] for j in range(4)]
    left, right = [u*v for u,v in zip(a,b)], [u*v for u,v in zip(c,d)]
    def delta(i,j):
        return (a[i]*a[j]+b[i]*b[j]-c[i]*c[j]-d[i]*d[j])*Q(1,2)
    X = P(x)
    u = X+right[0]+right[1]-left[0]-left[1]+2*delta(0,1)
    def tri(z,a,b):
        return 4*z*a-(z+a-b)**2
    ts = [tri(X,*left[:2]),tri(X,*left[2:]),tri(u,*right[:2]),tri(u,*right[2:])]
    center = -(X+left[0]-left[1])*(X+left[2]-left[3])*u
    center += (u+right[0]-right[1])*(u+right[2]-right[3])*X+4*X*u*delta(0,2)
    L, R = u**2*ts[0]*ts[1], X**2*ts[2]*ts[3]
    F = ((center**2-L-R)**2-4*L*R).as_expr()
    zero_gcds = [sp.gcd((g[0]-g[1]).as_expr(),(g[2]-g[3]).as_expr()) for g in (left,right)]
    return F, [v.as_expr() for v in (X,u,*ts)], zero_gcds


def rational_interval_polynomial(expr, variable, lo, hi):
    """Horner interval extension over an exact rational interval."""
    lower = upper = 0
    for c in sp.Poly(expr,variable).all_coeffs():
        bounds = (lower*lo,lower*hi,upper*lo,upper*hi)
        lower,upper = min(bounds)+c,max(bounds)+c
    return lower,upper


def witness_rectangle(f, tests, xlo, xhi, tlo, thi):
    left = rational_interval_polynomial(f.subs(x,xlo),t,tlo,thi)
    right = rational_interval_polynomial(f.subs(x,xhi),t,tlo,thi)
    assert left[1]<0<right[0] or right[1]<0<left[0]
    for g in tests:
        lower = upper = 0
        for c in sp.Poly(g,x).all_coeffs():
            p,q = rational_interval_polynomial(c,t,tlo,thi)
            bounds = [lower*xlo,lower*xhi,upper*xlo,upper*xhi]
            lower,upper = min(bounds)+p,max(bounds)+q
        assert lower>0


def factors(expr):
    return sp.factor_list(expr)[1]


def gram_determinant(lengths, pair, axis):
    a,b,c,d = lengths
    other = (d-a-b-c)/2-pair-axis
    return sp.expand(a*b*c+2*pair*axis*other-a*other**2-b*axis**2-c*pair**2)


def sign_variations(sequence):
    signs = [sp.sign(c) for c in sequence if c]
    return sum(a!=b for a,b in zip(signs,signs[1:]))


def trace_signature(f, weight):
    """Trace form on Q[x]/f in the power basis, via Newton sums."""
    coeffs = f.monic().all_coeffs()
    n = f.degree()
    w = sp.Poly(weight,x)
    sums = [sp.Integer(n)]
    for k in range(1,2*n-1+w.degree()):
        moment = -sum(coeffs[j]*sums[k-j] for j in range(1,min(n,k-1)+1))
        if k<=n:
            moment -= k*coeffs[k]
        sums.append(moment)
    H = sp.Matrix(n,n,lambda i,j:sum(w.nth(k)*sums[i+j+k] for k in range(w.degree()+1)))
    coeff = H.charpoly().all_coeffs()
    return sign_variations(coeff)-sign_variations([(-1)**i*c for i,c in enumerate(coeff)])


def reduced_count(B):
    F,tests,degens = identities(B)
    assert all(g!=0 for g in degens)
    y = sp.Symbol("y")
    a,b,c,d = [list(B.col(j)) for j in range(4)]
    l = [u*v for u,v in zip(a,b)]
    h = [u*v for u,v in zip(c,d)]
    delta = lambda i,j:(a[i]*a[j]+b[i]*b[j]-c[i]*c[j]-d[i]*d[j])/2
    z = (x-l[0]-l[1])/2
    G = gram_determinant(l,z,y)
    K = gram_determinant(h,z+delta(0,1),y+delta(0,2))
    eliminant = sp.resultant(G,K,y)
    assert sp.expand(F-256*x**2*tests[1]**2*eliminant)==0
    f = sp.Poly(eliminant,x)
    assert f.degree()==6 and f.gcd(f.diff()).degree()==0
    assert all(sp.resultant(eliminant,g,x)!=0 for g in tests)
    assert l[0]!=l[1] and h[0]!=h[1] and sp.resultant(tests[1],tests[2],x)!=0
    strict_count = single_count = 0
    for (lo,hi),ids in sp.polys.polytools.intervals([eliminant,*tests],strict=True):
        if 0 not in ids:
            continue
        assert len(ids)==1
        signs = [sp.sign(g.subs(x,(lo+hi)/2)) for g in tests]
        strict_count += int(all(a==1 for a in signs))
        single_count += int(signs[2]==1)
    assert single_count==strict_count
    sig1,sigT = trace_signature(f,1),trace_signature(f,tests[2])
    assert 2*strict_count==sig1+sigT and exact_member(B)==(strict_count>0)
    return strict_count,sig1,sigT


def check_counts(fold):
    for name,B,values in (
        ("star",STAR,("1","1.05060","1.05080","1.0615","1.0616")),
        ("fold",fold,(".9999","1.0001","1.00035","1.00050")),
    ):
        for value in values:
            n,a,b = reduced_count(J+Q(value)*(B-J))
            print("one-interval count",name,value,n,"signatures",a,b)


def sign_certificates():
    """Exact inside witness and strict positive Gram certificate on the B_* ray."""
    inner = J+Q("1.0615")*(STAR-J)
    F,tests,_ = identities(inner)
    probe = Q(1,64)
    assert tests[2].subs(x,probe)>0 and F.subs(x,probe)<0
    outer = J+Q("1.07")*(STAR-J)
    assert reduced_count(outer)[0]==0
    F,tests,_ = identities(outer)
    f = sp.cancel(F/(256*x**2*tests[1]**2))
    center = sum(outer[i,0]*outer[i,1] for i in range(2))
    radius = Q(1,6)
    z = sp.Symbol("z")
    weight = sp.expand(tests[2].subs(x,center+radius*z)/radius**2)
    p = sp.Poly(f.subs(x,center+radius*z),z)
    p = sp.Poly(p.as_expr()/max(map(abs,p.all_coeffs())),z)
    # A symmetric 4x4 and a 3x3 Gram matrix, upper triangles in row order.
    entries = [(tag,i,j) for tag,n in ((0,4),(1,3)) for i in range(n) for j in range(i,n)]
    columns = []
    for tag,i,j in entries:
        term = sp.Poly((weight if tag else 1)*(2 if i!=j else 1)*z**(i+j),z)
        columns.append(sp.Matrix([term.nth(k) for k in range(7)]))
    equation = sp.Matrix.hstack(*columns)
    rhs = sp.Matrix([p.nth(k) for k in range(7)])
    pivot = list(equation.rref()[1])
    free = [i for i in range(16) if i not in pivot]
    assert free==[4,5,7,10,11,12,13,14,15]
    nums = [1300738415494790237,4406116516717789703,14925262856566322191,
            17840193230361121413,40601654133366637945,23052379439818479050,
            92403389194241337461,52463822834260651916,29787356615229269537]
    vals = sp.zeros(16,1)
    for i,n in zip(free,nums):
        vals[i]=Q(n,10**20)
    for i,entry in zip(pivot,equation[:,pivot].inv()*(rhs-equation*vals)):
        vals[i]=entry
    assert equation*vals==rhs
    mats = [sp.zeros(4),sp.zeros(3)]
    for entry,(tag,i,j) in zip(vals,entries):
        mats[tag][i,j]=mats[tag][j,i]=entry
    assert all(A[:k,:k].det()>0 for A in mats for k in range(1,A.rows+1))
    print("Rational sign certificates: negative at x=1/64 for t=1.0615; all seven coefficient equations and seven positive principal determinants for t=1.07.")


def additional_witnesses(B, cuts):
    """Find and certify brackets in a regular phase representation at every cut."""
    charts = []
    for indices in ((0,1,2,3),(0,2,1,3),(0,3,1,2)):
        F,tests,_ = identities(B[:,list(indices)])
        charts.append((F,tests,indices))
    for tlo,thi,_,_ in cuts:
        sample = Q(round((tlo+thi)*10**10/2),10**10)
        found = False
        for F,tests,indices in charts:
            roots = sp.polys.polytools.intervals(F.subs(t,sample),eps=Q(1,10**12))
            for (a,b),mult in roots:
                if mult!=1 or a<=0:
                    continue
                center = Q(round((a+b)*10**8/2),10**8)
                for radius in (Q(1,10**5),Q(1,10**6),Q(1,10**7)):
                    xlo,xhi = center-radius,center+radius
                    try:
                        witness_rectangle(F,tests,xlo,xhi,tlo,thi)
                    except AssertionError:
                        continue
                    print("strict bracket",round(float(tlo),10),indices,xlo,xhi)
                    found = True
                    break
                if found:
                    break
            if found:
                break
        assert found, ("missing strict bracket",tlo,thi)


def section(name, endpoint, bracket, degree, exceptional=()):
    B = J+t*(endpoint-J)
    limit = min(Q(1,4)/(Q(1,4)-v) for v in endpoint if v<Q(1,4))
    F,tests,degens = identities(B)
    for g in degens:
        assert not [z for z in sp.polys.polytools.real_roots(g) if 0<z<limit]
    main = []
    for g,_ in factors(F):
        if not sp.degree(g,x):
            assert not [z for z in sp.polys.polytools.real_roots(g) if 0<z<limit]
        elif not any(sp.rem(v,g,x)==0 for v in tests[:2]):
            main.append(g)
    assert len(main)==1
    f = main[0]
    projected = [sp.Poly(f,x).LC(),sp.discriminant(f,x),*[sp.resultant(f,g,x) for g in tests]]
    critical = {}
    for j,value in enumerate(projected):
        assert value!=0
        for g,e in factors(value):
            critical.setdefault(g,[]).append((j,e))
    # Joint isolation separates roots even when they come from different factors.
    roots = sp.polys.polytools.intervals(list(critical),eps=Q(1,10**22),inf=0,sup=limit,strict=True)
    cuts = [(sp.S.Zero,sp.S.Zero,None,[])]
    for (a,b), indices in roots:
        if a==b and a in (0,limit):
            continue
        assert 0<a<=b<limit and len(indices)==1
        g = list(critical)[next(iter(indices))]
        cuts.append((a,b,g,critical[g]))
    cuts.append((limit,limit,None,[]))
    values = []
    for (_,b,_,_),(c,_,_,_) in zip(cuts,cuts[1:]):
        assert b<c
        sample = (b+c)/2
        values.append(exact_member(B.subs(t,sample)))
    assert values==[True]*(len(values)-1)+[False]
    a,b,g,sources = cuts[-2]
    assert bracket[0]<=a<=b<=bracket[1] and sp.degree(g,t)==degree
    assert cuts[-3][1]<bracket[0] and bracket[1]<limit
    assert not exact_member(B.subs(t,limit))
    # Every interior cut has a feasible cell to its left. Closedness fills all of them.
    if name!="cycle":
        assert sources==[(1,1)]  # Only a simple discriminant zero at the true terminal fold.
    if exceptional:
        inside = [cut for cut in cuts[1:-2] if cut[0]>1]
        assert len(inside)==len(exceptional)
        for (a0,b0,_,_), (x0,x1) in zip(inside,exceptional):
            witness_rectangle(f,tests,Q(x0),Q(x1),a0,b0)
            print("star strict bracket",float(a0),Q(x0),Q(x1))
    print(name, "degree in x",sp.degree(f,x),"bistochastic endpoint",limit)
    print("cells",[(round(float(cut[0]),10),value) for cut,value in zip(cuts,values)])
    print("terminal radius in",bracket,"minimal polynomial degree",degree)
    print("terminal polynomial, coefficients from highest degree:",sp.Poly(g,t).all_coeffs())
    if name=="cycle":
        assert sp.factor(sp.discriminant(f,x)+64*(t-1)**2*(t+2)*(3*t-2))==0
    if name=="fold":
        M = W.T*endpoint*W
        assert sp.prod(M[i,i] for i in range(3))>0
        additional_witnesses(B,cuts[1:-2])
    return cuts


def boxes_and_solid_angle():
    center = W.T*STAR*W
    assert 441*center==sp.Matrix([[57,8,-48],[48,-64,-57],[24,-137,192]])
    error = Q(4,100000)
    assert (min(map(abs,center))-error)/(max(map(abs,center))+error)>Q(1,100)
    allowed = 0
    for signs in product((-1,1), repeat=9):
        allowed += any(sp.prod(signs[3*i+p[i]] for i in range(3))>0 for p in permutations(range(3)))
    assert allowed==496
    area = 2*sp.pi**Q(9,2)/sp.gamma(Q(9,2))
    assert sp.simplify(Q(allowed,512)*area-31*sp.pi**4/105)==0
    print("Endpoint boxes and all their nonzero radial directions disjoint; allowable solid angle 31*pi^4/105.")


if __name__=="__main__":
    boxes_and_solid_angle()
    section("star",STAR,(Q("1.0615389455"),Q("1.0615389456")),22,
            ((".01047",".01049"),(".01103",".01104"),(".01105",".01106")))
    assert (FOLD_U.H*FOLD_U).applyfunc(sp.expand)==sp.eye(4)
    fold = FOLD_U.multiply_elementwise(FOLD_U.conjugate()).applyfunc(sp.expand)
    section("fold",fold,(Q("1.0004707381"),Q("1.0004707382")),21)
    section("cycle",CYCLE,(Q(2,3),Q(2,3)),1)
    check_counts(fold)
    sign_certificates()
