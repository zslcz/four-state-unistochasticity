"""Exact checks of the radial sign factors for a fixed reciprocal kernel."""
from math import comb

import sympy as sp
from sympy.polys.fields import field

from six_tangencies import affine_factor, edges, matrices, points, resultant_at


def linear_factors(w, z, j, diagonal):
    """Use the split (0,j)|(k,l) and the shared squared Bloch diagonal."""
    k,l = [i for i in range(4) if i not in (0,j)]
    upper,other = w[0]+w[j],w[k]+w[l]
    lower,other_lower = w[0]-w[j],w[k]-w[l]
    ratio = z[k]*z[l]/(z[0]*z[j])
    first = (upper**2-diagonal)-ratio*(other**2-diagonal)
    second = (z[0]-z[j])**2*(diagonal-lower**2)
    second -= (z[k]-z[l])**2*(diagonal-other_lower**2)/ratio
    return first,second


def phase_lengths(weights,masses,kernel):
    """Compute Mz, its gap and the squared phase lengths in an exact fraction field."""
    weighted_sum = sum(mass*value for mass,value in zip(masses,kernel))
    mz = [mass*weighted_sum for mass in masses]
    for weight,(i,j) in zip(weights,edges):
        mz[i] -= 2*weight*kernel[j]
        mz[j] -= 2*weight*kernel[i]
    gap = sum(value*entry for value,entry in zip(kernel,mz))
    lengths = [(mass**2-entry**2/gap)/4 for mass,entry in zip(masses,mz)]
    return mz,gap,lengths


def check_unit_interval(rational,sign):
    """Certify a sign on [0,1] including both endpoints by an exact change of variable."""
    degrees = []
    for part,required in ((rational.numer,sign),(rational.denom,1)):
        polynomial = sp.Poly(part.as_expr(),*rational.field.symbols)
        n = polynomial.degree()
        # Coefficients of (1+y)^n P(y/(1+y)); first and last are P(0) and P(1).
        for j in range(n+1):
            value = sum(polynomial.nth(i)*comb(n-i,j-i) for i in range(j+1))
            assert required*value>0
        degrees.append(n)
    return tuple(degrees)


def witness_data(w,z,E1,E3,witness):
    E2 = sum(mass**2 for mass in w)-E1-E3
    d = [w[0]+w[j]-1 for j in (1,2,3)]
    first = [((1+value)**2-diagonal)/4 for value,diagonal in zip(d,(E1,E2,E3))]
    p = first+list(reversed([weight-value for weight,value in zip(first,d)]))
    v = [1-mass for mass in w]
    a,gap_x,left = phase_lengths(p,w,z)
    b,gap_y,right = phase_lengths(p[::-1],v,[1/value for value in z])
    delta = {(0,j):(w[0]*w[j]+a[0]*a[j]/gap_x-v[0]*v[j]-b[0]*b[j]/gap_y)/4
             for j in (1,2)}
    raw,_ = resultant_at(witness,left,right,delta)
    triangle = 4*left[0]*left[1]-(witness-left[0]-left[1])**2
    return raw,triangle,gap_x,gap_y,p


def center_curve_certificate(w,z,lower,transition):
    fractions,t = field('t',sp.QQ)
    w = [fractions.from_expr(mass) for mass in w]
    z = [fractions.from_expr(value) for value in z]
    E3 = lower+(transition-lower)*t
    # At fixed E3 the transverse components of n1 and n2 are chosen orthogonal.
    E1 = w[0]**2+w[1]**2-(E3+w[0]**2-w[3]**2)*(E3+w[1]**2-w[2]**2)/(2*E3)
    witness = fractions.from_expr(sp.Rational(1,24))
    raw,triangle,gap_x,gap_y,_ = witness_data(w,z,E1,E3,witness)
    assert check_unit_interval(gap_x,1)==check_unit_interval(gap_y,1)==(2,1)
    assert check_unit_interval(raw,-1)==(34,26)
    assert check_unit_interval(triangle,1)==(8,6)


def check_hplus():
    _,base,z = next(point for point in points() if point[0]=='H+')
    # Two independent redistributions of complementary pairs preserve every row mass.
    a,b,E = sp.symbols('a b E')
    weights = list(sp.Matrix(base) + a*sp.Matrix([1,0,-1,-1,0,1])
                   + b*sp.Matrix([0,1,-1,-1,1,0]))
    w,M = matrices(weights)
    v,N = matrices(weights[::-1])
    assert w==matrices(base)[0] and w+v==sp.ones(4,1)
    assert sp.expand(affine_factor(weights,z))==sp.Rational(1001,12000)
    s = z.applyfunc(lambda value: 1/value)
    D = sp.prod(z)
    gap_x,gap_y = z.dot(M*z),s.dot(N*s)
    factors = (
        (32500*E-34213)*(1035125*E+8721)/44362500000,
        (70000*E-77863)*(82810000*E+827399)/7644000000000,
        (182000*E-479)*(82810000*E+131645471)/19874400000000,
    )
    for j in (1,2,3):
        e = sp.zeros(4,1)
        e[0]=e[j]=1
        diagonal = e.dot(M*e)
        assert sp.expand(diagonal-e.dot(N*e))==0
        gram_x = gap_x*diagonal-z.dot(M*e)**2
        gram_y = gap_y*diagonal-s.dot(N*e)**2
        first,second = linear_factors(w,z,j,E)
        assert sp.expand(first*second/4-factors[j-1])==0
        assert sp.expand(gram_x-D*gram_y-factors[j-1].subs(E,diagonal))==0
    lower = max((w[0]-w[3])**2,(w[1]-w[2])**2)
    transition = sp.Rational(479,182000)
    assert lower==sp.Rational(1,400) and transition-lower==sp.Rational(3,22750)
    assert transition < min((w[0]+w[3])**2,(w[1]+w[2])**2)
    center_curve_certificate(w,z,lower,transition)
    raw,triangle,_,_,p = witness_data(w,z,sp.Rational(1,2),transition,sp.Rational(1,24))
    pa,pb,pc = [p[i]*p[5-i] for i in range(3)]
    assert min(p)>0 and 4*pa*pb-(pa+pb-pc)**2>0 and raw>0 and triangle>0
    print('Verified the three factorizations on the two-parameter H+ family.')
    print('Verified f(1/24)<0 and T(1/24)>0 on the entire center curve of width 3/22750 in E3.')


if __name__=='__main__':
    check_hplus()
