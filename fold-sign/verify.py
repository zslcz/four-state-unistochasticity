"""Check the slope identity and enclose the Rayleigh quotients at the B_* exit."""
from itertools import combinations
from math import floor
from pathlib import Path
import sys

import sympy as sp
from mpmath import iv

RELEASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(RELEASE / "python"))
sys.path.insert(0, str(RELEASE / "checks"))
from verify_fold_notation import verify as verify_rational_fold
from verify_phase_count import sextic
from verify_radial_sections import J, STAR, t


def signed_slope_identity():
    x, u, b, d, y = sp.symbols("x u b d y")
    c, e = x*y**2 - b*y, u*y**2 - d*y
    g, k = b - 2*x*y, d - 2*u*y
    assert sp.expand(g**2 - (b*b + 4*x*c)) == 0
    assert sp.expand(g*k - (b*d + 2*x*e + 2*u*c)) == 0


def enclose(value):
    value = sp.Rational(value)
    return iv.mpf(int(value.p)) / int(value.q)


def horner(coefficients, z):
    result = iv.mpf(0)
    for coefficient in coefficients:
        result = result*z + enclose(coefficient)
    return result


def rational_bin(value):
    # Floating point only nominates a bin. The two interval tests certify it.
    n = floor(float(value.mid) * 1000)
    assert enclose(sp.Rational(n, 1000)) < value
    assert value < enclose(sp.Rational(n + 1, 1000))
    return (n, n + 1)


def exit_coordinates():
    f, _ = sextic(STAR - J)
    factors = sp.Poly(f.discriminant(), t, domain=sp.QQ).factor_list()[1]
    [(minimal, multiplicity)] = [(p, n) for p, n in factors if p.degree() == 22]
    assert multiplicity == 1
    lo, hi = sp.Rational("1.0615"), sp.Rational("1.0616")
    assert minimal.count_roots(lo, hi) == 1
    lo, hi = minimal.refine_root(lo, hi, eps=sp.Rational(1, 10**150))
    iv.dps = 180
    radius = iv.mpf([enclose(lo).a, enclose(hi).b])
    linear = next(p for p in f.subresultants(f.diff()) if p.degree() == 1)
    # xi is minus the constant coefficient divided by the leading coefficient.
    a, b = [sp.Poly(c, t, domain=sp.QQ).rem(minimal) for c in linear.all_coeffs()]
    denominator = horner(a.all_coeffs(), radius)
    assert denominator > 0 or denominator < 0
    return radius, -horner(b.all_coeffs(), radius) / denominator


def exit_readings():
    radius, x = exit_coordinates()
    B = [[enclose(J[i,j]) + radius*enclose(STAR[i,j]-J[i,j])
          for j in range(4)] for i in range(4)]
    a,b,c,d = zip(*B)
    left = [a[i]*b[i] for i in range(4)]
    right = [c[i]*d[i] for i in range(4)]
    def delta(i,j):
        return (a[i]*a[j] + b[i]*b[j] - c[i]*c[j] - d[i]*d[j])/2

    z = (x-left[0]-left[1])/2
    Z = z + delta(0,1)
    u = right[0]+right[1]+2*Z
    def coefficients(lengths, pair, diagonal, shift):
        l1,l2,l3,l4 = lengths
        rem = (l4-l1-l2-l3)/2 - pair
        lin = 2*(pair+l1)*rem
        const = l1*l2*l3-l1*rem**2-l3*pair**2
        return lin-2*diagonal*shift, const+lin*shift-diagonal*shift**2

    bG,cG = coefficients(left,z,x,0)
    bK,cK = coefficients(right,Z,u,delta(0,2))
    m = x*bK-u*bG
    assert m > 0 or m < 0
    y = (u*cG-x*cK)/m
    def gram_normal(lengths, pair, phase):
        l1,l2,l3,l4 = lengths
        w = (l4-l1-l2-l3)/2-pair-phase
        D = l1*l2-pair**2
        assert D > 0
        return [pair*w-l2*phase, pair*phase-l1*w, D, 0], D, w

    nX, DX, w = gram_normal(left,z,y)
    nY, DY, _ = gram_normal(right,Z,y+delta(0,2))
    inner = {(0,1):z, (0,2):y, (1,2):w}
    for i in range(3):
        inner[i,3] = -left[i]-sum(inner[min(i,j),max(i,j)] for j in range(3) if i != j)
    edges = list(combinations(range(4),2))
    weights = {(i,j):(a[i]*b[j]+a[j]*b[i]-2*inner[i,j])/4 for i,j in edges}
    def energy(n, complement):
        total = 0
        for i,j in edges:
            edge = tuple(sorted(set(range(4))-{i,j})) if complement else (i,j)
            total += weights[edge]*(n[i]-n[j])**2
        return total

    ex, ey = energy(nX,False), energy(nY,True)
    A,C = ex/DX, ey/DY
    assert A > 0 and C > 0
    g,k = bG-2*x*y, bK-2*u*y
    assert g > 0 or g < 0
    slope = (bG*bK+2*x*cK+2*u*cG)/(bG**2+4*x*cG)
    rx, ry = 2*nX[2]*(nX[0]-nX[1])/ex, 2*nY[2]*(nY[0]-nY[1])/ey
    assert m*(ry-rx) > 0
    assert (k/g-u/x)*(k/g-C/A) > 0
    for name, value in [('lambda',slope), ('k/g',k/g), ('u/xi',u/x), ('C/A',C/A),
                        ('g/A',rx), ('k/C',ry)]:
        print(name, rational_bin(value), '/1000')
    print('sign(xi*bK-u*bG):', 1 if m > 0 else -1)


if __name__ == "__main__":
    signed_slope_identity()
    verify_rational_fold()
    exit_readings()
