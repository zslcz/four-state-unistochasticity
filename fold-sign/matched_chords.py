"""Exact checks at the archived paired-kernel contact, including its first variation."""
import sympy as sp

from six_tangencies import affine_factor, matrices


Q = sp.Rational
p = tuple(Q(a, 100) for a in (14, 16, 18, 17, 19, 16))
z = sp.Matrix([1, -1, 2, -2])
v = z.applyfunc(lambda a: 1/a)
one = sp.ones(4, 1)
W = sp.Matrix([[1, 1, 0, 0], [1, 0, 1, 0], [1, 0, 0, 1]])


def block(weights, kernel, velocity):
    _, M = matrices(weights)
    h = M*kernel
    dh = M*velocity
    gap = kernel.dot(h)
    X = W*(M-h*h.T/gap)*W.T/4
    dX = W*((h*h.T)*(2*velocity.dot(h))/gap**2-(h*dh.T+dh*h.T)/gap)*W.T/4
    return gap, X, dX


speed = 2*one/3
gap_x, X, dX = block(p, z, speed)
gap_y, Y, dY = block(p[::-1], v, -2*v.applyfunc(lambda a: a**2)/3)
lam = gap_x/(sp.prod(z)*gap_y)
assert affine_factor(p, z) == 0 and dX == sp.zeros(3)
assert lam == Q(7825, 7816)
assert 1563200*(lam*X-Y).diagonal() == sp.Matrix([[-300, -3, -27]])
triangle = [(2*Y[i,i]-(lam+1)*X[i,i])/(lam-1) for i in range(3)]
a1, a2, a3 = triangle
assert 4*a1*a2-(a1+a2-a3)**2 == -Q(158592792,1530765625)

s,t = sp.symbols('s t')
step = sp.diag(s,t,-s-t)
G = (X+step).det()
K = (Y+step).det()
gamma = 4153300*s**2-149062*s-55775
assert sp.resultant(G, K, t).factor() == (
    81*s**2*gamma**2 / 1496228025616000000000000).factor()

# Eliminate t^2 without losing the simple zero of gamma.
L = 8*t-s
identity = sp.cancel(((X[0,0]+s)*K-(Y[0,0]+s)*G)/(gamma*L))
assert identity != 0 and identity.is_Rational

lo, hi = -Q(9933,100000), -Q(9931,100000)
assert gamma.subs(s,lo)>0>gamma.subs(s,hi)


def sign_at_negative_root(polynomial):
    line = sp.rem(polynomial, gamma, s)
    signs = [sp.sign(line.subs(s, edge)) for edge in (lo, hi)]
    assert signs[0] == signs[1] and signs[0] != 0
    return signs[0]


assert sign_at_negative_root(X[0,0]+s) == 1
assert sign_at_negative_root(Y[0,0]+s) == 1
assert [sign_at_negative_root(G.subs(t, u)) for u in (0,-s/2,-s)] == [-1,1,-1]

# For the regular F=0 path, the first velocities of the two projected
# intersections differ at both conjugate roots of gamma.
dK = sp.trace((Y+step).adjugate()*dY)
remainder = sp.Poly(sp.rem(dK, G, t),t)
Lpoly = sp.Poly(L,t)
minor = (remainder.nth(1)*Lpoly.nth(0)-remainder.nth(0)*Lpoly.nth(1))
numer, denom = sp.cancel(minor).as_numer_denom()
assert sp.gcd(numer, gamma) == sp.gcd(denom, gamma) == 1
assert sp.gcd(gamma, sp.discriminant(G,t)) == 1
print('Verified: three negative differences, two transverse PSD chords, and splitting along F=0.')
