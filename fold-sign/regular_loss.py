"""A regular F=0 family with a local 2 -> 0 loss and two surviving directions."""
import sympy as sp

from six_tangencies import matrices, affine_factor

Q = sp.Rational
z = sp.Matrix([8,4,3,1])
s = z.applyfunc(lambda x: 1/x)
T = [(z[0]*z[j]-z[k]*z[l])/(z[0]*z[j]+z[k]*z[l])
     for j,k,l in ((1,2,3),(2,1,3),(3,1,2))]
assert T == [Q(29,35),Q(5,7),-Q(1,5)]

# Equal probability rows 1 and 2, with F=0. The argument is linear in a=p12.
def symmetric_weights(a):
    p34 = a*z[0]*z[1]/(z[2]*z[3])
    diff = a*(z[0]-z[1])/(z[2]-z[3])
    remaining = 1-a-p34
    d2 = -remaining/(1/T[1]-1/T[2])
    p13 = (remaining/2+d2+diff)/2
    p14 = remaining/2-p13
    return [a,p13,p14,p13-diff,p14+diff,p34]

p = symmetric_weights(Q(1,32))
assert p == [Q(k,6144) for k in (192,863,1089,479,1473,2048)]
W = sp.Matrix([[1,1,0,0],[1,0,1,0],[1,0,0,1]])
V = 2*W-sp.ones(3,4)
r = V*z
rprime = V*s
w, M4 = matrices(p)
wc, N4 = matrices(p[::-1])
assert affine_factor(p,z)==0 and min(p)>0 and sum(p)==1
aa,bb,cc = [p[i]*p[5-i] for i in range(3)]
assert 4*aa*bb-(aa+bb-cc)**2>0
assert w[0]==w[1] and (M4*z)[0]==(M4*z)[1] and (N4*s)[0]==(N4*s)[1]

def block(M,k):
    P = sp.eye(3)-k*(M*k).T/k.dot(M*k)
    return M*P,P

M,N = W*M4*W.T,W*N4*W.T
X,P = block(M,r)
Y,S = block(N,rprime)
lam = r.dot(M*r)/(sp.prod(z)*rprime.dot(N*rprime))
assert lam == Q(83431,47616)
assert (lam*X-Y).diagonal()==sp.Matrix([[0,Q(35815,4063232),Q(2399605,12189696)]])
x,y=sp.symbols("x y")
step=sp.diag(x,y,-x-y)
G,K=(X+step).det(),(Y+step).det()
secondary={x:0,y:Q(1,4)}
at=lambda expr: expr.subs(secondary)
assert at(G)==at(K)==0
for A in (X,Y):
    B=A+step.subs(secondary)
    assert A[0,0]>0 and A[:2,:2].det()>0 and A.det()==0
    assert B[0,0]>0 and B[:2,:2].det()>0 and B.det()==0
    assert sp.trace(A.adjugate()*step.subs(secondary))>0
assert all(at((K-lam*G).diff(i))==0 for i in (x,y))

# Vary only the diagonal D of both Bloch blocks. All four row masses stay fixed.
E=sp.diag(1,-1,0)
dp=sp.Matrix([-1,1,0,0,1,-1])/4
tau,beta=sp.symbols("tau beta")
Ebeta=sp.diag(0,1,-1)
pvar=list(sp.Matrix(p)+tau*dp+beta*sp.Matrix([0,-1,1,1,-1,0])/4)
assert sp.expand(affine_factor(pvar,z))==0
for weights,base in ((pvar,M),(pvar[::-1],N)):
    assert (W*matrices(weights)[1]*W.T-base-tau*E-beta*Ebeta).applyfunc(sp.expand)==sp.zeros(3)
dx=P.T*E*P
dy=S.T*E*S
dG=sp.trace((X+step).adjugate()*dx)
dK=sp.trace((Y+step).adjugate()*dy)
mu=at(K.diff(x))/at(G.diff(x))
sx=-at(G.diff(y))/at(G.diff(x))
Hpar=at(dK-mu*dG)
residual=K-mu*G
Hyy=at(residual.diff(y,2)+2*sx*residual.diff(x).diff(y)+sx**2*residual.diff(x,2))
assert mu==lam and sx==Q(8,7)
assert Hpar==Q(17255,761856) and Hyy==Q(1468415,1555456)

# Direct angular check, including the selector and the derivative in the question.
v=sp.symbols("v")
n=sp.diag(v,Q(1,4),-v-Q(1,4))
def quadratic(A):
    return sum(A[i,i]*n[(i+1)%3,(i+1)%3]*n[(i+2)%3,(i+2)%3] for i in range(3))
L=sp.trace(X.adjugate()*n)
qx,qy=quadratic(X),quadratic(Y)
h=(qx-qy)/(lam-1)
psi=2*h+qx
phi=h*(h+qx)+L*n.det()
assert sp.factor(phi+Q(15,5467734016)*v**2*(570855*v**2-1795536*v+312256))==0
residual_quadratic=sp.Poly(570855*v**2-1795536*v+312256,v)
assert residual_quadratic.discriminant()>0
line=sp.Poly(sp.rem(psi,residual_quadratic.as_expr(),v),v)
A,B,C=residual_quadratic.all_coeffs()
j,k=line.nth(1),line.nth(0)
assert 2*k-B*j/A>0 and k**2-B*j*k/A+C*j**2/A>0
assert L.subs(v,0)==psi.subs(v,0)==Q(595,333724)
assert phi.subs(v,0)==phi.diff(v).subs(v,0)==0 and phi.diff(v,2).subs(v,0)!=0
def direction_variation(E):
    dx,dy=P.T*E*P,S.T*E*S
    dl=lam*(r.dot(E*r)/r.dot(M*r)-rprime.dot(E*rprime)/rprime.dot(N*rprime))
    dh=(quadratic(dx)-quadratic(dy)-h*dl)/(lam-1)
    dAdj=(X+dx).adjugate()-X.adjugate()-dx.adjugate()
    return (2*h+qx)*dh+h*quadratic(dx)+sp.trace(dAdj*n)*n.det()
phip=direction_variation(E)
angular_ratio=phip.subs(v,0)/phi.diff(v,2).subs(v,0)
assert angular_ratio==sx**2*Hpar/Hyy==Q(952,30381)
assert phi.diff(v,2).subs(v,0)==-Q(73185,42716672)
phib=direction_variation(Ebeta)
assert phib.subs(v,0)==0
assert -phib.diff(v).subs(v,0)/phi.diff(v,2).subs(v,0)==-Q(4096,30381)
assert (lam-1)*(X[1,1]-X[2,2])!=0
assert G.diff(x).subs({x:0,y:0})!=0 and (lam*X-Y)[1,1]!=0

# Two simple physical intersections remain on both sides of the collision.
other=12178240*y**2-1795536*y+14637
xother=Q(19516,190285)
constant=sp.cancel(sp.resultant(G,K,x)/(y**2*(4*y-1)**2*other))
assert constant.is_Rational and constant!=0
for det in (G,K):
    multiple=sp.cancel(det.subs(x,xother)/other)
    assert multiple.is_Rational and multiple!=0
detJ=G.diff(x)*K.diff(y)-G.diff(y)*K.diff(x)
assert sp.gcd(detJ.subs(x,xother),other)==1
for lo,hi in ((Q(0),Q(1,100)),(Q(13,100),Q(14,100))):
    assert other.subs(y,lo)*other.subs(y,hi)<0
    for A in (X,Y):
        A1=(A+step).subs(x,xother)
        minor=A1[:2,:2].det()
        assert A1[0,0]>0 and sp.degree(minor,y)<=1 and min(minor.subs(y,lo),minor.subs(y,hi))>0
print("L, psi, angular ratio:",L.subs(v,0),psi.subs(v,0),angular_ratio)
print("Verified regular F=0 collision; 4, 3, 2 distinct effective directions at tau<0, =0, >0 locally.")
