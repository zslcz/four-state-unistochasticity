"""Exact audit for the five-mode obstruction. No numerical optimization.

Run: python verify_vertex.py
Use --emit to write the rational matrices to example5.json next to this file.
The estimates for arbitrary possible lifts are proved in the text. The
calculation below audits the formulae, constants and one rational instance.
"""
import json
import sys
from pathlib import Path
import sympy as s

I, R, mat = s.I, s.Rational, s.Matrix

def require(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)

def zero(expr):
    return s.cancel(s.expand(expr)) == 0

def equal(A, B, label):
    require(A.shape == B.shape and all(zero(v) for v in A-B), label)

def prob(U):
    return U.applyfunc(lambda z: s.cancel(z * s.conjugate(z)))

def imag(z):
    return s.expand((z - s.conjugate(z))/(2*I))

def current(H):
    # Matrix-square version, with the conjugation on the squared matrix.
    return H.multiply_elementwise((H*H).conjugate()).applyfunc(imag)

def cycles(H):
    # Independent sum of flows on increasing triples: i -> j -> k -> i.
    Q = s.zeros(H.rows)
    for i in range(H.rows):
        for j in range(i+1,H.rows):
            for k in range(j+1,H.rows):
                v = imag(H[i,j]*H[j,k]*H[k,i])
                for a,b in ((i,j),(j,k),(k,i)):
                    Q[a,b] += v
                    Q[b,a] -= v
    return Q

H = mat([[0,0,1,1,1],[0,0,1,I,1],[1,1,0,I,I],
         [1,-I,-I,0,I],[1,1,-I,-I,0]])
Q = mat([[0,0,2,0,-2],[0,0,1,0,-1],[-2,-1,0,2,1],
         [0,0,-2,0,2],[2,1,-1,-2,0]])
equal(H,H.H,'H Hermitian')
equal(current(H),Q,'target matrix-square currents')
equal(cycles(H),Q,'target oriented currents')
require(s.trace(H*H)==18, 'Frobenius norm')
require(max(sum(abs(H[i,j]) for j in range(5)) for i in range(5)) <= 4, 'row norm')
print("Target current matrix and all ten oriented triples: OK")

z,b,c,x,y,w = s.symbols("z b c x y w", complex=True)
u = s.Symbol('u',real=True)
bar = s.conjugate
G = mat([[0,u*z,1,1,1],[u*bar(z),0,1,b,c],[1,bar(1),0,x,y],
         [1,bar(b),bar(x),0,w],[1,bar(c),bar(y),bar(w),0]])
F = cycles(G)
equal(F,current(G),'formal cycle identity')
for i,j,formula in [(1,2,u*imag(z*(1+b+c))),
                    (1,3,imag(x+y-u*z)),
                    (1,5,-imag(y+w+u*z*c)),
                    (3,4,imag(x*(1+bar(b)+w*bar(y)))),
                    (3,5,imag(y*(1+bar(c)+bar(w*x))))]:
    require(zero(F[i-1,j-1]-formula), f'orientation {i}{j}')
print("Five formulae for arbitrary candidate phases: OK")

# Global error budget. For n>=5 and 0<h<=u^2, u<=1/(10^5*n).
umax = R(1,500000)
eta = R(1,10000)
require(2*18 + 2 <= 38 and 38 < 7**2, 'lift norm')
require(2*4*16+8**2 <= 192 and 2*(16*8+4*32) <= 512, 'Cayley errors')
require(192+1+19**2 <= 4000 and 512+64+7*19**2 <= 4000, 'lift errors')
require(4000*umax < 1 and 4000*umax**2 <= 1, 'length errors')
require(36+1 <= 10*5 and 8<=10 and R(10,10**5)==eta,'normalization')
require(2*(1+eta)*umax < R(3,1000)**2,'first three phases')
require(5*R(3,1000)+eta*umax < R(2,100),'next two phases')
require(1-R(2,100)**2 > R(99,100)**2 and 2*R(2,100)==R(1,5)**2,'b,c')
require(R(1,5)+eta < R(21,100) and 1-R(21,100)**2 > R(97,100)**2,'z')
margin=R(97,100)*(R(99,100)-R(1,5))-3*R(21,100)
require(margin > R(1,10) > eta, 'contradiction')
print("Rational error budget: OK. Lower bound",margin,"versus upper bound",eta)

# Exact example. Each matrix entry is rational or a Gaussian rational.
u=R(1,10**6)
h=u**2
lam=5*h**2*u**2
E=s.eye(5)
U=((E+I*h*H/2)*(E-I*h*H/2).inv()).applyfunc(s.cancel)
equal(U.H*U,E,'unitarity of source')
B=prob(U)
C=(1-lam)*B+lam*s.ones(5)/5
for M in (B,C):
    equal(M*s.ones(5,1),s.ones(5,1),'row sums')
    equal(M.T*s.ones(5,1),s.ones(5,1),'column sums')
    require(min(M)>0,'strict positivity')
K=(U-U.H)/(2*I*h)
L=(2*E-U-U.H)/(2*h*h)
equal(2*L,K*K+h*h*L*L,'exact unitary identity')
equal(K,H*(E+h*h*H*H/4).inv(),'Cayley K')
equal(L,H*H*(E+h*h*H*H/4).inv()/2,'Cayley L')
for a in range(5):
    for b in range(5):
        if a==b: continue
        S=(B[a,b]+B[b,a])/(2*h*h)
        D=(B[a,b]-B[b,a])/(2*h**3)
        require(zero(S-abs(K[a,b])**2-h**2*abs(L[a,b])**2),'exact symmetric identity')
        require(zero(D-2*imag(K[a,b]*L[b,a])),'exact skew identity')
        require(abs(S-abs(H[a,b])**2)<=192*h*h,'source symmetric error')
        require(abs(D-Q[a,b])<=512*h*h,'source skew error')
        require(abs((C[a,b]+C[b,a])/(2*h*h)-abs(H[a,b])**2-u*u)<=193*h*h,'target S')
        require(abs((C[a,b]-C[b,a])/(2*h**3)-Q[a,b])<=576*h*h,'target D')
print("Positive rational 5 by 5 tables: OK. Exact mixing weight",lam)
if "--emit" in sys.argv:
    def data(M):
        return [[str(v) for v in row] for row in M.tolist()]
    doc={'comment':'Exact entries. I is the imaginary unit. C=(1-lambda)*B+lambda*J5.',
         'u':str(u),'h':str(h),'lambda':str(lam),'H':data(H),
         'U_real':data(U.applyfunc(s.re)), 'U_imag':data(U.applyfunc(s.im)),
         'B':data(B),'C':data(C)}
    Path(__file__).with_name("example5.json").write_text(json.dumps(doc,indent=2)+"\n",encoding="utf8",newline="\n")
