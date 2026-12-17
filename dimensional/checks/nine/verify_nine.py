"""Finite exact checks. The universal inequalities and logic are proved in the note.
Run with Python 3.11 and SymPy 1.14.0. No random sampling or floating point.
"""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
import json
from sympy import Matrix, eye, ones, Rational, I, expand, re, im

def check(ok, name):
    if not ok:
        raise ArithmeticError(name)

# Treat every upper oriented edge phase as a different Laurent indeterminate.
# A term in q has key (power of u, signed product), with Im(conj T)=-Im(T).
def edge(j,k):
    j,k=j%9,k%9
    s=(k-j)%9
    if s==0:
        raise ValueError
    if s>4:
        return -edge(k,j)
    return 9*(s-1)+j+1

def canon(T):
    T=tuple(sorted(T,key=abs))
    sign=1 if T[0]>0 else -1
    return (sum(abs(e)>27 for e in T),tuple(sign*e for e in T)),sign

def tri(i,j,k):
    return canon([edge(i,j),edge(j,k),edge(k,i)])

# A name records a triangle and its starting vertex. The primed variants
# use capital B, D, F. All 84 triangles must occur with the right orientation.
shapes=dict(a=(1,2),b=(1,3),B=(2,3),c=(3,6),d=(1,4),D=(3,4),e=(2,4),f=(4,6),F=(4,7),g=(1,5))
def term(name,j):
    k,l=shapes[name]
    return tri(j,j+k,j+l)

all_tri={tri(*ids)[0] for ids in combinations(range(9),3)}
listed={term(a,j)[0] for a in shapes for j in range(9)}
check(len(listed)==84 and all_tri==listed,'triangles')
# Each triple of (name, shift, coefficient) represents a summand for step d.
rows=[
 [('a',0,1),('a',-1,1),('b',0,1),('B',-2,1),('d',0,1),('D',-3,1),('g',0,1)],
 [('a',0,-1),('B',0,1),('b',-1,1),('e',0,1),('e',-2,1),('f',-4,1),('F',-7,1)],
 [('b',0,-1),('B',0,-1),('c',0,1),('D',0,1),('d',-1,1),('f',-6,1),('F',-4,1)],
 [('d',0,-1),('D',0,-1),('e',0,-1),('f',0,1),('F',0,1),('g',-1,1),('g',-5,1)]
]
sums=[Counter() for _ in range(4)]
for j in range(9):
    for d in range(1,5):
        actual=Counter()
        for k in range(9):
            if k in (j,(j+d)%9): continue
            t,s=tri(j,j+d,k)
            actual[t]+=s
            sums[d-1][t]+=s
        desired=Counter()
        for name,shift,a in rows[d-1]:
            t,s=term(name,j+shift)
            desired[t]+=a*s
        check(actual==desired,('Q',j,d))
lhs=Counter()
for mult,ctr in zip((1,-1,0,1),sums):
    for key,value in ctr.items(): lhs[key]+=mult*value
rhs=Counter()
for j in range(9):
    for name,a in [('a',3),('e',-3),('g',3)]:
        t,s=term(name,j)
        rhs[t]+=a*s
check(lhs==rhs,'Q1-Q2+Q4')
print('84 triangle supports, 36 local expansions and aggregate cancellation: OK')

# Exact symbolic checks after replacing Y and Z by the ideal unit monomials.
# Tuple = fourth root of unity exponent, and powers of the 9 X and 9 W phases.
def mono(k=0,indices=()):
    return (k%4,tuple(indices.count(i) for i in range(18)))
def mul(*args):
    return (sum(x[0] for x in args)%4,tuple(map(sum,zip(*(x[1] for x in args)))))
def conj(x):
    return (-x[0]%4,tuple(-v for v in x[1]))
def path(j,k):
    return mono(0,tuple((j+s)%9 for s in range(k)))
def ideal(label):
    i=abs(label)-1
    k,j=divmod(i,9)
    v=[path(j,1),mul(mono(3),path(j,2)),mul(mono(2),path(j,3)),mono(0,(j+9,))][k]
    return v if label>0 else conj(v)
P=path(0,9)
for j in range(9):
    t=mul(mono(2),path(j,4),conj(mono(0,(j+9,))))
    vals=[mono(1)]*3+[mul(mono(2),P)]+[t]*3+[mul(mono(3),P,conj(t))]*2
    for name,expected in zip('abBcdDefF',vals,strict=True):
        k,l=shapes[name]
        q=mul(*(ideal(edge(x,y)) for x,y in [(j,j+k),(j+k,j+l),(j+l,j)]))
        check(q==expected,(name,j))
print('81 signed complex monomial substitutions, including -i P conjugate(t): OK')

# Conservative scalar envelopes. N = n*u, U = u here denote upper bounds.
N=U=F(1,10**9)
eps=F(1,10**6)
delta=F(1,10**4)
check(F(6,1)/(1-3*U**2)<7 and 7+N<8 and 64*U**2<1,'row norm bounds')
check(12*54+18**2==972 and 2*(54*18+6*162)==3888,'source error')
check(972+1+41**2<20000 and 3888+216+9*41**2<20000,'target error')
check(20000*U<1 and 20000*U**2<1,'length bounds')
check(84+1<=10*9 and 8<10 and 10*N<=eps,'rescaled q error')
check(eps+2+U<3 and 6*U<delta**2,'phase saturation')
check(eps+6+4<11 and 6*delta+11*U<F(1,1000),'product')
check(2*F(1,1000)**2<F(2,1000)**2,'sign')
check(eps+2*U+12*delta+2*F(2,1000)<F(1,100),'direction')
check(2*delta+eps+U<F(1,1000),'mean upper')
check(F(4,13)>F(11,20)**2 and F(11,20)/9-F(1,100)>F(1,20),'odd count')
print('Rational error bounds and strict mean contradiction: OK')

n=9
u=Rational(1,10**10)
h=u**2
lam=n*h*h*u*u
check(lam==Rational(9,10**60) and lam<4*Rational(1,n),'weight')
ker=[0,1,-I,-1,0,0,-1,I,1]
H=Matrix(n,n,lambda j,k:ker[(k-j)%n])
Id=eye(n)
J=ones(n)/n
check(H==H.H,'Hermitian H')
def cycle(A):
    return all(A[i,j]==A[0,(j-i)%n] for i in range(n) for j in range(n))
def q(j,d):
    return im(sum(H[j,(j+d)%n]*H[(j+d)%n,k]*H[k,j] for k in range(n)))
for j in range(n):
    check([q(j,d) for d in range(1,5)]==[4,1,-2,0],'input q')
print('Hermitian template and targets (4,1,-2,0): OK')
# Solve Cayley equation with exact rational complex entries.
V=((Id+I*h*H/2)*(Id-I*h*H/2).inv(method="DM")).applyfunc(expand)
check((V.H*V-Id).applyfunc(expand)==Id*0 and cycle(V),'unitary')
B=V.applyfunc(lambda a:expand(a*a.conjugate()))
D=(1-lam)*Id+lam*J
C=(1-lam)*B+lam*J
check(B*D==C and D*B==C,'product')
for matrix in [B,D,C]:
    check(cycle(matrix) and min(matrix)>0 and matrix*ones(n,1)==ones(n,1),'positive circulant')
# W=I+(omega-1)J with |omega|^2=1, real part 1-n*lambda/2
# The second coordinate of each pair is the coefficient of i*Im(omega).
a=1-n*lam/2
b2=1-a*a
check(b2>0 and a*a+b2==1,'unit phase')
Wr=Id+(a-1)*J
check(Wr**2+b2*J**2==Id and Wr*J==J*Wr,'second unitary')
check(Wr.multiply_elementwise(Wr)+b2*J.multiply_elementwise(J)==D,'second table')
print('Two exact circulant unitary factors and product: OK. lambda =',lam)
# Direct check from the final probability table, without using the Cayley expansion.
for j in range(n):
    for d in range(1,5):
        k=(j+d)%n
        symmetric=(C[j,k]+C[k,j])/(2*h**2)
        skew=(C[j,k]-C[k,j])/(2*h**3)
        check(abs(symmetric-abs(H[j,k])**2-u**2)<=973*h**2,('S',j,d))
        check(abs(skew-q(j,d))<=4104*h**2,('T',j,d))
print('From the product itself: all 36 symmetric and 36 antisymmetric error bounds: OK.')
# Verify every bracelet with rational enclosures of square roots.
from math import isqrt
scale=10**150
for A in (C,C.T):
    for j,k in combinations(range(n),2):
        floors=[]
        for l in range(n):
            v=A[j,l]*A[k,l]
            floors.append(isqrt((int(v.p)*scale**2)//int(v.q)))
        check(2*max(floors)+1<sum(floors),'strict bracelet')
print('All 72 row/column pairs pass all strict polygon inequalities (integer enclosures).')
data={'convention':'Rows and columns start at 0. M[j,k] = first_row[(k-j) mod 9].',
      'u':str(u),'h':str(h),'lambda':str(lam),'omega_re':str(a),'omega_im_squared':str(b2),
      'U_first_row_re_im':[[str(re(v)),str(im(v))] for v in V[0,:]],
      'B_first_row':list(map(str,B[0,:])),'D_first_row':list(map(str,D[0,:])),
      'C_first_row':list(map(str,C[0,:]))}
target=Path(__file__).with_name("example9.json")
expected=json.dumps(data,indent=2)+'\n'
if target.exists():
    check(target.read_text(encoding="utf8")==expected, 'example9.json mismatch')
else:
    target.write_text(expected,encoding='utf8',newline='\n')
print('example9.json agrees with exact computation.')
