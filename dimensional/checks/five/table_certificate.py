"""Second check, using only the standard library and the exact submitted tables.

The obstruction tests on C do not use the Cayley formula or how B was found.
Logical inputs: the K,L identities in checks/README.md, rephasing and Section 4.
No floating-point test is used.
"""
from fractions import Fraction as F
from pathlib import Path
from math import prod
import json

def check(cond):
    if not cond:
        raise ArithmeticError('certificate check failed')

data = json.loads(Path(__file__).with_name('example5.json').read_text(encoding='utf8'))
def read(name):
    return [[F(v) for v in row] for row in data[name]]
h,u,lam = map(F,(data['h'],data['u'],data['lambda']))
R,J,B,C = map(read,('U_real','U_imag','B','C'))
N = range(5)
check(0 < h and 0 < lam < 1 and 0 < u <= F(2,10**6))
for i in N:
    check(sum(C[i]) == 1 and sum(row[i] for row in C) == 1)
    for j in N:
        check(sum(R[k][i]*R[k][j] + J[k][i]*J[k][j] for k in N) == int(i==j))
        check(sum(R[k][i]*J[k][j] - J[k][i]*R[k][j] for k in N) == 0)
        check(B[i][j] == R[i][j]**2 + J[i][j]**2 > 0)
        check(C[i][j] == (1-lam)*B[i][j] + lam/5 > 0)
print('An exact unitary realizes B. C is the prescribed mixture. Both tables are positive.')

# Only use C,h,u from now on. For any lift, after rephasing its diagonal,
# T bounds ||L||, and sqrt(2T) bounds ||K|| in the notation of checks/README.md.
T = sum(C[i][j] for i in N for j in N if i!=j)/h**2
check(2*T < 7**2)
def target(i,j):
    return u if {i,j} == {0,1} else F(1)
err = {}
for i in N:
    for j in N:
        if i==j: continue
        S=(C[i][j]+C[j][i])/(2*h**2)
        lo,hi=S-h**2*T**2,S
        r=target(i,j)
        check(lo>0)
        # |K_ij|^2 belongs to [lo,hi]. Factor the difference of squares.
        err[i,j]=max(abs(lo-r*r),abs(hi-r*r))/r

eta=F(1,10000)
for a,b,q in ((1,3,2),(1,5,-2),(3,4,2),(3,5,1),(1,2,0)):
    i,j=a-1,b-1
    D=(C[i][j]-C[j][i])/(2*h**3)
    bound=abs(D-q)+7*h*h*T*T
    for k in N:
        if k in (i,j): continue
        edges=[(i,j),(j,k),(k,i)]
        # Upper bound on the absolute change of a product of three magnitudes.
        bound+=prod(target(*e)+err[e] for e in edges)-prod(target(*e) for e in edges)
    check(bound < eta*u)
    upper=bound*10**9/u
    print(f'Q{a}{b}: error divided by u < {(upper.numerator//upper.denominator)+1} / 10^9')
# Check the numerical implications in the five-phase lemma.
check(2*(1+eta)*u < F(3,1000)**2)
check(eta*u+5*F(3,1000)<F(2,100))
check(1-F(2,100)**2 > F(99,100)**2)
check(2*F(2,100) <= F(1,5)**2)
check(eta+F(1,5)<F(21,100))
check(1-F(21,100)**2>F(97,100)**2)
check(F(97,100)*(F(99,100)-F(1,5))-3*F(21,100)>eta)
print('All five bounds force the incompatible phase constraints in Section 4.')
