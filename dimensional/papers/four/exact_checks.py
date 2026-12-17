"""Exact checks for the rank-one radius, two-row mixing and block transport.
Run with Python 3 and SymPy. No sampling, no Lean invocation.
"""
import sympy as s
from sympy import Matrix as M, Rational as R

def check(expr):
    if isinstance(expr, s.MatrixBase):
        for entry in expr:
            check(entry)
    elif s.cancel(expr) != 0:
        raise ValueError(s.factor(expr))

W = M([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])/2
check(W.T*W-s.eye(3))
k,t,u,v,w,p,r = s.symbols('k t u v w p r')
x = M([1,1,k])
d = t*x
Z = M([[0,d[2],d[1]],[d[2],0,d[0]],[d[1],d[0],0]])
X = s.diag(u,v,w)+Z-3*d*d.T
Y = s.diag(u,v,w)-Z+d*d.T

def reduce_uv(expr):
    pol,rem,syms = s.symmetrize(expr,u,v,formal=True)
    check(rem)
    return pol.subs({syms[0][0]:1-w,syms[1][0]:p})

f,g = [reduce_uv(A.det()) for A in (X,Y)]
check((f-g)/(4*t**2) - (k**4*t**2-k**2*p-4*k**2*t**2+2*k*t+w**2-w))
p0 = s.solve(f-g,p)[0]
check(k**2*f.subs(p,p0)-(w-k*t)**2*(w+2*k*t-1))
gap = k-(4-k**2)*t
check(((1-w)**2-4*p0).subs(w,k*t)-(1-3*k*t)*gap/k)
for A,c in ((X,3),(Y,1)):
    check(reduce_uv(A[:2,:2].det()).subs(p,p0).subs(w,k*t)-t*(1-c*k*t)**2/k)
    check(A.det().subs({u:(1-k*t)/2,v:(1-k*t)/2,w:k*t}).subs(t,k/(4-k**2)))
check((p0-k**2*t**2).subs(w,1-2*k*t))
check(X.extract([0,2],[0,2]).det().subs({u:k*t,w:1-2*k*t})-t*(1-3*k*t)*gap)
print("Rank-one radius: both branches and endpoint identities verified.")

T = s.eye(4)
T[:2,:2] = M([[1-r,r],[r,1-r]])
check(W.T*T*W*x.subs(k,r*(1-r))-M([1,(1-r)*(1-r**2),-r**2*(2-r)]))
B = s.ones(4)/4 + W*d*s.ones(1,3)*W.T
ex = {k:R(1,4), t:R(4,63),u:R(31,63),v:R(31,63),w:R(1,63)}
check(126*B.subs(ex)-M([[45,27,27,27],[30,32,32,32],[30,32,32,32],[21,35,35,35]]))
for A,a,b in ((X,1890,1980),(Y,1986,2016)):
    check((63**2*A.subs(ex)).charpoly(r).as_expr()-r*(r-a)*(r-b))
print("Mixing: symbolic sign factors and the rational example verified.")

a,b,c,d0,h,e,z,kap = s.symbols('a b c d h e z kap')
def K(a,b,c,d,h):
    m = (a+c-b-d)**2 + 4*(a*b+c*d)
    return M([[4*a*b,(h-m)/2],[(h-m)/2,4*c*d]])
def mix(x):
    return t*x+(1-t)/4
h1 = t*t*h+t*(1-t)*(kap+e)+(1-t)**2*z
off = (kap+e-a-b-c-d0)/2
D = M([[a+b,off],[off,c+d0]])
E = M([[R(1,4),(z-R(1,2))/2],[(z-R(1,2))/2,R(1,4)]])
check(K(mix(a),mix(b),mix(c),mix(d0),h1)-t*t*K(a,b,c,d0,h)-t*(1-t)*D-(1-t)**2*E)
print("Block inequality: matrix transport identity verified.")
print("All checks passed. Symbolic equalities only. SymPy", s.__version__)
