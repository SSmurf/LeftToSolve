import sympy as sp
from functools import lru_cache
import sys
sys.setrecursionlimit(10000)
@lru_cache(None)
def T(n,k):
    if n==0: return 1 if k==0 else 0
    if n==1: return 1 if k==0 else 0
    return (T(n-1,k-1) if k>=1 else 0)+T(n-1,k)+T(n-2,k)
print([[T(n,k) for k in range(n+1)] for n in range(7)])
a=[T(2*n+4,n) for n in range(60)]
print(a[:11])
def rec(n): return 5*n*(n+3)*(n-1)*a[n]-2*(n-1)*(11*n+8)*(n+2)*a[n-1]-3*(3*n-1)*(3*n-2)*(n+1)*a[n-2]
print([rec(n) for n in range(2,8)], all(rec(n)==0 for n in range(2,60)))
# certificate: find R(n,y) deg<=5 with  y R' D + n y R (1+2y) - (n+3) R D = (1+y)(p0 + p1 y D + p2 y^2 D^2) * c(n)
y,n=sp.symbols('y n')
D=1-y-y**2
p0=5*n*(n+3)*(n-1); p1=-2*(n-1)*(11*n+8)*(n+2); p2=-3*(3*n-1)*(3*n-2)*(n+1)
for deg in range(3,9):
    rs=sp.symbols('r0:%d'%(deg+1))
    R=sum(rs[i]*y**i for i in range(deg+1))
    expr=sp.expand(y*sp.diff(R,y)*D+n*y*R*(1+2*y)-(n+3)*R*D-(1+y)*(p0+p1*y*D+p2*y**2*D**2))
    eqs=sp.Poly(expr,y).all_coeffs()
    sol=sp.solve(eqs,rs,dict=True)
    if sol:
        Rs=sp.factor(R.subs(sol[0])); print(deg, Rs); break
    else: print(deg,'no')
