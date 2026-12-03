import sympy as sp
from functools import lru_cache
N=60
# T triangle
rows=[[1],[1,0,1]]
for m in range(2,2*N+2):
    p=rows[-1]; L=len(p)+2
    rows.append([ (p[k] if k<len(p) else 0)+(p[k-1] if 1<=k and k-1<len(p) else 0)+(p[k-2] if 2<=k and k-2<len(p) else 0) for k in range(L)])
a=[rows[2*n][n] for n in range(N)]
print(a[:8])
def rec184(n): 
    return 33*n*(3*n-1)*(3*n-2)*a[n]+11*(2047*n**3-10725*n**2+17192*n-8520)*a[n-1]+9*(-4397*n**3-10169*n**2+110500*n-145368)*a[n-2]-54*(2*n-5)*(5353*n**2-33313*n+53904)*a[n-3]-115668*(2*n-5)*(2*n-7)*(n-4)*a[n-4]
print([rec184(n) for n in range(0,N)][:12], all(rec184(n)==0 for n in range(4,N)))
b=[0]+[rows[2*n][n-1] for n in range(1,N)]
print(b[:8])
def rec187(n):
    return 12*n*(1573*n-2085)*(3*n-1)*(3*n+1)*b[n]+(259519*n**4-6550685*n**3+19840883*n**2-20466403*n+6720078)*b[n-1]-54*(2*n-3)*(63141*n**3-343882*n**2+645379*n-388606)*b[n-2]-324*(n-3)*(4693*n-5417)*(2*n-3)*(2*n-5)*b[n-3]
print([rec187(n) for n in range(0,10)], all(rec187(n)==0 for n in range(4,N)))
# series check: v = X(1+v^2+v^4), A = 1/(1-X(2v+4v^3)), B=A(1-Xv)
X=sp.symbols('X')
M=40
v=sp.Integer(0)
for i in range(M+1):
    v=sp.series(sp.expand(X*(1+v**2+v**4)),X,0,M+1).removeO()
A=sp.series(1/(1-X*(2*v+4*v**3)),X,0,M+1).removeO()
B=sp.series(sp.expand(A*(1-X*v)),X,0,M+1).removeO()
print([B.coeff(X,2*n) for n in range(8)],[B.coeff(X,2*n+1) for n in range(4)])
B2=sp.series(sp.expand(A*v**2*(1-X*v)),X,0,M+1).removeO()
print([B2.coeff(X,2*n) for n in range(8)])
