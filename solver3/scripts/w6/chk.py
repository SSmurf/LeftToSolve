import sympy as sp
from fractions import Fraction as Fr
n,tt=sp.symbols('n t')
N=40
def mul(a,b):
    c=[Fr(0)]*(N+1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if i+j>N: break
                c[i+j]+=x*y
    return c
# Motzkin
mot=[Fr(0)]*(N+1); mot[0]=Fr(1)
for i in range(1,N+1):
    mot[i]=mot[i-1]+sum(mot[k]*mot[i-2-k] for k in range(i-1))
y=[Fr(0)]+mot[:N]
F=[Fr(0)]*(N+1); F[0]=Fr(1); p=F[:]; 
term=[Fr(0)]*(N+1); term[0]=Fr(1)
import math
for k in range(1,N+1):
    term=mul(term,y)
    for i in range(N+1): F[i]+=term[i]/math.factorial(k)
f=F
a=[math.factorial(i)*f[i] for i in range(N+1)]
print(a[:10])
c=[(-2*n+3),(-2*n**3+9*n**2-9*n+1),(n-1)*(n-2)*(4*n**2-2*n-3),3*(n-1)*(n-3)*(2*n-1)*(n-2)**2]
for nn in range(3,N+1):
    assert sum(sp.Rational(c[j].subs(n,nn))*sp.Rational(a[nn-j].numerator,a[nn-j].denominator) for j in range(4))==0, nn
print('ok')
cf=[(-2*n+3)*n,(-2*n**3+9*n**2-9*n+1),(n-2)*(4*n**2-2*n-3),3*(n-3)*(2*n-1)*(n-2)]
for nn in range(0,6):
    v=sum(cf[j].subs(n,nn)*(sp.Rational(f[nn-j].numerator,f[nn-j].denominator) if nn-j>=0 else 0) for j in range(4))
    if v!=0: print('f-rec fails at',nn,v)
for j in range(4):
    g=sp.expand(cf[j].subs(n,tt+j))
    d=sp.Poly(g,tt).coeff_monomial(tt**3)
    r=sp.expand(g-d*tt*(tt-1)*(tt-2))
    c2=sp.Poly(r,tt).coeff_monomial(tt**2)
    r=sp.expand(r-c2*tt*(tt-1))
    b=sp.Poly(r,tt).coeff_monomial(tt)
    a0=sp.expand(r-b*tt)
    print(j,a0,b,c2,d)
