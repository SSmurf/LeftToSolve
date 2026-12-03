import sys
from math import gcd, isqrt
N=3000
def divs(n): return [d for d in range(1,n+1) if n%d==0]
D=[None]+[divs(n) for n in range(1,N+1)]
def fact(n):
    f={};p=2
    while p*p<=n:
        while n%p==0: f[p]=f.get(p,0)+1; n//=p
        p+=1
    if n>1: f[n]=f.get(n,0)+1
    return f
F=[None]+[fact(n) for n in range(1,N+1)]
def mu(n):
    f=F[n]
    return 0 if any(e>1 for e in f.values()) else (-1)**len(f)
s=lambda n: sum(1 for d in D[n] if d*d<=n)
A=[0]+[sum(s(d) for d in D[n]) for n in range(1,N+1)]
a=[x%2 for x in A]
c=[0]+[sum(1 for d in D[n] if d<=n//d and gcd(d,n//d)==1) for n in range(1,N+1)]
is4=lambda d: round(d**0.25)**4==d
g=[0]+[sum((1 if is4(d) else 0)*mu(n//d) for d in D[n]) for n in range(1,N+1)]
def f(n):
    r=1
    for e in F[n].values(): r*=2*e
    return r
inv=[0]*(N+1); inv[1]=1
for n in range(2,N+1):
    inv[n]=-sum(f(n//d)*inv[d] for d in D[n] if d!=n)
bad=0
for n in range(1,N+1):
    r1=sum(c[d]*g[n//d] for d in D[n]); r2=sum(A[d]*inv[n//d] for d in D[n])
    if not (a[n]==r1==r2): bad+=1; print(n,a[n],r1,r2)
print("bad",bad)
