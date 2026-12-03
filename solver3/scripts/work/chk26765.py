from fractions import Fraction as F
from functools import lru_cache
import sys
sys.setrecursionlimit(100000)
N=40
@lru_cache(None)
def tri(n,k):
    if n==0: return 1 if k==0 else 0
    if n==1: return 1 if k in (0,1) else 0
    m=n-2
    return tri(m+1,k-1)+tri(m+1,k)+(tri(m,k-1) if (m%2==1 and 2*k<=m+1) else 0)
def rs(n): return sum(tri(n,k) for k in range(n+1))
r=[rs(n) for n in range(N)]
print(r[:15])
def mul(a,b):
    c=[0]*N
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if i+j<N: c[i+j]+=x*y
    return c
def P(*cs): 
    l=list(cs)+[0]*(N-len(cs)); return l
G=r
Y=[1]+[2*g for g in G[:N-1]]
lhs=mul(mul(P(1,-2),P(1,0,-5)),mul(Y,Y))
rhs=mul(P(1,2),P(1,0,-1))
print(lhs[:N]==rhs[:N], lhs[:8], rhs[:8])
