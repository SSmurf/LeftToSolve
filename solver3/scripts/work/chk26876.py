from functools import lru_cache
import sys
sys.setrecursionlimit(100000)
N=30
@lru_cache(None)
def tri(n,k):
    if n==0: return 1 if k==0 else 0
    if n==1: return 1 if k in (0,1) else 0
    m=n-2
    return tri(m+1,k-1)+tri(m+1,k)+(tri(m,k-1) if (m%2==1 and 2*k<=m+1) else 0)
a=[tri(2*n+1,n+1) for n in range(N)]
print(a[:12])
def mul(p,q):
    c=[0]*N
    for i,x in enumerate(p):
        if x:
            for j,y in enumerate(q):
                if i+j<N: c[i+j]+=x*y
    return c
def P(*cs): return list(cs)+[0]*(N-len(cs))
def add(*ps): return [sum(v) for v in zip(*ps)]
f=a; f2=mul(f,f); f3=mul(f2,f); f4=mul(f3,f)
x=P(0,1)
def pw(p,k):
    r=P(1)
    for _ in range(k): r=mul(r,p)
    return r
t1=mul(pw(x,6),f4)
t2=mul(mul(mul(pw(x,3),P(-1,4)),P(-1,1)),f3)
t3=mul(mul(mul(x,P(-1,1)),P(1,-6,6)),f2)
t4=mul(mul(P(-1,4),pw(P(-1,1),2)),f)
t5=pw(P(-1,1),2)
s=add(t1,t2,t3,t4,t5)
print(s[:N-7])
