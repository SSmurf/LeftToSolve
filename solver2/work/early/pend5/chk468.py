from math import isqrt
from functools import lru_cache
import sys
sys.setrecursionlimit(10000)
def s(n): return (n+isqrt(5*n*n))//2
def t(n): return s(n)+n
def sC(n): return sum(1 for i in range(1,n) if s(i)<=n-1)
def tC(n): return sum(1 for i in range(1,n) if t(i)<=n-1)
@lru_cache(None)
def w(n):
    if n==0: return ()
    if n==1: return (0,)
    if n==2: return (1,)
    if any(s(i)==n for i in range(1,n+1)): return (0,)+w(sC(n))
    return (1,)+w(tC(n))
def a(n):
    tgt=tuple(1-x for x in w(n))
    for m in range(1,5000):
        if w(m)==tgt: return m
    return None
fib=[0,1]
for i in range(60): fib.append(fib[-1]+fib[-2])
def finv(m):
    k=0
    while not m<fib[k+1]: k+=1
    return k
@lru_cache(None)
def b(n):
    if n<=1: return n
    m=b(n//2)
    return m+fib[finv(m)] if n%2==0 else m+fib[finv(m)+1]
def digits(k):
    d=[]
    while k: d.append(k%2); k//=2
    return d
def bal(k):
    if k<1: return False
    d=digits(k); i=0
    while i<len(d) and d[i]==0: i+=1
    return i==d[i:].count(0)
def c(n):
    cnt=0; k=0
    while True:
        k+=1
        if bal(k):
            cnt+=1
            if cnt==n: return k
def dd(n):
    r=digits(n)[::-1]  # reversed list as little-endian digits
    v=sum(x<<i for i,x in enumerate(r))
    return max(v-1,0)//2
for n in range(1,25):
    print(n, w(n), a(n), c(n+2), dd(c(n+2)), b(dd(c(n+2)))-1 if b(dd(c(n+2)))>=1 else 0)
