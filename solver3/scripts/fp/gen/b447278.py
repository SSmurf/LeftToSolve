from fractions import Fraction as F
from math import comb, lcm
from functools import lru_cache
import sys
sys.setrecursionlimit(10000)
@lru_cache(None)
def eul(n,k):
    if n==0: return 1 if k==0 else 0
    if k==0: return eul(n-1,0)
    return (k+1)*eul(n-1,k)+max(n-1-(k-1),0)*eul(n-1,k-1)
def bracket(n,k):
    l=1
    for j in range(n+1): l=lcm(l,comb(n,j))
    return l//comb(n,k)
B=[]
for n in range(31):
    B.append(1-sum(F(comb(n,k),n-k+1)*B[k] for k in range(n)))
ok=True
for n in range(31):
    s=sum((-1)**k*bracket(n,k)*eul(n,k) for k in range(n+1))
    l=1
    for k in range(n+1): l=lcm(l,k+1)
    if B[n]!=F(s,l): ok=False; print("FAIL",n,B[n],F(s,l))
print(ok, B[:6])
