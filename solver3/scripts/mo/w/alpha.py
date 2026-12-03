import numpy as np, sys
from math import gcd
N=int(sys.argv[1])
# odd numbers n=2i+1 <= N
M=(N+1)//2
sig=np.zeros(M,dtype=np.int64); om=np.zeros(M,dtype=np.int8)
# divisors d odd: multiples d*(odd) -> indices
for d in range(1,N+1,2):
    # odd multiples of d: d, 3d, 5d.. index (m-1)/2: start (d-1)//2 step d
    sig[(d-1)//2::d]+=d
# omega
sieve=np.ones(M,dtype=bool)
for p in range(3,N+1,2):
    if sieve[(p-1)//2]:
        om[(p-1)//2::p]+=1
        sieve[(p*p-1)//2::p]=False if p*p<=N else sieve[(p*p-1)//2::p]
n=2*np.arange(M,dtype=np.int64)+1
g=np.gcd(sig,n)
a1=sig//g; a2=n//g
hit=np.nonzero((np.maximum(a1,a2)<=om))[0]
print(N,len(hit),[(int(n[i]),int(a1[i]),int(a2[i]),int(om[i])) for i in hit[:20]])
