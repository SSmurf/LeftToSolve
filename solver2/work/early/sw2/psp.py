import sys
from sympy import isprime
a,b=int(sys.argv[1]),int(sys.argv[2])
for k in range(a,b):
    N=k**4+1
    if pow(3,N-1,N)==1 and not isprime(N):
        print('FOUND',k,flush=True)
print('done',a,b,flush=True)
