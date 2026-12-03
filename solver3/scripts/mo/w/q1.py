from sympy import factorint, isprime, totient, divisor_sigma
import math
# mo-461219
for n in range(2,200000):
    N=4*n*n-1
    s=divisor_sigma(2*n-1)*divisor_sigma(2*n+1)
    t=totient(2*n*n)
    if s%t==0 and not isprime(2*n-1): print('CE 461219',n)
print('done1')
# mo-348005
for n in range(1,60):
    v=math.factorial(n)+1
    ok=all(v%p for p in range(2,9*n+1))
    if ok:
        N=math.factorial(9*n)+v
        print(n,'cand',isprime(N))
