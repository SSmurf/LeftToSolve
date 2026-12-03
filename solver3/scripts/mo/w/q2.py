from sympy import isprime, totient
# mse-4887134
for k in range(1,6000):
    N=3*2**k+1
    if pow(2,N-1,N)==1 and not isprime(N): print('CE 4887134 k=',k)
print('done a')
