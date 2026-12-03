import sympy,sys
from math import isqrt, factorial
print("mse-3897185 primes n:", [n for n in range(4,700) if sympy.isprime((n-1)**n+n)]); sys.stdout.flush()
for n in range(2,36):
    N=factorial(n)-1
    try:
        f=sympy.factorint(N,limit=10**7)
    except Exception as e: print(n,'fail'); continue
    full=all(sympy.isprime(p) for p in f)
    s=1
    for p,e in f.items(): s*=(p**(e+1)-1)//(p-1)
    r=isqrt(s)
    print(n,full,r*r==s, f if len(str(f))<120 else '...'); sys.stdout.flush()
