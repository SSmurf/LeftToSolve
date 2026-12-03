import math,sys
from math import gcd, isqrt, log
def bad_count(N,g):
    lo=N-g
    bad=set()
    r=N/lo
    x=1
    # need X2<=X1*N/n, n>=lo; X1*X2<=N
    X1=max(1,int(lo/g)-2)
    while X1*(X1+1)<=N:
        X2max=min(int(X1*r), N//X1)
        for X2 in range(X1+1,X2max+1):
            if gcd(X1,X2)!=1: continue
            m=X1*X2
            n=((lo+m-1)//m)*m
            while n<=N:
                if n*X2<=N*X1: bad.add(n)
                n+=m
        X1+=1
    return len(bad)
for N in [10**6,10**8,10**10,10**12, 2220000000000]:
    s=isqrt(N); L=log(N)
    for K in [1,2,4,8,16,32,64,128,256,512,1024,4096]:
        g=K*s
        if g>N//20: break
        b=bad_count(N,g)
        print(N,"K=%d g/N=%.2e bad=%d primes~%.0f  ratio bad/primes=%.3f  g/(N/L^2)=%.3f"%(K,g/N,b,g/L,b/(g/L), g*L*L/N))
    sys.stdout.flush()
