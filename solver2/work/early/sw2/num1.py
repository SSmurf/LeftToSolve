import math,sys
from sympy import isprime, totient, primerange
def issq(n): r=math.isqrt(n); return r*r==n
# mo-446506: 16a+5 = x^2+y^2+z^4
def t446506(A=200000):
    bad=[]
    for a in range(A):
        n=16*a+5; ok=False; z=0
        while z**4<=n and not ok:
            m=n-z**4; x=0
            while 2*x*x<=m:
                if issq(m-x*x): ok=True; break
                x+=1
            z+=1
        if not ok: bad.append(a)
        if len(bad)>3: break
    print('mo-446506 bad a:',bad)
# mo-300832: n = a^2+b^2+3^c+5^d
def t300832(N=300000):
    bad=[]
    p3=[3**c for c in range(0,14)]; p5=[5**d for d in range(0,10)]
    for n in range(2,N):
        ok=False
        for u in p3:
            if u>=n: break
            for v in p5:
                m=n-u-v
                if m<0: break
                x=0
                while 2*x*x<=m:
                    if issq(m-x*x): ok=True; break
                    x+=1
                if ok: break
            if ok: break
        if not ok: bad.append(n)
        if len(bad)>3: break
    print('mo-300832 bad n:',bad)
def t334474(N=200000):
    bad=[]
    A=sorted({(2**a*3**b)**2 for a in range(0,20) for b in range(0,13) if (2**a*3**b)**2<=N})
    B=sorted({(2**c*5**d)**2 for c in range(0,20) for d in range(0,9) if (2**c*5**d)**2<=N})
    for n in range(2,N):
        ok=False
        for u in A:
            if u>=n: break
            for v in B:
                m=n-u-v
                if m<0: break
                x=0
                while 2*x*x<=m:
                    if issq(m-x*x): ok=True; break
                    x+=1
                if ok: break
            if ok: break
        if not ok: bad.append(n)
        if len(bad)>3: break
    print('mo-334474 bad n:',bad)
def t331984(M=3000):
    bad=[]
    for m in range(2,M):
        ok=any(n % int(totient(m+n))==0 for n in range(1,m*m-m+1))
        if not ok: bad.append(m)
        if len(bad)>3: break
    print('mo-331984 bad m:',bad)
def t499750(K=200000):
    bad=[]
    ps=list(primerange(3,K+1))
    for k in range(79,K):
        ok=False
        for p in ps:
            if p>k: break
            if p <= k%p + (k//p)%p: ok=True; break
        if not ok: bad.append(k)
        if len(bad)>3: break
    print('mo-499750 bad k:',bad)
def t490792(N=400):
    pr=[n for n in range(2,N) if isprime(n**6+6**n)]
    print('mo-490792 primes at n:',pr)
def t378298(P=20000):
    bad=[]
    for p in primerange(3,P):
        ok=False
        q=p+2
        while q<50*p+1000:
            if isprime(q) and isprime((p+q)//2): ok=True; break
            q+=2
        if not ok: bad.append(p)
    print('mo-378298 bad p:',bad[:5])
def t336352(N=400):
    bad=[]
    for n in range(3,N,3):
        ok=False; t=n*n
        b=1
        while not ok and b<=t:
            # c*(4ab-a-b) = t+b ; let k=4ab-a-b = a(4b-1)-b >=1 ; k | t+b
            s=t+b; a=1
            while a*(4*b-1)-b<=s:
                k=a*(4*b-1)-b
                if k>0 and s%k==0: ok=True; break
                a+=1
            b+=1
        if not ok: bad.append(n)
    print('mo-336352 bad n:',bad[:5])
for f in [t490792,t378298,t336352,t446506,t331984,t499750,t334474,t300832]:
    try: f()
    except Exception as e: print(f.__name__,'ERR',e)
    sys.stdout.flush()
