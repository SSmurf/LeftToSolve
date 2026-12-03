import sys,math
from collections import defaultdict
N=int(sys.argv[1])
# edges a<b<=N with a*b+1 square: enumerate r, r^2-1 = a*b
nb=defaultdict(set)
R=math.isqrt(N*N+1)
for r in range(2,R+1):
    m=r*r-1
    # divisors a<=N, b=m/a<=N: factor via (r-1)(r+1)
    # enumerate divisors of m by trial up to sqrt(m) is r each: total R^2/2 = too slow for big N; fine for N<=3000
    for a in range(max(1,m//N),r):
        if m%a==0:
            b=m//a
            if b<=N and a!=b:
                nb[a].add(b); nb[b].add(a)
print('edges',sum(len(v) for v in nb.values())//2,flush=True)
vs=sorted(nb)
# find K33: for pairs (a1,a2) with common nbrs >=3, then third
best=None
big=[v for v in vs if len(nb[v])>=3]
for i,a1 in enumerate(big):
    for a2 in big[i+1:]:
        c=nb[a1]&nb[a2]
        if len(c)<3: continue
        for a3 in big:
            if a3<=a2: continue
            c3=c&nb[a3]
            c3-= {a1,a2,a3}
            if len(c3)>=3:
                print('K33',a1,a2,a3,sorted(c3)[:6],flush=True); sys.exit()
print('none up to',N)
