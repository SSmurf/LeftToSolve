import numpy as np, itertools, math, sys
def search(m, d, B):
    bound = (math.sqrt(5)-1)/2 if m==1 else (m+1-math.sqrt(m*m+2*m-3))/2
    best=None
    rng=[range(-b,b+1) for b in B]
    for co in itertools.product(*rng):
        if co[-1]==0: continue
        p=[1]+list(co)
        r=np.roots(p)
        big=[z for z in r if abs(z)>=1-1e-9]
        if len(big)!=1: continue
        q=big[0]
        if abs(q.imag)>1e-9 or not (m<q.real<m+1): continue
        mn=min(abs(z) for z in r)
        if best is None or mn<best[0]: best=(mn,p,q.real)
        if mn<bound-1e-7: print('CE',m,p,mn,bound,q.real); sys.stdout.flush()
    print(m,d,best,bound)
for m in (1,3,4):
    search(m,2,[m+2,m+2])
    search(m,3,[2*m+3,3*m+3,m+1])
    search(m,4,[m+4,3*m+4,3*m+4,m+1])
search(1,5,[6,9,9,6,2])
