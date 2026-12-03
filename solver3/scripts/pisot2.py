import numpy as np, itertools, math, sys
def search(m, B):
    bound = (math.sqrt(5)-1)/2 if m==1 else (m+1-math.sqrt(m*m+2*m-3))/2
    best=None
    rng=[range(-b,b+1) for b in B[:-1]]+[[-1,1]]
    for co in itertools.product(*rng):
        p=[1]+list(co)
        # quick sign test: root in (m,m+1)
        v1=np.polyval(p,m); v2=np.polyval(p,m+1)
        if v1*v2>0: continue
        r=np.roots(p)
        big=[z for z in r if abs(z)>=1-1e-9]
        if len(big)!=1: continue
        q=big[0]
        if abs(q.imag)>1e-9 or not (m<q.real<m+1): continue
        mn=min(abs(z) for z in r)
        if best is None or mn<best[0]: best=(mn,p,q.real)
        if mn<bound-1e-7: print('CE',m,p,mn,bound,q.real); sys.stdout.flush()
    print(m,len(B),best,bound); sys.stdout.flush()
search(3,[8,16,16,8,1])
search(1,[4,7,9,7,4,1])
search(3,[6,10,12,10,6,1])
