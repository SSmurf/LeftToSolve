import itertools, math, sys
def search(q, B=1, R=5, k=4):
    vs=[]
    for v in itertools.product(range(-B,B+1),repeat=3):
        if v==(0,0,0): continue
        if math.gcd(math.gcd(v[0],v[1]),v[2])!=1: continue
        f=[c for c in v if c!=0][0]
        if f<0: continue
        vs.append(v)
    pts=list(itertools.product(range(-R,R+1),repeat=3))
    allc=set(itertools.product(range(q),repeat=3))
    sat={v:frozenset(p for p in pts if abs(v[0]*p[0]+v[1]*p[1]+v[2]*p[2])<q) for v in vs}
    cov=lambda S:set((p[0]%q,p[1]%q,p[2]%q) for p in S)
    tripok={}
    for t in itertools.combinations(vs,3):
        tripok[t]= cov(sat[t[0]]&sat[t[1]]&sat[t[2]])==allc
    res=[]
    for fam in itertools.combinations(vs,k):
        if all(tripok[t] for t in itertools.combinations(fam,3)):
            S=sat[fam[0]]
            for v in fam[1:]: S=S&sat[v]
            cc=cov(S)
            if cc!=allc:
                return (q,fam,sorted(allc-cc)[:3])
    return None
for q in (2,3,4):
    print(q, search(q)); sys.stdout.flush()
