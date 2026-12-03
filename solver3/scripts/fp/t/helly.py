import itertools, math, sys
def search(q, B=3, R=12):
    vs=[(a,b) for a in range(0,B+1) for b in range(-B,B+1) if math.gcd(a,b)==1 and (a>0 or b>0)]
    pts=[(x,y) for x in range(-R,R+1) for y in range(-R,R+1)]
    # for each v, set of points satisfying
    sat={v:frozenset(p for p in pts if abs(v[0]*p[0]+v[1]*p[1])<q) for v in vs}
    cos=lambda p:(p[0]%q,p[1]%q)
    allc=set((a,b) for a in range(q) for b in range(q))
    def cov(S): return set(cos(p) for p in S)
    pairok={}
    for v,w in itertools.combinations(vs,2):
        pairok[(v,w)]= cov(sat[v]&sat[w])==allc
    for a,b,c in itertools.combinations(vs,3):
        if pairok[(a,b)] and pairok[(a,c)] and pairok[(b,c)]:
            cc=cov(sat[a]&sat[b]&sat[c])
            if cc!=allc:
                return (q,a,b,c,sorted(allc-cc)[:3])
for q in range(2,8):
    print(q, search(q)); sys.stdout.flush()
