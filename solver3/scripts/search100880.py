import itertools, math, sys
def sols(v,q,r,B=12):
    out=set()
    for z1 in range(-B,B+1):
        for z2 in range(-B,B+1):
            w=(r[0]+q*z1,r[1]+q*z2)
            if abs(v[0]*w[0]+v[1]*w[1])<q: out.add((z1,z2))
    return out
prim=[(x,y) for x in range(-4,5) for y in range(-4,5) if math.gcd(x,y)==1 and (x>0 or (x==0 and y>0))]
for q in (2,3,4,5):
    rs=[(a,b) for a in range(q) for b in range(q)]
    S={(v,r):sols(v,q,r) for v in prim for r in rs}
    good=[v for v in prim if all(S[(v,r)] for r in rs)]
    pair_ok={}
    for u,v in itertools.combinations(good,2):
        pair_ok[(u,v)]=all(S[(u,r)]&S[(v,r)] for r in rs)
    cnt=0
    for u,v,w in itertools.combinations(good,3):
        if pair_ok[(u,v)] and pair_ok[(u,w)] and pair_ok[(v,w)]:
            bad=[r for r in rs if not (S[(u,r)]&S[(v,r)]&S[(w,r)])]
            if bad:
                print(q,u,v,w,bad[:3]); cnt+=1
                if cnt>4: break
    print('q',q,'good',len(good),'found',cnt)
