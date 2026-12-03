import itertools, math, sys
def sols(v,q,r,B=10):
    out=set()
    for z1 in range(-B,B+1):
        for z2 in range(-B,B+1):
            w=(r[0]+q*z1,r[1]+q*z2)
            if abs(v[0]*w[0]+v[1]*w[1])<q: out.add((z1,z2))
    return out
prim=[(x,y) for x in range(-4,5) for y in range(-4,5) if math.gcd(x,y)==1 and (x>0 or (x==0 and y>0))]
for q in (2,3,4,5,6):
    rs=[(a,b) for a in range(q) for b in range(q)]
    S={(v,r):sols(v,q,r) for v in prim for r in rs}
    adj={v:set() for v in prim}
    for u,v in itertools.combinations(prim,2):
        if all(S[(u,r)]&S[(v,r)] for r in rs):
            adj[u].add(v); adj[v].add(u)
    print('q',q,'edges',sum(len(a) for a in adj.values())//2)
    cnt=0
    for u in prim:
        for v,w,x in itertools.combinations(sorted(a for a in adj[u] if a>u),3):
            if w in adj[v] and x in adj[v] and x in adj[w]:
                bad=[r for r in rs if not (S[(u,r)]&S[(v,r)]&S[(w,r)]&S[(x,r)])]
                if bad:
                    print(q,u,v,w,x,bad[:3]); cnt+=1
                    if cnt>3: break
        if cnt>3: break
