import random,sys,json,math
n=8; N=256
def run(seed):
    rnd=random.Random(seed)
    p=[i^(i>>1) for i in range(N)]
    adj=[set() for _ in range(N)]
    for i in range(N):
        u,v=p[i],p[(i+1)%N]; adj[u].add(v); adj[v].add(u)
    c=[0]*n
    for i in range(N): c[(p[i]^p[(i+1)%N]).bit_length()-1]+=1
    def connected():
        prev=0; cur=next(iter(adj[0])); k=1
        while cur!=0:
            a,b=tuple(adj[cur]); nx=a if a!=prev else b
            prev,cur=cur,nx; k+=1
        return k==N
    def comp(start):
        seen={start}; prev=start; cur=next(iter(adj[start]))
        while cur!=start:
            seen.add(cur); a,b=tuple(adj[cur]); nx=a if a!=prev else b
            prev,cur=cur,nx
        return seen
    def flippable(u,a,b):
        v=u^(1<<a); w=u^(1<<b); x=v^(1<<b)
        return (v in adj[u]) and (x in adj[w]) and (w not in adj[u]) and (x not in adj[v])
    def flip(u,a,b):
        v=u^(1<<a); w=u^(1<<b); x=v^(1<<b)
        adj[u].remove(v); adj[v].remove(u); adj[w].remove(x); adj[x].remove(w)
        adj[u].add(w); adj[w].add(u); adj[v].add(x); adj[x].add(v)
        c[a]-=2; c[b]+=2
    cost=lambda: sum((x-32)**2 for x in c)
    T=40.0; it=0
    while cost()>0 and it<300000:
        it+=1
        u=rnd.randrange(N); a=rnd.randrange(n); b=rnd.randrange(n)
        if a==b or not flippable(u,a,b): continue
        c0=cost()
        flip(u,a,b); moves=[(u,a,b)]
        if not connected():
            cm=comp(0); okk=False
            for _ in range(40):
                u2=rnd.choice(tuple(cm)); a2=rnd.randrange(n); b2=rnd.randrange(n)
                if a2==b2 or not flippable(u2,a2,b2): continue
                if (u2^(1<<b2)) in cm: continue
                flip(u2,a2,b2); moves.append((u2,a2,b2)); okk=True; break
            if not okk or not connected():
                for (uu,aa,bb) in reversed(moves): flip(uu,bb,aa)
                continue
        d=cost()-c0
        if d<=0 or rnd.random()<math.exp(-d/T): pass
        else:
            for (uu,aa,bb) in reversed(moves): flip(uu,bb,aa)
        T=max(1.0,T*0.99997)
    # extract cycle
    p=[0]; prev=0; cur=min(adj[0])
    while cur!=0:
        p.append(cur); a,b=tuple(adj[cur]); nx=a if a!=prev else b
        prev,cur=cur,nx
    return p,list(c),it
res=[]
for seed in range(int(sys.argv[1]),int(sys.argv[2])):
    p,c,it=run(seed)
    ok=all(x==32 for x in c) and len(p)==256 and len(set(p))==256 and all(bin(p[i]^p[(i+1)%256]).count('1')==1 for i in range(256))
    t=[(p[i]^p[(i+1)%256]).bit_length()-1 for i in range(256)] if len(p)==256 else []
    inv=sum(1 for i in range(256) if t[i]==t[(i+2)%256]) if t else -1
    print(seed,ok,c,it,inv,flush=True)
    if ok: res.append((seed,inv,t,p))
json.dump(res,open('gray_%s.json'%sys.argv[1],'w'))
